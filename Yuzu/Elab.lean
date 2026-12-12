import Lean
import Yuzu.Grammar
import Yuzu.LR
import Yuzu.Table
import Yuzu.Runtime

/-!
# Inline `yuzu` DSL Command Elaborator

Implements the `yuzu Name where ...` command syntax and precompiled elaborator that
compiles an inline grammar specification into a self-contained Lean namespace with
`Token`, `ParseError`, `Parser`, push-parser operations, and IDE conflict diagnostics.
-/

open Lean Elab Command Parser

namespace Yuzu.Elab

/-- Arrow kind for a grammar rule's semantic action:
- `=>`  : pure expression of type `α`
- `=>?` : fallible expression of type `Except Err α`
- `=>!` : stateful + fallible expression of type `StateT Extra (Except Err) α`
-/
inductive ActionKind where
  | pure
  | fallible
  | stateful
  deriving BEq, Repr, Inhabited

/-- Binding on a single RHS symbol in a rule. -/
inductive RhsBinding where
  | none
  | single (pat : Term)
  | pair (first : Term) (second : Term)
  deriving Inhabited

structure ParsedRhsItem where
  symName : String
  symStx : Syntax
  binding : RhsBinding
  deriving Inhabited

structure ParsedRule where
  stx : Syntax
  lhs : String
  rhs : Array ParsedRhsItem
  precOverride : Option String
  actionKind : ActionKind
  actionTerm : Term
  deriving Inhabited

structure ParsedTokenDecl where
  name : String
  stx : Syntax
  payloadTy : Option Term
  /-- Full constructor name when using an external `%token` inductive (else `none`). -/
  extCtorName : Option Name := none
  /-- Field types for external `%token` constructors (0 = unit, 1 = single, 2+ = tuple). -/
  extFieldTys : Array Term := #[]

structure ParsedNonTermDecl where
  name : String
  stx : Syntax
  ty : Term
  isStart : Bool

declare_syntax_cat yuzu_binder
declare_syntax_cat yuzu_rhs_item
declare_syntax_cat yuzu_arrow
declare_syntax_cat yuzu_alt
declare_syntax_cat yuzu_decl

syntax ident : yuzu_binder
syntax "_" : yuzu_binder

syntax ident "(" yuzu_binder "," yuzu_binder ")" : yuzu_rhs_item
syntax ident "(" yuzu_binder ")" : yuzu_rhs_item
syntax ident : yuzu_rhs_item

syntax "=>" : yuzu_arrow
syntax "=>?" : yuzu_arrow
syntax "=>!" : yuzu_arrow

syntax "| " yuzu_rhs_item* ("[" ident "]")? yuzu_arrow withPosition(term) : yuzu_alt

syntax "%error " term : yuzu_decl
syntax "%token " term : yuzu_decl
syntax "%extra_token " term : yuzu_decl
syntax "%extra_argument " ident " : " term : yuzu_decl
syntax "%extra_argument " term : yuzu_decl
syntax "%algorithm " ident : yuzu_decl
syntax "%allow_conflicts" : yuzu_decl
syntax "%left " (colGt ident)+ : yuzu_decl
syntax "%right " (colGt ident)+ : yuzu_decl
syntax "%nonassoc " (colGt ident)+ : yuzu_decl
syntax "%fallback " ident (colGt ident)+ : yuzu_decl
syntax "%wildcard " ident : yuzu_decl
syntax "%token_class " ident (colGt ident)+ : yuzu_decl
syntax ident ident " : " term (colGt yuzu_alt)* : yuzu_decl
syntax ident (colGt ident)+ : yuzu_decl

syntax (name := yuzuCmd) "yuzu " ident bracketedBinder* " where" many1Indent(yuzu_decl) : command

private def parseBinder (stx : Syntax) : CommandElabM Term := do
  match stx with
  | `(yuzu_binder| $id:ident) => return id
  | `(yuzu_binder| _) => `(_)
  | _ => throwErrorAt stx "invalid yuzu binder"

private def parseRhsItem (stx : Syntax) : CommandElabM ParsedRhsItem := do
  match stx with
  | `(yuzu_rhs_item| $sym:ident ( $a:yuzu_binder , $b:yuzu_binder )) =>
    return { symName := sym.getId.toString, symStx := sym, binding := .pair (← parseBinder a) (← parseBinder b) }
  | `(yuzu_rhs_item| $sym:ident ( $a:yuzu_binder )) =>
    return { symName := sym.getId.toString, symStx := sym, binding := .single (← parseBinder a) }
  | `(yuzu_rhs_item| $sym:ident) =>
    return { symName := sym.getId.toString, symStx := sym, binding := .none }
  | _ => throwErrorAt stx "invalid yuzu RHS item"

private def parseArrow (stx : Syntax) : CommandElabM ActionKind := do
  match stx with
  | `(yuzu_arrow| =>) => return .pure
  | `(yuzu_arrow| =>?) => return .fallible
  | `(yuzu_arrow| =>!) => return .stateful
  | _ => throwErrorAt stx "invalid yuzu action arrow"

private def parseAlt (lhs : String) (stx : Syntax) : CommandElabM ParsedRule := do
  match stx with
  | `(yuzu_alt| | $items:yuzu_rhs_item* $[ [ $prec:ident ] ]? $arrow:yuzu_arrow $body:term) =>
    let parsedItems ← items.mapM parseRhsItem
    let kind ← parseArrow arrow
    let precStr := prec.map fun id => id.getId.toString
    return {
      stx := stx
      lhs := lhs
      rhs := parsedItems
      precOverride := precStr
      actionKind := kind
      actionTerm := body
    }
  | _ => throwErrorAt stx "invalid yuzu production alternative"

/-- Helper to build a `SymVal` constructor name for a terminal or non-terminal ID. -/
private def symValTermCtor (tid : Nat) : Name :=
  Name.mkSimple s!"t_{tid}"

private def symValNonTermCtor (nid : Nat) : Name :=
  Name.mkSimple s!"nt_{nid}"

private def qualSymValCtor (ctorName : Name) : Ident :=
  mkIdent (`SymVal ++ ctorName)

private def qualTokenCtor (name : String) : Ident :=
  mkIdent (`Token ++ Name.mkSimple name)

/-- Combine an array of constructor field types into a single `SymVal` type:
`#[]` -> `Unit`, `#[t]` -> `t`, `#[t0, t1, ...]` -> `t0 × (t1 × ...)`. -/
private def tupleTermOfTypes (tys : Array Term) : CommandElabM Term := do
  if tys.isEmpty then
    `(Unit)
  else
    let mut acc := tys[tys.size - 1]!
    for revIdx in [1:tys.size] do
      let t := tys[tys.size - 1 - revIdx]!
      acc ← `($t × $acc)
    return acc

/-- Build a lean term representing the `SymVal` payload type of a terminal. -/
private def termSymValType (extraTokTy : Option Term) (td : Option ParsedTokenDecl) : CommandElabM Term := do
  match td with
  | some d =>
    if d.extCtorName.isSome then
      tupleTermOfTypes d.extFieldTys
    else
      match extraTokTy, d.payloadTy with
      | none, none => `(Unit)
      | none, some pt => pure pt
      | some et, none => pure et
      | some et, some pt => `($et × $pt)
  | none =>
    match extraTokTy with
    | none => `(Unit)
    | some et => pure et

/-- Check whether a terminal carries no payload (and thus uses the unboxed 0-field `SymVal.empty`). -/
private def isUnitTokenDecl (extraTokTy : Option Term) (td : Option ParsedTokenDecl) : Bool :=
  match td with
  | some d =>
    if d.extCtorName.isSome then d.extFieldTys.isEmpty
    else extraTokTy.isNone && d.payloadTy.isNone
  | none => extraTokTy.isNone

/-- Check whether a terminal supports two-argument destructuring `Sym(a, b)`. -/
private def hasPairPayloadDecl (extraTokTy : Option Term) (td : Option ParsedTokenDecl) : Bool :=
  match td with
  | some d =>
    if d.extCtorName.isSome then d.extFieldTys.size == 2
    else extraTokTy.isSome && d.payloadTy.isSome
  | none => false

/-- Inspect an external `%token` inductive type via `MetaM`, returning its constructors
and delaborated field types. -/
private def inspectExternalToken
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (extTokTerm : Term) : CommandElabM (Array ParsedTokenDecl) := do
  liftTermElabM do
    Term.elabBinders binders fun _ => do
      let tokExpr ← Term.elabType extTokTerm
      let tokExpr ← Meta.whnf tokExpr
      let fn := tokExpr.getAppFn
      let args := tokExpr.getAppArgs
      let some constName := fn.constName?
        | throwErrorAt extTokTerm "expected an inductive type in `%token`"
      let env ← getEnv
      let some (.inductInfo indVal) := env.find? constName
        | throwErrorAt extTokTerm s!"'{constName}' is not an inductive type"
      if indVal.numIndices != 0 then
        throwErrorAt extTokTerm s!"`%token` inductive '{constName}' cannot be an indexed family"
      let mut out : Array ParsedTokenDecl := #[]
      for ctorName in indVal.ctors do
        let some (.ctorInfo ctorVal) := env.find? ctorName
          | throwErrorAt extTokTerm s!"internal error: missing constructor '{ctorName}'"
        let shortName := ctorName.getString!
        let ctorTy := ctorVal.type.instantiateLevelParams ctorVal.levelParams fn.constLevels!
        let paramArgs := args.extract 0 ctorVal.numParams
        let instTy ← Meta.instantiateForall ctorTy paramArgs
        let fieldTys ← Meta.forallTelescopeReducing instTy fun fvars _ => do
          fvars.mapM fun fv => do
            let ty ← Meta.inferType fv
            PrettyPrinter.delab ty
        let payloadTy ←
          if fieldTys.isEmpty then pure none
          else if fieldTys.size == 1 then pure (some fieldTys[0]!)
          else pure (some (← do
            let mut acc := fieldTys[fieldTys.size - 1]!
            for revIdx in [1:fieldTys.size] do
              let t := fieldTys[fieldTys.size - 1 - revIdx]!
              acc ← `($t × $acc)
            pure acc))
        out := out.push {
          name := shortName
          stx := extTokTerm
          payloadTy := payloadTy
          extCtorName := some ctorName
          extFieldTys := fieldTys
        }
      return out

/-- Wrap `body` with a match unpacking `values[base + idx]!` for one bound RHS symbol.
`ctors` is empty for unit symbols, length 1 for normal symbols, or length > 1 when a
payload-bearing terminal has `%fallback` sources sharing its payload type. -/
private def wrapBinding
    (valuesIdent : Ident)
    (baseIdent : Ident)
    (idx : Nat)
    (ctors : Array Name)
    (binding : RhsBinding)
    (hasPairPayload : Bool)
    (isPureParser : Bool)
    (body : Term) : CommandElabM Term := do
  let idxExpr ←
    if idx == 0 then pure (baseIdent : Term)
    else
      let idxLit := Syntax.mkNumLit (toString idx)
      `($baseIdent + $idxLit)
  let qEmpty := qualSymValCtor `empty
  let fallback ←
    if isPureParser then
      `($qEmpty)
    else
      `(Yuzu.ReduceResult.error (Yuzu.ParseError.internalError "yuzu internal error: stack symbol type mismatch"))
  match binding with
  | .none => pure body
  | .single pat =>
    if ctors.isEmpty then
      `(match (() : Unit) with | $pat => $body)
    else if ctors.size == 1 then
      let qCtor := qualSymValCtor ctors[0]!
      `(match ($valuesIdent)[$idxExpr]! with
        | $qCtor $pat => $body
        | _ => $fallback)
    else
      let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for cn in ctors do
        let qCtor := qualSymValCtor cn
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $qCtor __fb_v => some __fb_v))
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
      `(match (match ($valuesIdent)[$idxExpr]! with $alts:matchAlt*) with
        | some $pat => $body
        | none => $fallback)
  | .pair a b =>
    if !hasPairPayload || ctors.isEmpty then
      throwErrorAt a "two-argument binding `sym(a, b)` requires `%extra_token` and a token payload type"
    if ctors.size == 1 then
      let qCtor := qualSymValCtor ctors[0]!
      `(match ($valuesIdent)[$idxExpr]! with
        | $qCtor ($a, $b) => $body
        | _ => $fallback)
    else
      let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for cn in ctors do
        let qCtor := qualSymValCtor cn
        alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $qCtor __fb_v => some __fb_v))
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
      `(match (match ($valuesIdent)[$idxExpr]! with $alts:matchAlt*) with
        | some ($a, $b) => $body
        | none => $fallback)

/-- Check whether a `Syntax` tree references any identifier in `names`. -/
private partial def syntaxMentionsAny (names : Std.HashSet Name) (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ val _ => names.contains val || names.contains val.eraseMacroScopes
  | .node _ _ args => args.any (syntaxMentionsAny names)
  | _ => false

/-- Inspect `bracketedBinder*` to collect:
- `binderNames`: all non-instance binder parameter names
- `argIdents`: identifiers for forwarding non-instance binders via `($x := $x)`
- `implicitBinders`: same binders with explicit `(x : T)` converted to `{x : T}` for dot-notation methods
-/
private def analyzeBinders (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
    CommandElabM (Std.HashSet Name × Array Ident × Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let mut names : Std.HashSet Name := {}
  let mut argIdents : Array Ident := #[]
  let mut implicitBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  for b in binders do
    match b with
    | `(bracketedBinder| ( $ids:ident* $[: $ty]? )) =>
      for id in ids do
        let n := id.getId.eraseMacroScopes
        names := names.insert n
        argIdents := argIdents.push id
      let imp ← `(bracketedBinder| { $ids:ident* $[: $ty]? })
      implicitBinders := implicitBinders.push imp
    | `(bracketedBinder| { $ids:ident* $[: $ty]? }) =>
      for id in ids do
        let n := id.getId.eraseMacroScopes
        names := names.insert n
        argIdents := argIdents.push id
      implicitBinders := implicitBinders.push b
    | `(bracketedBinder| ⦃ $ids:ident* $[: $ty]? ⦄) =>
      for id in ids do
        let n := id.getId.eraseMacroScopes
        names := names.insert n
        argIdents := argIdents.push id
      implicitBinders := implicitBinders.push b
    | `(bracketedBinder| [ $[$_id:ident :]? $_ty:term ]) =>
      implicitBinders := implicitBinders.push b
    | _ =>
      implicitBinders := implicitBinders.push b
  return (names, argIdents, implicitBinders)

/-- Apply named binder arguments `($x := $x)` in a single flat application node so
implicit binders are bound simultaneously rather than eagerly inserted between arguments. -/
private def applyNamedArgs (id : Ident) (args : Array Ident) : CommandElabM Term := do
  if args.isEmpty then
    return (id : Term)
  else
    let namedStx ← args.mapM fun x => `(Lean.Parser.Term.namedArgument| ($x:ident := $x))
    return ⟨mkNode ``Lean.Parser.Term.app #[id.raw, mkNullNode (namedStx.map (·.raw))]⟩

@[command_elab yuzuCmd]
def elabYuzuCmd : CommandElab := fun stx => do
  match stx with
  | `(yuzuCmd| yuzu $parserName:ident $binders:bracketedBinder* where $decls:yuzu_decl*) =>
    let (binderNames, namedArgs, implicitBinders) ← analyzeBinders binders
    let mut errTy : Option Term := none
    let mut extTokTy : Option Term := none
    let mut extraTokTy : Option Term := none
    let mut extraArgTy : Option Term := none
    let mut extraArgBinder : Option Ident := none
    let mut algorithm : LRAlgorithm := .pagerLR1
    let mut allowConflicts : Bool := false

    let mut tokenDecls : Array ParsedTokenDecl := #[]
    let mut tokenMap : Std.HashMap String ParsedTokenDecl := {}
    let mut nonTermDecls : Array ParsedNonTermDecl := #[]
    let mut nonTermMap : Std.HashMap String ParsedNonTermDecl := {}
    let mut rules : Array ParsedRule := #[]
    let mut precDecls : Array (Assoc × List String) := #[]
    let mut fallbackDecls : Array (Ident × Array Ident) := #[]
    let mut wildcardDecl : Option Ident := none
    let mut tokenClassDecls : Array (Ident × Array Ident) := #[]
    let mut startName : Option String := none

    -- 1. Parse all declarations inside `where`
    for d in decls do
      match d with
      | `(yuzu_decl| %error $ty:term) =>
        errTy := some ty
      | `(yuzu_decl| %token $ty:term) =>
        if extTokTy.isSome then
          throwErrorAt ty "multiple `%token` directives declared"
        extTokTy := some ty
      | `(yuzu_decl| %extra_token $ty:term) =>
        extraTokTy := some ty
      | `(yuzu_decl| %extra_argument $binder:ident : $ty:term) =>
        extraArgBinder := some binder
        extraArgTy := some ty
      | `(yuzu_decl| %extra_argument $ty:term) =>
        extraArgBinder := some (mkIdentFrom ty `extra)
        extraArgTy := some ty
      | `(yuzu_decl| %algorithm $algId:ident) =>
        match algId.getId.toString with
        | "pager" => algorithm := .pagerLR1
        | "lalr" => algorithm := .lalr1
        | "canonical" => algorithm := .canonicalLR1
        | other => throwErrorAt algId s!"unknown %algorithm '{other}'; expected 'pager', 'lalr', or 'canonical'"
      | `(yuzu_decl| %allow_conflicts) =>
        allowConflicts := true
      | `(yuzu_decl| %left $ids:ident*) =>
        precDecls := precDecls.push (.left, ids.toList.map (·.getId.toString))
      | `(yuzu_decl| %right $ids:ident*) =>
        precDecls := precDecls.push (.right, ids.toList.map (·.getId.toString))
      | `(yuzu_decl| %nonassoc $ids:ident*) =>
        precDecls := precDecls.push (.nonassoc, ids.toList.map (·.getId.toString))
      | `(yuzu_decl| %fallback $target:ident $srcs:ident*) =>
        fallbackDecls := fallbackDecls.push (target, srcs)
      | `(yuzu_decl| %wildcard $wId:ident) =>
        if wildcardDecl.isSome then
          throwErrorAt wId "multiple `%wildcard` directives declared"
        wildcardDecl := some wId
      | `(yuzu_decl| %token_class $clsId:ident $members:ident*) =>
        tokenClassDecls := tokenClassDecls.push (clsId, members)
      | `(yuzu_decl| $kw:ident $id:ident : $ty:term $alts:yuzu_alt*) =>
        match kw.getId.toString with
        | "token" =>
          if !alts.isEmpty then
            throwErrorAt alts[0]! "token declarations cannot have production alternatives"
          let name := id.getId.toString
          if tokenMap.contains name then
            throwErrorAt id s!"duplicate token declaration '{name}'"
          let td : ParsedTokenDecl := { name, stx := id, payloadTy := some ty }
          tokenDecls := tokenDecls.push td
          tokenMap := tokenMap.insert name td
        | "start" =>
          let name := id.getId.toString
          if startName.isSome then
            throwErrorAt id "multiple `start` non-terminals declared"
          startName := some name
          if !nonTermMap.contains name then
            let ntd : ParsedNonTermDecl := { name, stx := id, ty, isStart := true }
            nonTermDecls := nonTermDecls.push ntd
            nonTermMap := nonTermMap.insert name ntd
          for alt in alts do
            rules := rules.push (← parseAlt name alt)
        | "rule" =>
          let name := id.getId.toString
          if !nonTermMap.contains name then
            let ntd : ParsedNonTermDecl := { name, stx := id, ty, isStart := false }
            nonTermDecls := nonTermDecls.push ntd
            nonTermMap := nonTermMap.insert name ntd
          for alt in alts do
            rules := rules.push (← parseAlt name alt)
        | other =>
          throwErrorAt kw s!"unknown yuzu declaration '{other}'; expected 'token', 'start', or 'rule'"
      | `(yuzu_decl| $kw:ident $ids:ident*) =>
        if kw.getId.toString != "token" then
          throwErrorAt kw s!"unknown yuzu declaration '{kw.getId}'; expected 'token', 'start', or 'rule'"
        for id in ids do
          let name := id.getId.toString
          if tokenMap.contains name then
            throwErrorAt id s!"duplicate token declaration '{name}'"
          let td : ParsedTokenDecl := { name, stx := id, payloadTy := none }
          tokenDecls := tokenDecls.push td
          tokenMap := tokenMap.insert name td
      | _ => throwErrorAt d "unrecognized yuzu declaration"

    -- Handle external `%token` inductive if specified
    if let some extTy := extTokTy then
      if !tokenDecls.isEmpty then
        throwErrorAt extTy "cannot combine `%token` with `token` declarations"
      if extraTokTy.isSome then
        throwErrorAt extTy "cannot combine `%token` with `%extra_token`; define any extra fields directly on your external token inductive"
      let extDecls ← inspectExternalToken binders extTy
      for td in extDecls do
        if tokenMap.contains td.name then
          throwErrorAt extTy s!"duplicate constructor name '{td.name}' in `%token` inductive"
        tokenDecls := tokenDecls.push td
        tokenMap := tokenMap.insert td.name td

    -- Check whether `Token` or `ParseError` depend on any generic parser binders
    let tokenUsesBinders : Bool :=
      !binderNames.isEmpty && (
        (extTokTy.map (fun t => syntaxMentionsAny binderNames t.raw)).getD false ||
        (extraTokTy.map (fun t => syntaxMentionsAny binderNames t.raw)).getD false ||
        tokenDecls.any fun td => (td.payloadTy.map (fun t => syntaxMentionsAny binderNames t.raw)).getD false)
    let errUsesBinders : Bool :=
      tokenUsesBinders ||
      (!binderNames.isEmpty && (errTy.map (fun t => syntaxMentionsAny binderNames t.raw)).getD false)

    let tokBinders := if tokenUsesBinders then binders else #[]
    let tokNamedArgs := if tokenUsesBinders then namedArgs else #[]
    let errBinders := if errUsesBinders then binders else #[]
    let errNamedArgs := if errUsesBinders then namedArgs else #[]

    let tokId := mkIdent `Token
    let tokTyTerm ← applyNamedArgs tokId tokNamedArgs

    -- Desugar `%token_class cls Tok1 Tok2 ...` into a non-terminal and unit passthrough rules
    for (clsId, memberIds) in tokenClassDecls do
      let clsName := clsId.getId.toString
      if tokenMap.contains clsName || nonTermMap.contains clsName then
        throwErrorAt clsId s!"%token_class '{clsName}' collides with an existing symbol"
      if memberIds.isEmpty then
        throwErrorAt clsId s!"%token_class '{clsName}' must list at least one token"
      let firstName := memberIds[0]!.getId.toString
      let some firstTok := tokenMap[firstName]?
        | throwErrorAt memberIds[0]! s!"%token_class member '{firstName}' is not a declared token"
      let allUnit := isUnitTokenDecl extraTokTy (some firstTok)
      let clsTy ←
        if allUnit then
          pure tokTyTerm
        else
          termSymValType extraTokTy (some firstTok)
      let ntd : ParsedNonTermDecl := { name := clsName, stx := clsId, ty := clsTy, isStart := false }
      nonTermDecls := nonTermDecls.push ntd
      nonTermMap := nonTermMap.insert clsName ntd
      for mId in memberIds do
        let mName := mId.getId.toString
        let some mTok := tokenMap[mName]?
          | throwErrorAt mId s!"%token_class member '{mName}' is not a declared token"
        let mIsUnit := isUnitTokenDecl extraTokTy (some mTok)
        if mIsUnit != allUnit then
          throwErrorAt mId s!"%token_class '{clsName}' cannot mix unit tokens and payload-bearing tokens"
        if allUnit then
          let qTokCtor := match mTok.extCtorName with
            | some full => mkIdent full
            | none => qualTokenCtor mName
          let body ← `($qTokCtor)
          rules := rules.push {
            stx := mId
            lhs := clsName
            rhs := #[{ symName := mName, symStx := mId, binding := .none }]
            precOverride := none
            actionKind := .pure
            actionTerm := body
          }
        else
          let vId := mkIdentFrom mId `__tc_val
          let body : Term := vId
          rules := rules.push {
            stx := mId
            lhs := clsName
            rhs := #[{ symName := mName, symStx := mId, binding := .single vId }]
            precOverride := none
            actionKind := .pure
            actionTerm := body
          }

    -- 2. Build normalized `Yuzu.Grammar`
    let mut gb := GrammarBuilder.empty
    for td in tokenDecls do
      gb := gb.addTerminal td.name
    for ntd in nonTermDecls do
      gb := gb.addNonTerminal ntd.name
    if let some sName := startName then
      gb := gb.setStart sName
    for (assoc, names) in precDecls do
      gb := gb.addPrec assoc names
    for (targetId, srcIds) in fallbackDecls do
      let tName := targetId.getId.toString
      let some tDecl := tokenMap[tName]?
        | throwErrorAt targetId s!"%fallback target '{tName}' is not a declared token"
      for sId in srcIds do
        let sName := sId.getId.toString
        let some sDecl := tokenMap[sName]?
          | throwErrorAt sId s!"%fallback source '{sName}' is not a declared token"
        if tDecl.payloadTy.isSome && sDecl.payloadTy.isNone then
          throwErrorAt sId s!"%fallback source '{sName}' has no payload type, but target '{tName}' has one"
      gb := gb.addFallback tName (srcIds.toList.map (·.getId.toString))
    if let some wId := wildcardDecl then
      let wName := wId.getId.toString
      let some wDecl := tokenMap[wName]?
        | throwErrorAt wId s!"%wildcard '{wName}' is not a declared token"
      if wDecl.payloadTy.isSome then
        throwErrorAt wId s!"%wildcard token '{wName}' must not have a payload type"
      gb := gb.setWildcard wName
    for i in [:rules.size] do
      let pr := rules[i]!
      let rhsNames := pr.rhs.toList.map (·.symName)
      gb := gb.addRule pr.lhs rhsNames (precOverride := pr.precOverride) (userIdx := some i)

    let grammar ←
      match gb.build with
      | .ok g => pure g
      | .error msg => throwErrorAt stx s!"yuzu grammar error: {msg}"

    -- 3. Construct LR(1) automaton and report unresolved conflicts at rule spans
    let automaton := buildAutomaton grammar algorithm
    if !allowConflicts then
      for c in automaton.unresolvedConflicts do
        let msg := automaton.formatConflict c
        let diagStx :=
          match c.kind with
          | .shiftReduce _ rId =>
            match grammar.rules[rId]?.bind (·.userIdx) with
            | some uIdx => rules[uIdx]!.stx
            | none => stx
          | .reduceReduce r1 _ =>
            match grammar.rules[r1]?.bind (·.userIdx) with
            | some uIdx => rules[uIdx]!.stx
            | none => stx
        logWarningAt diagStx msg

    let table := ParseTable.fromAutomaton automaton
    let encodedTable := table.encodeCompact

    -- Build lookup maps from grammar symbol names -> IDs
    let mut termIdOf : Std.HashMap String Nat := {}
    for i in [:grammar.termNames.size] do
      termIdOf := termIdOf.insert grammar.termNames[i]! i
    let mut nonTermIdOf : Std.HashMap String Nat := {}
    for i in [:grammar.nonTermNames.size] do
      nonTermIdOf := nonTermIdOf.insert grammar.nonTermNames[i]! i

    let errTyTerm ← match errTy with
      | some t => pure t
      | none => `(Unit)
    let hasExtraArg := extraArgTy.isSome
    let extraArgTyTerm ← match extraArgTy with
      | some t => pure t
      | none => `(Unit)
    let extraArgId := extraArgBinder.getD (mkIdentFrom stx `extra)

    let startNtName := grammar.nonTermName grammar.startNonTerm
    let some startNtDecl := nonTermMap[startNtName]?
      | throwErrorAt stx s!"internal error: missing start non-terminal '{startNtName}'"
    let startTyTerm := startNtDecl.ty

    -- 4. Emit `inductive Token`
    let mut tokenCtors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[]
    for td in tokenDecls do
      let cname := mkIdent (Name.mkSimple td.name)
      let ctor ← match extraTokTy, td.payloadTy with
        | none, none => `(Lean.Parser.Command.ctor| | $cname:ident)
        | none, some pt => `(Lean.Parser.Command.ctor| | $cname:ident (val : $pt))
        | some et, none => `(Lean.Parser.Command.ctor| | $cname:ident (extra : $et))
        | some et, some pt => `(Lean.Parser.Command.ctor| | $cname:ident (extra : $et) (val : $pt))
      tokenCtors := tokenCtors.push ctor

    -- 5. Emit `private inductive SymVal`
    -- Unit tokens (no payload and no `%extra_token`) reuse the 0-field `SymVal.empty`
    -- scalar to avoid heap allocation on punctuation and keyword tokens.
    let mut symValCtors : Array (TSyntax ``Lean.Parser.Command.ctor) := #[]
    let emptyCtorId := mkIdent `empty
    symValCtors := symValCtors.push (← `(Lean.Parser.Command.ctor| | $emptyCtorId:ident))

    let isUnitTerm (tName : String) : Bool :=
      isUnitTokenDecl extraTokTy tokenMap[tName]?

    for tid in [1:grammar.numTerms] do
      let tName := grammar.termNames[tid]!
      if !isUnitTerm tName then
        let valTy ← termSymValType extraTokTy tokenMap[tName]?
        let cname := mkIdent (symValTermCtor tid)
        symValCtors := symValCtors.push (← `(Lean.Parser.Command.ctor| | $cname:ident (_ : $valTy)))

    -- Build reverse transitive `%fallback` map: targetTid -> all source tids that can fall back to it
    let mut fallbackCtorsOf : Std.HashMap Nat (Array Name) := {}
    for tid in [1:grammar.numTerms] do
      let tName := grammar.termNames[tid]!
      if !isUnitTerm tName then
        let mut ctors : Array Name := #[symValTermCtor tid]
        for srcTid in [1:grammar.numTerms] do
          if srcTid != tid then
            -- Walk fallback chain from srcTid to see if it reaches tid
            let mut cur := srcTid
            let mut steps := 0
            let mut reaches := false
            while steps < grammar.numTerms do
              match grammar.fallbacks.getD cur none with
              | none => break
              | some fb =>
                if fb == tid then
                  reaches := true
                  break
                cur := fb
                steps := steps + 1
            if reaches then
              ctors := ctors.push (symValTermCtor srcTid)
        fallbackCtorsOf := fallbackCtorsOf.insert tid ctors

    -- Map from optional helper nonTermId -> (baseCtors, nid)
    let mut optHelperInfo : Std.HashMap Nat (Array Name × Nat) := {}

    for nid in [1:grammar.numNonTerms] do
      let nName := grammar.nonTermNames[nid]!
      let cname := mkIdent (symValNonTermCtor nid)
      if let some ntd := nonTermMap[nName]? then
        let ntTy := ntd.ty
        symValCtors := symValCtors.push (← `(Lean.Parser.Command.ctor| | $cname:ident (_ : $ntTy)))
      else if nName.endsWith "?" && nName.length > 1 then
        let baseName := (nName.dropEnd 1).toString
        let (baseTy, baseCtors) ←
          if let some baseNid := nonTermIdOf[baseName]? then
            match nonTermMap[baseName]? with
            | some baseNtd => pure (baseNtd.ty, #[symValNonTermCtor baseNid])
            | none => throwErrorAt stx s!"cannot infer type of optional symbol '{nName}'"
          else if let some baseTid := termIdOf[baseName]? then
            let ctors := if isUnitTerm baseName then #[] else fallbackCtorsOf.getD baseTid #[symValTermCtor baseTid]
            pure (← termSymValType extraTokTy tokenMap[baseName]?, ctors)
          else
            throwErrorAt stx s!"unknown base symbol '{baseName}' in optional '{nName}'"
        optHelperInfo := optHelperInfo.insert nid (baseCtors, nid)
        symValCtors := symValCtors.push (← `(Lean.Parser.Command.ctor| | $cname:ident (_ : Option $baseTy)))
      else
        throwErrorAt stx s!"internal error: non-terminal '{nName}' has no type declaration"

    -- 6. Emit `classifyToken`
    let qEmptyCtor := qualSymValCtor `empty
    let mut classifyAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for td in tokenDecls do
      let some tid := termIdOf[td.name]?
        | throwErrorAt td.stx s!"internal error: unknown terminal '{td.name}'"
      let tidLit := Syntax.mkNumLit (toString tid)
      let alt ← match td.extCtorName with
        | some fullCtor =>
          let qTokCtor := mkIdent fullCtor
          let nf := td.extFieldTys.size
          if nf == 0 then
            `(Lean.Parser.Term.matchAltExpr| | $qTokCtor => ($tidLit, $qEmptyCtor))
          else
            let qSvCtor := qualSymValCtor (symValTermCtor tid)
            let vars : Array Ident := (Array.range nf).map fun k => mkIdent (Name.mkSimple s!"__v{k}")
            let pat : Term := ⟨mkNode ``Lean.Parser.Term.app #[qTokCtor.raw, mkNullNode (vars.map (·.raw))]⟩
            let mut valTuple : Term := vars[nf - 1]!
            for revIdx in [1:nf] do
              let v := vars[nf - 1 - revIdx]!
              valTuple ← `(($v, $valTuple))
            `(Lean.Parser.Term.matchAltExpr| | $pat => ($tidLit, $qSvCtor $valTuple))
        | none =>
          let qTokCtor := qualTokenCtor td.name
          match extraTokTy, td.payloadTy with
          | none, none =>
            `(Lean.Parser.Term.matchAltExpr| | $qTokCtor => ($tidLit, $qEmptyCtor))
          | none, some _ =>
            let qSvCtor := qualSymValCtor (symValTermCtor tid)
            `(Lean.Parser.Term.matchAltExpr| | $qTokCtor v => ($tidLit, $qSvCtor v))
          | some _, none =>
            let qSvCtor := qualSymValCtor (symValTermCtor tid)
            `(Lean.Parser.Term.matchAltExpr| | $qTokCtor e => ($tidLit, $qSvCtor e))
          | some _, some _ =>
            let qSvCtor := qualSymValCtor (symValTermCtor tid)
            `(Lean.Parser.Term.matchAltExpr| | $qTokCtor e v => ($tidLit, $qSvCtor (e, v)))
      classifyAlts := classifyAlts.push alt

    -- 7. Emit `reduceAction`
    let isPureParser : Bool := !hasExtraArg && rules.all (·.actionKind == .pure)
    let valuesIdent := mkIdent `values
    let baseIdent := mkIdent `base
    let mut reduceAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for r in grammar.rules do
      if r.id == 0 then
        continue
      let rIdLit := Syntax.mkNumLit (toString r.id)
      let qLhsCtor := qualSymValCtor (symValNonTermCtor r.lhs)
      match r.userIdx with
      | some uIdx =>
        let pr := rules[uIdx]!
        let some lhsDecl := nonTermMap[pr.lhs]?
          | throwErrorAt pr.stx s!"internal error: missing LHS '{pr.lhs}'"
        let lhsTy := lhsDecl.ty
        let body := pr.actionTerm
        let mut expr ←
          if isPureParser then
            `(let __yuzu_res : $lhsTy := $body; $qLhsCtor __yuzu_res)
          else
            match pr.actionKind with
            | .pure =>
              `(let __yuzu_res : $lhsTy := $body; Yuzu.ReduceResult.ok ($qLhsCtor __yuzu_res) $extraArgId)
            | .fallible =>
              `(match ($body : Except $errTyTerm $lhsTy) with
                | Except.ok __yuzu_res => Yuzu.ReduceResult.ok ($qLhsCtor __yuzu_res) $extraArgId
                | Except.error __yuzu_err => Yuzu.ReduceResult.error (Yuzu.ParseError.custom __yuzu_err))
            | .stateful =>
              `(match StateT.run ($body : StateT $extraArgTyTerm (Except $errTyTerm) $lhsTy) $extraArgId with
                | Except.ok (__yuzu_res, __yuzu_extra') => Yuzu.ReduceResult.ok ($qLhsCtor __yuzu_res) __yuzu_extra'
                | Except.error __yuzu_err => Yuzu.ReduceResult.error (Yuzu.ParseError.custom __yuzu_err))

        -- Wrap with RHS argument matchers from right to left
        for revIdx in [:pr.rhs.size] do
          let idx := pr.rhs.size - 1 - revIdx
          let item := pr.rhs[idx]!
          match r.rhs[idx]! with
          | .term tid =>
            let hasPair := hasPairPayloadDecl extraTokTy tokenMap[item.symName]?
            let ctors := if isUnitTerm item.symName then #[] else fallbackCtorsOf.getD tid #[symValTermCtor tid]
            expr ← wrapBinding valuesIdent baseIdent idx ctors item.binding hasPair isPureParser expr
          | .nonTerm nid =>
            expr ← wrapBinding valuesIdent baseIdent idx #[symValNonTermCtor nid] item.binding false isPureParser expr

        let alt ← `(Lean.Parser.Term.matchAltExpr| | $rIdLit => $expr)
        reduceAlts := reduceAlts.push alt
      | none =>
        -- Auto-expanded optional helper rule (`X? ::= ε` or `X? ::= X`)
        if let some (baseCtors, _) := optHelperInfo[r.lhs]? then
          if r.rhs.isEmpty then
            let alt ←
              if isPureParser then
                `(Lean.Parser.Term.matchAltExpr| | $rIdLit => $qLhsCtor none)
              else
                `(Lean.Parser.Term.matchAltExpr| | $rIdLit => Yuzu.ReduceResult.ok ($qLhsCtor none) $extraArgId)
            reduceAlts := reduceAlts.push alt
          else
            let alt ←
              if baseCtors.isEmpty then
                if isPureParser then
                  `(Lean.Parser.Term.matchAltExpr| | $rIdLit => $qLhsCtor (some ()))
                else
                  `(Lean.Parser.Term.matchAltExpr| | $rIdLit => Yuzu.ReduceResult.ok ($qLhsCtor (some ())) $extraArgId)
              else
                let mut innerAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
                for cn in baseCtors do
                  let qBaseCtor := qualSymValCtor cn
                  if isPureParser then
                    innerAlts := innerAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $qBaseCtor v => $qLhsCtor (some v)))
                  else
                    innerAlts := innerAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $qBaseCtor v => Yuzu.ReduceResult.ok ($qLhsCtor (some v)) $extraArgId))
                if isPureParser then
                  innerAlts := innerAlts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $qEmptyCtor))
                else
                  innerAlts := innerAlts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => Yuzu.ReduceResult.error (Yuzu.ParseError.internalError "yuzu internal error: optional symbol type mismatch")))
                `(Lean.Parser.Term.matchAltExpr| | $rIdLit => match ($valuesIdent)[$baseIdent]! with $innerAlts:matchAlt*)
            reduceAlts := reduceAlts.push alt

    -- Catch-all branch for `reduceAction`
    if isPureParser then
      reduceAlts := reduceAlts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $qEmptyCtor))
    else
      reduceAlts := reduceAlts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => Yuzu.ReduceResult.error (Yuzu.ParseError.internalError "yuzu internal error: invalid rule id")))

    -- Build `termNames` literal array
    let termNameLits : Array Term := grammar.termNames.map fun s => Syntax.mkStrLit s
    let encodedLit : Term := Syntax.mkStrLit encodedTable
    let qStartCtor := qualSymValCtor (symValNonTermCtor grammar.startNonTerm)

    -- 8. Elaborate generated namespace & definitions (unhygienic user-facing names via mkIdent)
    let svId := mkIdent `SymVal
    let tableId := mkIdent `table
    let classifyId := mkIdent `classifyToken
    let reduceId := mkIdent `reduceAction
    let parseErrId := mkIdent `ParseError
    let parserId := mkIdent `Parser
    let initId := mkIdent `Parser.init
    let extraFnId := mkIdent `Parser.extra
    let expectedId := mkIdent `Parser.expectedTokens
    let parseFnId := mkIdent `Parser.parse
    let parseChunkId := mkIdent `Parser.parseArray
    let endOfInputId := mkIdent `Parser.endOfInput
    let parseListId := mkIdent `parseList
    let parseArrayId := mkIdent `parseArray
    let parseStreamId := mkIdent `parseStream
    let parseStreamWithId := mkIdent `parseStreamWith
    let streamStateId := mkIdent `σ
    let streamLexErrId := mkIdent `LexErr

    let svTyTerm ← applyNamedArgs svId namedArgs
    let parseErrTyTerm ← applyNamedArgs parseErrId errNamedArgs
    let parserTyTerm ← applyNamedArgs parserId namedArgs
    let classifyApp ← applyNamedArgs classifyId namedArgs
    let reduceApp ← applyNamedArgs reduceId namedArgs

    elabCommand (← `(command| namespace $parserName))

    match extTokTy with
    | some extTy =>
      elabCommand (← `(command|
        abbrev $tokId $tokBinders* := $extTy))
    | none =>
      elabCommand (← `(command|
        inductive $tokId $tokBinders* where
          $tokenCtors*
        deriving Repr, BEq))

    elabCommand (← `(command|
      private inductive $svId $binders* where
        $symValCtors*
      deriving Inhabited))

    elabCommand (← `(command|
      abbrev $parseErrId $errBinders* := Yuzu.ParseError $tokTyTerm $errTyTerm))

    elabCommand (← `(command|
      def $tableId : Yuzu.ParseTable :=
        Yuzu.ParseTable.decodeCompact #[$termNameLits,*] $encodedLit))

    elabCommand (← `(command|
      @[inline]
      private def $classifyId $implicitBinders* (tok : $tokTyTerm) : UInt32 × $svTyTerm :=
        match tok with
        $classifyAlts:matchAlt*))

    if isPureParser then
      elabCommand (← `(command|
        private def $reduceId $implicitBinders* (ruleId : UInt32) ($valuesIdent : @& Array $svTyTerm) ($baseIdent : Nat) : $svTyTerm :=
          match ruleId with
          $reduceAlts:matchAlt*))
    else
      elabCommand (← `(command|
        private def $reduceId $implicitBinders* (ruleId : UInt32) ($valuesIdent : @& Array $svTyTerm) ($baseIdent : Nat) ($extraArgId : $extraArgTyTerm) :
            Yuzu.ReduceResult $tokTyTerm $errTyTerm $svTyTerm $extraArgTyTerm :=
          match ruleId with
          $reduceAlts:matchAlt*))

    elabCommand (← `(command|
      structure $parserId $binders* where
        private state : Yuzu.ParserState $svTyTerm $extraArgTyTerm))

    if hasExtraArg then
      elabCommand (← `(command|
        def $initId $binders* (extra : $extraArgTyTerm) : $parserTyTerm :=
          ⟨Yuzu.ParserState.init extra⟩))
      elabCommand (← `(command|
        def $extraFnId $implicitBinders* (p : $parserTyTerm) : $extraArgTyTerm :=
          let ⟨st⟩ := p
          st.extra))
    else
      elabCommand (← `(command|
        def $initId $binders* : $parserTyTerm :=
          ⟨Yuzu.ParserState.init ()⟩))

    elabCommand (← `(command|
      def $expectedId $implicitBinders* (p : $parserTyTerm) : Array String :=
        let ⟨st⟩ := p
        st.expectedTokens $tableId))

    if isPureParser then
      elabCommand (← `(command|
        def $parseFnId $implicitBinders* (p : $parserTyTerm) (tok : $tokTyTerm) : Except $parseErrTyTerm $parserTyTerm :=
          let ⟨st⟩ := p
          let (tid, v) := $classifyApp tok
          match Yuzu.ParserState.stepPure $tableId $reduceApp st tok tid v with
          | Except.ok st' => Except.ok ⟨st'⟩
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        def $parseChunkId $implicitBinders* (p : $parserTyTerm) (tokens : @& Array $tokTyTerm) : Except $parseErrTyTerm $parserTyTerm :=
          let ⟨st⟩ := p
          match Yuzu.ParserState.stepArrayPure $tableId $classifyApp $reduceApp st tokens with
          | Except.ok st' => Except.ok ⟨st'⟩
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        def $endOfInputId $implicitBinders* (p : $parserTyTerm) : Except $parseErrTyTerm $startTyTerm :=
          let ⟨st⟩ := p
          match Yuzu.ParserState.finishPure $tableId $reduceApp st with
          | Except.ok ($qStartCtor res) => Except.ok res
          | Except.ok _ => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        def $parseListId $binders* (tokens : List $tokTyTerm) : Except $parseErrTyTerm $startTyTerm :=
          match Yuzu.ParserState.parseListPure $tableId $classifyApp $reduceApp tokens with
          | Except.ok ($qStartCtor res) => Except.ok res
          | Except.ok _ => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        def $parseArrayId $binders* (tokens : Array $tokTyTerm) : Except $parseErrTyTerm $startTyTerm :=
          match Yuzu.ParserState.parseArrayPure $tableId $classifyApp $reduceApp tokens with
          | Except.ok ($qStartCtor res) => Except.ok res
          | Except.ok _ => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        @[inline]
        def $parseStreamWithId $binders* {$streamStateId $streamLexErrId : Type}
            (nextToken : $streamStateId → Yuzu.StreamStep $tokTyTerm $streamStateId $streamLexErrId) (init : $streamStateId) :
            Except (Sum $streamLexErrId $parseErrTyTerm) $startTyTerm :=
          match Yuzu.ParserState.parseStreamPure $tableId $classifyApp $reduceApp nextToken init with
          | Except.ok ($qStartCtor res) => Except.ok res
          | Except.ok _ => Except.error (Sum.inr (Yuzu.ParseError.internalError "unexpected start value variant"))
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        @[inline]
        def $parseStreamId $binders* {$streamStateId : Type}
            (nextToken : $streamStateId → Option ($tokTyTerm × $streamStateId)) (init : $streamStateId) :
            Except $parseErrTyTerm $startTyTerm :=
          let step (s : $streamStateId) : Yuzu.StreamStep $tokTyTerm $streamStateId Empty :=
            match nextToken s with
            | some (t, s') => .token t s'
            | none => .eof
          match Yuzu.ParserState.parseStreamPure $tableId $classifyApp $reduceApp step init with
          | Except.ok ($qStartCtor res) => Except.ok res
          | Except.ok _ => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
          | Except.error (Sum.inl e) => nomatch e
          | Except.error (Sum.inr e) => Except.error e))
    else
      elabCommand (← `(command|
        def $parseFnId $implicitBinders* (p : $parserTyTerm) (tok : $tokTyTerm) : Except $parseErrTyTerm $parserTyTerm :=
          let ⟨st⟩ := p
          let (tid, v) := $classifyApp tok
          match Yuzu.ParserState.stepSlice $tableId $reduceApp st tok tid v with
          | Except.ok st' => Except.ok ⟨st'⟩
          | Except.error e => Except.error e))
      elabCommand (← `(command|
        def $parseChunkId $implicitBinders* (p : $parserTyTerm) (tokens : @& Array $tokTyTerm) : Except $parseErrTyTerm $parserTyTerm :=
          let ⟨st⟩ := p
          match Yuzu.ParserState.stepArraySlice $tableId $classifyApp $reduceApp st tokens with
          | Except.ok st' => Except.ok ⟨st'⟩
          | Except.error e => Except.error e))

      if hasExtraArg then
        elabCommand (← `(command|
          def $endOfInputId $implicitBinders* (p : $parserTyTerm) : Except $parseErrTyTerm ($startTyTerm × $extraArgTyTerm) :=
            let ⟨st⟩ := p
            match Yuzu.ParserState.finishSlice $tableId $reduceApp st with
            | Except.ok ($qStartCtor res, extra') => Except.ok (res, extra')
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          def $parseListId $binders* (extra : $extraArgTyTerm) (tokens : List $tokTyTerm) : Except $parseErrTyTerm ($startTyTerm × $extraArgTyTerm) :=
            match Yuzu.ParserState.parseListSlice $tableId $classifyApp $reduceApp extra tokens with
            | Except.ok ($qStartCtor res, extra') => Except.ok (res, extra')
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          def $parseArrayId $binders* (extra : $extraArgTyTerm) (tokens : Array $tokTyTerm) : Except $parseErrTyTerm ($startTyTerm × $extraArgTyTerm) :=
            match Yuzu.ParserState.parseArraySlice $tableId $classifyApp $reduceApp extra tokens with
            | Except.ok ($qStartCtor res, extra') => Except.ok (res, extra')
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          @[inline]
          def $parseStreamWithId $binders* {$streamStateId $streamLexErrId : Type} (extra : $extraArgTyTerm)
              (nextToken : $streamStateId → Yuzu.StreamStep $tokTyTerm $streamStateId $streamLexErrId) (init : $streamStateId) :
              Except (Sum $streamLexErrId $parseErrTyTerm) ($startTyTerm × $extraArgTyTerm) :=
            match Yuzu.ParserState.parseStreamSlice $tableId $classifyApp $reduceApp extra nextToken init with
            | Except.ok ($qStartCtor res, extra') => Except.ok (res, extra')
            | Except.ok (_, _) => Except.error (Sum.inr (Yuzu.ParseError.internalError "unexpected start value variant"))
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          @[inline]
          def $parseStreamId $binders* {$streamStateId : Type} (extra : $extraArgTyTerm)
              (nextToken : $streamStateId → Option ($tokTyTerm × $streamStateId)) (init : $streamStateId) :
              Except $parseErrTyTerm ($startTyTerm × $extraArgTyTerm) :=
            let step (s : $streamStateId) : Yuzu.StreamStep $tokTyTerm $streamStateId Empty :=
              match nextToken s with
              | some (t, s') => .token t s'
              | none => .eof
            match Yuzu.ParserState.parseStreamSlice $tableId $classifyApp $reduceApp extra step init with
            | Except.ok ($qStartCtor res, extra') => Except.ok (res, extra')
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error (Sum.inl e) => nomatch e
            | Except.error (Sum.inr e) => Except.error e))
      else
        elabCommand (← `(command|
          def $endOfInputId $implicitBinders* (p : $parserTyTerm) : Except $parseErrTyTerm $startTyTerm :=
            let ⟨st⟩ := p
            match Yuzu.ParserState.finishSlice $tableId $reduceApp st with
            | Except.ok ($qStartCtor res, _) => Except.ok res
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          def $parseListId $binders* (tokens : List $tokTyTerm) : Except $parseErrTyTerm $startTyTerm :=
            match Yuzu.ParserState.parseListSlice $tableId $classifyApp $reduceApp () tokens with
            | Except.ok ($qStartCtor res, _) => Except.ok res
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          def $parseArrayId $binders* (tokens : Array $tokTyTerm) : Except $parseErrTyTerm $startTyTerm :=
            match Yuzu.ParserState.parseArraySlice $tableId $classifyApp $reduceApp () tokens with
            | Except.ok ($qStartCtor res, _) => Except.ok res
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          @[inline]
          def $parseStreamWithId $binders* {$streamStateId $streamLexErrId : Type}
              (nextToken : $streamStateId → Yuzu.StreamStep $tokTyTerm $streamStateId $streamLexErrId) (init : $streamStateId) :
              Except (Sum $streamLexErrId $parseErrTyTerm) $startTyTerm :=
            match Yuzu.ParserState.parseStreamSlice $tableId $classifyApp $reduceApp () nextToken init with
            | Except.ok ($qStartCtor res, _) => Except.ok res
            | Except.ok (_, _) => Except.error (Sum.inr (Yuzu.ParseError.internalError "unexpected start value variant"))
            | Except.error e => Except.error e))
        elabCommand (← `(command|
          @[inline]
          def $parseStreamId $binders* {$streamStateId : Type}
              (nextToken : $streamStateId → Option ($tokTyTerm × $streamStateId)) (init : $streamStateId) :
              Except $parseErrTyTerm $startTyTerm :=
            let step (s : $streamStateId) : Yuzu.StreamStep $tokTyTerm $streamStateId Empty :=
              match nextToken s with
              | some (t, s') => .token t s'
              | none => .eof
            match Yuzu.ParserState.parseStreamSlice $tableId $classifyApp $reduceApp () step init with
            | Except.ok ($qStartCtor res, _) => Except.ok res
            | Except.ok (_, _) => Except.error (Yuzu.ParseError.internalError "unexpected start value variant")
            | Except.error (Sum.inl e) => nomatch e
            | Except.error (Sum.inr e) => Except.error e))

    elabCommand (← `(command| end $parserName))
  | _ => throwUnsupportedSyntax

end Yuzu.Elab
