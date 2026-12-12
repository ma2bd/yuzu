import Std.Data.HashMap

/-!
# Normalized Context-Free Grammar IR

Defines the core grammar representation (`Grammar`, `Rule`, `Symbol`, `Prec`, `Assoc`)
and the name-based `GrammarBuilder` used by both `Yuzu.Elab` and programmatic callers.
-/

namespace Yuzu

/-- Associativity for operator precedence conflict resolution. -/
inductive Assoc where
  | left
  | right
  | nonassoc
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Precedence level (higher `level` binds tighter) and associativity. -/
structure Prec where
  level : Nat
  assoc : Assoc
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A grammar symbol: either a terminal (`term id`) or a non-terminal (`nonTerm id`). -/
inductive Symbol where
  | term (id : Nat)
  | nonTerm (id : Nat)
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord Symbol where
  compare
    | .term a, .term b => compare a b
    | .term _, .nonTerm _ => .lt
    | .nonTerm _, .term _ => .gt
    | .nonTerm a, .nonTerm b => compare a b

/-- A single context-free grammar production `lhs ::= rhs`. -/
structure Rule where
  id : Nat
  lhs : Nat
  rhs : Array Symbol
  prec : Option Prec := none
  /-- Optional tag linking back to a user-level rule index (e.g., for actions/diagnostics). -/
  userIdx : Option Nat := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A normalized, augmented context-free grammar ready for LR(1) construction.

Invariants enforced by `GrammarBuilder.build`:
- `termNames[0]! = "$EOF"` (terminal `0` is always end-of-input).
- `nonTermNames[0]! = "$START"` (non-terminal `0` is always the augmented start symbol).
- `rules[0]!` is always `$START ::= [Symbol.nonTerm startNonTerm]`.
- `termPrecs.size = termNames.size`.
-/
structure Grammar where
  termNames : Array String
  termPrecs : Array (Option Prec)
  nonTermNames : Array String
  rules : Array Rule
  startNonTerm : Nat
  /-- Fallback terminal ID per terminal (`fallbacks[src] = some dst`). -/
  fallbacks : Array (Option Nat) := #[]
  /-- Optional wildcard terminal ID matching any otherwise-unhandled terminal. -/
  wildcardTerm : Option Nat := none
  deriving Repr, BEq, Inhabited

namespace Grammar

def eofId : Nat := 0
def augStartId : Nat := 0

def numTerms (g : Grammar) : Nat := g.termNames.size
def numNonTerms (g : Grammar) : Nat := g.nonTermNames.size
def numRules (g : Grammar) : Nat := g.rules.size

def termName (g : Grammar) (id : Nat) : String :=
  g.termNames.getD id s!"<term:{id}>"

def nonTermName (g : Grammar) (id : Nat) : String :=
  g.nonTermNames.getD id s!"<nonterm:{id}>"

def symbolName (g : Grammar) : Symbol → String
  | .term id => g.termName id
  | .nonTerm id => g.nonTermName id

def termPrec (g : Grammar) (id : Nat) : Option Prec :=
  g.termPrecs.getD id none

/-- Format a rule `lhs ::= rhs` in human-readable form. -/
def formatRule (g : Grammar) (r : Rule) : String :=
  let lhs := g.nonTermName r.lhs
  if r.rhs.isEmpty then
    s!"{lhs} ::= ε"
  else
    let rhs := " ".intercalate (r.rhs.toList.map g.symbolName)
    s!"{lhs} ::= {rhs}"

/-- Format an LR item `lhs ::= α • β` in human-readable form. -/
def formatItem (g : Grammar) (ruleId : Nat) (dot : Nat) : String :=
  match g.rules[ruleId]? with
  | none => s!"<invalid rule {ruleId}>"
  | some r =>
    let lhs := g.nonTermName r.lhs
    let before := (r.rhs.extract 0 dot).toList.map g.symbolName
    let after := (r.rhs.extract dot r.rhs.size).toList.map g.symbolName
    let parts := before ++ ["•"] ++ after
    s!"{lhs} ::= {" ".intercalate parts}"

/-- Group rule IDs by their LHS non-terminal for fast lookup. -/
def rulesByLhs (g : Grammar) : Array (Array Nat) := Id.run do
  let mut res : Array (Array Nat) := Array.replicate g.numNonTerms #[]
  for r in g.rules do
    if h : r.lhs < res.size then
      res := res.set r.lhs (res[r.lhs].push r.id)
  return res

end Grammar

/-- Unresolved rule recorded by `GrammarBuilder` before symbol resolution. -/
private structure PendingRule where
  lhs : String
  rhs : Array String
  precOverride : Option String
  userIdx : Option Nat

/-- Pure builder for constructing validated `Grammar` values by symbol name. -/
structure GrammarBuilder where
  private termNames : Array String := #["$EOF"]
  private termMap : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert "$EOF" 0
  private nonTermNames : Array String := #["$START"]
  private nonTermMap : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert "$START" 0
  private precs : Std.HashMap String Prec := {}
  private nextPrecLevel : Nat := 1
  private startName : Option String := none
  private pendingRules : Array PendingRule := #[]
  private optHelpers : Std.HashMap String String := {}
  private pendingFallbacks : Array (String × List String) := #[]
  private wildcardName : Option String := none

namespace GrammarBuilder

def empty : GrammarBuilder := {}

/-- Declare a terminal symbol. Duplicate declarations are idempotent. -/
def addTerminal (b : GrammarBuilder) (name : String) : GrammarBuilder :=
  if b.termMap.contains name then b
  else
    let id := b.termNames.size
    { b with
      termNames := b.termNames.push name
      termMap := b.termMap.insert name id }

/-- Declare multiple terminal symbols. -/
def addTerminals (b : GrammarBuilder) (names : List String) : GrammarBuilder :=
  names.foldl addTerminal b

/-- Declare a non-terminal symbol. Duplicate declarations are idempotent. -/
def addNonTerminal (b : GrammarBuilder) (name : String) : GrammarBuilder :=
  if b.nonTermMap.contains name then b
  else
    let id := b.nonTermNames.size
    { b with
      nonTermNames := b.nonTermNames.push name
      nonTermMap := b.nonTermMap.insert name id }

/-- Declare multiple non-terminal symbols. -/
def addNonTerminals (b : GrammarBuilder) (names : List String) : GrammarBuilder :=
  names.foldl addNonTerminal b

/-- Set the start non-terminal (declaring it if not already present). -/
def setStart (b : GrammarBuilder) (name : String) : GrammarBuilder :=
  let b := b.addNonTerminal name
  { b with startName := some name }

/-- Add a precedence level (each subsequent call binds tighter than earlier calls).
Names may be real terminals or pseudo-terminals used in rule precedence overrides. -/
def addPrec (b : GrammarBuilder) (assoc : Assoc) (names : List String) : GrammarBuilder :=
  let p : Prec := { level := b.nextPrecLevel, assoc := assoc }
  let precs := names.foldl (fun m n => m.insert n p) b.precs
  { b with precs := precs, nextPrecLevel := b.nextPrecLevel + 1 }

/-- Declare `target` as the fallback terminal for each terminal in `sources`. -/
def addFallback (b : GrammarBuilder) (target : String) (sources : List String) : GrammarBuilder :=
  { b with pendingFallbacks := b.pendingFallbacks.push (target, sources) }

/-- Declare `name` as the wildcard terminal matching any otherwise-unhandled token. -/
def setWildcard (b : GrammarBuilder) (name : String) : GrammarBuilder :=
  { b with wildcardName := some name }

/-- Add a production rule `lhs ::= rhs`.
Any RHS entry ending in `?` (e.g. `"args?"`) is automatically expanded into a helper
nullable non-terminal `args? ::= ε | args`. -/
def addRule (b : GrammarBuilder) (lhs : String) (rhs : List String)
    (precOverride : Option String := none) (userIdx : Option Nat := none) : GrammarBuilder :=
  let b := b.addNonTerminal lhs
  let (b, resolvedRhs) := rhs.foldl (init := (b, #[])) fun (b, acc) sym =>
    if sym.endsWith "?" && sym.length > 1 then
      let base := (sym.dropEnd 1).toString
      let b := b.addNonTerminal sym
      let b :=
        if b.optHelpers.contains sym then b
        else { b with optHelpers := b.optHelpers.insert sym base }
      (b, acc.push sym)
    else
      (b, acc.push sym)
  let b :=
    if b.startName.isNone then { b with startName := some lhs } else b
  { b with
    pendingRules := b.pendingRules.push {
      lhs := lhs
      rhs := resolvedRhs
      precOverride := precOverride
      userIdx := userIdx
    } }

private def resolveSymbol (b : GrammarBuilder) (name : String) : Except String Symbol :=
  match b.termMap[name]?, b.nonTermMap[name]? with
  | some _, some _ =>
    .error s!"symbol '{name}' is declared as both a terminal and a non-terminal"
  | some tid, none => .ok (.term tid)
  | none, some nid => .ok (.nonTerm nid)
  | none, none => .error s!"undeclared symbol '{name}'"

/-- Validate and finalize the grammar. -/
def build (b : GrammarBuilder) : Except String Grammar := do
  -- Ensure no symbol is both terminal and non-terminal
  for t in b.termNames do
    if b.nonTermMap.contains t then
      throw s!"symbol '{t}' is declared as both a terminal and a non-terminal"

  let some startName := b.startName
    | throw "grammar has no start symbol and no rules"
  let some startId := b.nonTermMap[startName]?
    | throw s!"start symbol '{startName}' is not declared as a non-terminal"

  -- Build terminal precedence array
  let termPrecs := b.termNames.map fun name => b.precs[name]?

  -- Start with augmented rule 0: $START ::= startName
  let mut rules : Array Rule := #[{
    id := 0
    lhs := Grammar.augStartId
    rhs := #[.nonTerm startId]
    prec := none
    userIdx := none
  }]

  -- Resolve user rules
  for pr in b.pendingRules do
    let some lhsId := b.nonTermMap[pr.lhs]?
      | throw s!"internal error: unknown LHS '{pr.lhs}'"
    let mut rhsSyms : Array Symbol := #[]
    let mut lastTermPrec : Option Prec := none
    for sName in pr.rhs do
      let sym ← resolveSymbol b sName
      rhsSyms := rhsSyms.push sym
      if let .term tid := sym then
        if let some p := termPrecs.getD tid none then
          lastTermPrec := some p
    let rulePrec ← match pr.precOverride with
      | none => pure lastTermPrec
      | some pName =>
        match b.precs[pName]? with
        | some p => pure (some p)
        | none => throw s!"unknown precedence symbol '{pName}' in rule for '{pr.lhs}'"
    rules := rules.push {
      id := rules.size
      lhs := lhsId
      rhs := rhsSyms
      prec := rulePrec
      userIdx := pr.userIdx
    }

  -- Emit expanded `?` optional helper rules in deterministic order
  let optEntries := b.optHelpers.toList.mergeSort (fun a b => a.1 < b.1)
  for (optName, baseName) in optEntries do
    let some optId := b.nonTermMap[optName]?
      | throw s!"internal error: unknown optional helper '{optName}'"
    let baseSym ← resolveSymbol b baseName
    rules := rules.push {
      id := rules.size
      lhs := optId
      rhs := #[]
      prec := none
      userIdx := none
    }
    rules := rules.push {
      id := rules.size
      lhs := optId
      rhs := #[baseSym]
      prec := none
      userIdx := none
    }

  -- Resolve fallbacks
  let mut fallbacks : Array (Option Nat) := Array.replicate b.termNames.size none
  for (targetName, srcNames) in b.pendingFallbacks do
    let some tgtId := b.termMap[targetName]?
      | throw s!"fallback target '{targetName}' is not a declared terminal"
    for srcName in srcNames do
      let some srcId := b.termMap[srcName]?
        | throw s!"fallback source '{srcName}' is not a declared terminal"
      if srcId == tgtId then
        throw s!"terminal '{srcName}' cannot fall back to itself"
      fallbacks := fallbacks.set! srcId (some tgtId)

  -- Resolve optional wildcard terminal
  let wildcardTerm ← match b.wildcardName with
    | none => pure none
    | some wName =>
      match b.termMap[wName]? with
      | some wid => pure (some wid)
      | none => throw s!"wildcard '{wName}' is not a declared terminal"

  return {
    termNames := b.termNames
    termPrecs := termPrecs
    nonTermNames := b.nonTermNames
    rules := rules
    startNonTerm := startId
    fallbacks := fallbacks
    wildcardTerm := wildcardTerm
  }

end GrammarBuilder

end Yuzu
