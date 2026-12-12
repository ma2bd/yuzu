import Yuzu

namespace Tests.Smt2Test

/-!
Full SMT-LIB 2.6 command grammar ported from `facebookarchive/smt2utils/smt2parser/src/parser.rs`
(108 user rules + 6 `?` optional helpers = 121 productions, 274 Pager LR(1) states, 0 conflicts).
-/

inductive Constant where
  | numeral (v : String)
  | decimal (v : String)
  | hex (v : String)
  | bin (v : String)
  | str (v : String)
  deriving Repr, BEq

inductive Index where
  | numeral (v : String)
  | symbol (s : String)
  deriving Repr, BEq

inductive Identifier where
  | simple (symbol : String)
  | indexed (symbol : String) (indices : List Index)
  deriving Repr, BEq

inductive SmtSort where
  | simple (id : Identifier)
  | parameterized (id : Identifier) (params : List SmtSort)
  deriving Repr, BEq

inductive QualIdentifier where
  | simple (id : Identifier)
  | sorted (id : Identifier) (sort : SmtSort)
  deriving Repr, BEq

inductive SExpr where
  | constant (c : Constant)
  | symbol (s : String)
  | keyword (k : String)
  | app (xs : List SExpr)
  deriving Repr, BEq

inductive AttributeValue where
  | none
  | constant (c : Constant)
  | symbol (s : String)
  | sexpr (xs : List SExpr)
  deriving Repr, BEq

inductive Term where
  | constant (c : Constant)
  | qualId (id : QualIdentifier)
  | app (fn : QualIdentifier) (args : List Term)
  | letExpr (bindings : List (String × Term)) (body : Term)
  | forallExpr (vars : List (String × SmtSort)) (body : Term)
  | existsExpr (vars : List (String × SmtSort)) (body : Term)
  | matchExpr (scrutinee : Term) (cases : List (List String × Term))
  | annotated (inner : Term) (attrs : List (String × AttributeValue))
  deriving Repr, BEq

structure ConstructorDec where
  symbol : String
  selectors : List (String × SmtSort)
  deriving Repr, BEq

structure DatatypeDec where
  parameters : List String
  constructors : List ConstructorDec
  deriving Repr, BEq

structure FunctionDec where
  name : String
  parameters : List (String × SmtSort)
  result : SmtSort
  deriving Repr, BEq

inductive Command where
  | assertCmd (term : Term)
  | checkSat
  | checkSatAssuming (lits : List (String × Bool))
  | declareConst (name : String) (sort : SmtSort)
  | declareDatatype (name : String) (dec : DatatypeDec)
  | declareDatatypes (decs : List (String × String × DatatypeDec))
  | declareFun (name : String) (params : List SmtSort) (ret : SmtSort)
  | declareSort (name : String) (arity : String)
  | defineFun (sig : FunctionDec) (body : Term)
  | defineFunRec (sig : FunctionDec) (body : Term)
  | defineFunsRec (defs : List (FunctionDec × Term))
  | defineSort (name : String) (params : List String) (body : SmtSort)
  | echo (msg : String)
  | exitCmd
  | getAssertions
  | getAssignment
  | getInfo (kw : String)
  | getModel
  | getOption (kw : String)
  | getProof
  | getUnsatAssumptions
  | getUnsatCore
  | getValue (terms : List Term)
  | pop (n : String)
  | push (n : String)
  | reset
  | resetAssertions
  | setInfo (kw : String) (val : AttributeValue)
  | setLogic (name : String)
  | setOption (kw : String) (val : AttributeValue)
  deriving Repr, BEq

yuzu Smt2Parser where
  %error String

  token Keyword : String
  token Symbol : String
  token Numeral : String
  token Decimal : String
  token Hexadecimal : String
  token Binary : String
  token Str : String

  token LeftParen RightParen Underscore As Let Forall Exists Match Exclam Par
  token Assert CheckSat CheckSatAssuming DeclareConst DeclareDatatype DeclareDatatypes
  token DeclareFun DeclareSort DefineFun DefineFunRec DefineFunsRec DefineSort
  token Echo Exit GetAssertions GetAssignment GetInfo GetModel GetOption GetProof
  token GetUnsatAssumptions GetUnsatCore GetValue Pop Push Reset ResetAssertions
  token SetInfo SetLogic SetOption

  rule bound_symbol : String
    | Symbol(s) => s

  rule fresh_symbol : String
    | Symbol(s) => s

  rule any_symbol : String
    | Symbol(s) => s

  rule keyword : String
    | Keyword(k) => k

  rule fresh_symbols : List String
    | fresh_symbol(x) => [x]
    | fresh_symbols(xs) fresh_symbol(x) => xs ++ [x]

  rule pattern_symbols : List String
    | any_symbol(x) => [x]
    | fresh_symbols(xs) fresh_symbol(x) => xs ++ [x]

  rule attribute_value : AttributeValue
    | constant(c) => .constant c
    | bound_symbol(s) => .symbol s
    | LeftParen s_exprs?(xs) RightParen => .sexpr (xs.getD [])
    | => .none

  rule attributes : List (String × AttributeValue)
    | keyword(k) attribute_value(v) => [(k, v)]
    | attributes(xs) keyword(k) attribute_value(v) => xs ++ [(k, v)]

  rule s_expr : SExpr
    | constant(c) => .constant c
    | bound_symbol(s) => .symbol s
    | keyword(k) => .keyword k
    | LeftParen s_exprs?(xs) RightParen => .app (xs.getD [])

  rule s_exprs : List SExpr
    | s_expr(x) => [x]
    | s_exprs(xs) s_expr(x) => xs ++ [x]

  rule index : Index
    | Numeral(n) => .numeral n
    | bound_symbol(s) => .symbol s

  rule indices : List Index
    | index(x) => [x]
    | indices(xs) index(x) => xs ++ [x]

  rule identifier : Identifier
    | bound_symbol(s) => .simple s
    | LeftParen Underscore bound_symbol(s) indices(idxs) RightParen => .indexed s idxs

  rule sort : SmtSort
    | identifier(id) => .simple id
    | LeftParen identifier(id) sorts(ss) RightParen => .parameterized id ss

  rule sorts : List SmtSort
    | sort(x) => [x]
    | sorts(xs) sort(x) => xs ++ [x]

  rule qual_identifier : QualIdentifier
    | identifier(id) => .simple id
    | LeftParen As identifier(id) sort(s) RightParen => .sorted id s

  rule constant : Constant
    | Numeral(x) => .numeral x
    | Decimal(x) => .decimal x
    | Hexadecimal(x) => .hex x
    | Binary(x) => .bin x
    | Str(x) => .str x

  rule var_binding : String × Term
    | LeftParen fresh_symbol(s) term(t) RightParen => (s, t)

  rule var_bindings : List (String × Term)
    | var_binding(x) => [x]
    | var_bindings(xs) var_binding(x) => xs ++ [x]

  rule sorted_var : String × SmtSort
    | LeftParen fresh_symbol(s) sort(ty) RightParen => (s, ty)

  rule sorted_vars : List (String × SmtSort)
    | sorted_var(x) => [x]
    | sorted_vars(xs) sorted_var(x) => xs ++ [x]

  rule pattern : List String
    | any_symbol(x) => [x]
    | LeftParen pattern_symbols(xs) RightParen => xs

  rule match_case : List String × Term
    | LeftParen pattern(p) term(t) RightParen => (p, t)

  rule match_cases : List (List String × Term)
    | match_case(x) => [x]
    | match_cases(xs) match_case(x) => xs ++ [x]

  rule term : Term
    | constant(c) => .constant c
    | qual_identifier(id) => .qualId id
    | LeftParen Let LeftParen var_bindings(bs) RightParen term(t) RightParen => .letExpr bs t
    | LeftParen Forall LeftParen sorted_vars(vs) RightParen term(t) RightParen => .forallExpr vs t
    | LeftParen Exists LeftParen sorted_vars(vs) RightParen term(t) RightParen => .existsExpr vs t
    | LeftParen Match term(t) LeftParen match_cases(cs) RightParen RightParen => .matchExpr t cs
    | LeftParen Exclam term(t) attributes(attrs) RightParen => .annotated t attrs
    | LeftParen qual_identifier(id) terms(args) RightParen => .app id args

  rule terms : List Term
    | term(x) => [x]
    | terms(xs) term(x) => xs ++ [x]

  rule prop_literal : String × Bool
    | bound_symbol(x) => (x, true)
    | LeftParen Symbol(s) bound_symbol(x) RightParen =>? do
        if s != "not" then
          throw s!"invalid prop_literal: found '{s}' instead of 'not'"
        pure (x, false)

  rule prop_literals : List (String × Bool)
    | prop_literal(x) => [x]
    | prop_literals(xs) prop_literal(x) => xs ++ [x]

  rule selector_dec : String × SmtSort
    | LeftParen fresh_symbol(x) sort(s) RightParen => (x, s)

  rule selector_decs : List (String × SmtSort)
    | selector_dec(x) => [x]
    | selector_decs(xs) selector_dec(x) => xs ++ [x]

  rule constructor_dec : ConstructorDec
    | LeftParen fresh_symbol(x) selector_decs?(xs) RightParen =>
        { symbol := x, selectors := xs.getD [] }

  rule constructor_decs : List ConstructorDec
    | constructor_dec(x) => [x]
    | constructor_decs(xs) constructor_dec(x) => xs ++ [x]

  rule datatype_dec : DatatypeDec
    | LeftParen constructor_decs(xs) RightParen =>
        { parameters := [], constructors := xs }
    | LeftParen Par LeftParen fresh_symbols(ps) RightParen LeftParen constructor_decs(xs) RightParen RightParen =>
        { parameters := ps, constructors := xs }

  rule datatype_decs : List DatatypeDec
    | datatype_dec(x) => [x]
    | datatype_decs(xs) datatype_dec(x) => xs ++ [x]

  rule function_dec : FunctionDec
    | fresh_symbol(x) LeftParen sorted_vars?(xs) RightParen sort(s) =>
        { name := x, parameters := xs.getD [], result := s }

  rule function_decs : List FunctionDec
    | function_dec(x) => [x]
    | function_decs(xs) function_dec(x) => xs ++ [x]

  rule sort_dec : String × String
    | LeftParen fresh_symbol(x) Numeral(num) RightParen => (x, num)

  rule sort_decs : List (String × String)
    | sort_dec(x) => [x]
    | sort_decs(xs) sort_dec(x) => xs ++ [x]

  start command : Command
    | LeftParen Assert term(t) RightParen => .assertCmd t
    | LeftParen CheckSat RightParen => .checkSat
    | LeftParen CheckSatAssuming LeftParen prop_literals?(xs) RightParen RightParen =>
        .checkSatAssuming (xs.getD [])
    | LeftParen DeclareConst fresh_symbol(x) sort(s) RightParen => .declareConst x s
    | LeftParen DeclareDatatype fresh_symbol(s) datatype_dec(d) RightParen => .declareDatatype s d
    | LeftParen DeclareDatatypes LeftParen sort_decs(sorts) RightParen LeftParen datatype_decs(dts) RightParen RightParen =>? do
        if sorts.length != dts.length then
          throw s!"wrong number of types in declare-datatypes: {dts.length} vs {sorts.length}"
        let zipped := (sorts.zip dts).map fun ((s, a), d) => (s, a, d)
        pure (.declareDatatypes zipped)
    | LeftParen DeclareFun fresh_symbol(x) LeftParen sorts?(xs) RightParen sort(r) RightParen =>
        .declareFun x (xs.getD []) r
    | LeftParen DeclareSort fresh_symbol(x) Numeral(n) RightParen => .declareSort x n
    | LeftParen DefineFun function_dec(d) term(x) RightParen => .defineFun d x
    | LeftParen DefineFunRec function_dec(d) term(x) RightParen => .defineFunRec d x
    | LeftParen DefineFunsRec LeftParen function_decs(sigs) RightParen LeftParen terms(xs) RightParen RightParen =>? do
        if sigs.length != xs.length then
          throw s!"wrong number of bodies in define-funs-rec: {xs.length} vs {sigs.length}"
        pure (.defineFunsRec (sigs.zip xs))
    | LeftParen DefineSort fresh_symbol(x) LeftParen fresh_symbols?(xs) RightParen sort(r) RightParen =>
        .defineSort x (xs.getD []) r
    | LeftParen Echo Str(x) RightParen => .echo x
    | LeftParen Exit RightParen => .exitCmd
    | LeftParen GetAssertions RightParen => .getAssertions
    | LeftParen GetAssignment RightParen => .getAssignment
    | LeftParen GetInfo keyword(x) RightParen => .getInfo x
    | LeftParen GetModel RightParen => .getModel
    | LeftParen GetOption keyword(x) RightParen => .getOption x
    | LeftParen GetProof RightParen => .getProof
    | LeftParen GetUnsatAssumptions RightParen => .getUnsatAssumptions
    | LeftParen GetUnsatCore RightParen => .getUnsatCore
    | LeftParen GetValue terms(xs) RightParen => .getValue xs
    | LeftParen Pop Numeral(x) RightParen => .pop x
    | LeftParen Push Numeral(x) RightParen => .push x
    | LeftParen Reset RightParen => .reset
    | LeftParen ResetAssertions RightParen => .resetAssertions
    | LeftParen SetInfo keyword(k) attribute_value(v) RightParen => .setInfo k v
    | LeftParen SetLogic bound_symbol(x) RightParen => .setLogic x
    | LeftParen SetOption keyword(k) attribute_value(v) RightParen => .setOption k v

/-- Minimal SMT-LIB2 lexer for testing `Smt2Parser` end-to-end. -/
private def classifyWord (w : String) : Smt2Parser.Token :=
  match w with
  | "_" => .Underscore
  | "as" => .As
  | "let" => .Let
  | "forall" => .Forall
  | "exists" => .Exists
  | "match" => .Match
  | "!" => .Exclam
  | "par" => .Par
  | "assert" => .Assert
  | "check-sat" => .CheckSat
  | "check-sat-assuming" => .CheckSatAssuming
  | "declare-const" => .DeclareConst
  | "declare-datatype" => .DeclareDatatype
  | "declare-datatypes" => .DeclareDatatypes
  | "declare-fun" => .DeclareFun
  | "declare-sort" => .DeclareSort
  | "define-fun" => .DefineFun
  | "define-fun-rec" => .DefineFunRec
  | "define-funs-rec" => .DefineFunsRec
  | "define-sort" => .DefineSort
  | "echo" => .Echo
  | "exit" => .Exit
  | "get-assertions" => .GetAssertions
  | "get-assignment" => .GetAssignment
  | "get-info" => .GetInfo
  | "get-model" => .GetModel
  | "get-option" => .GetOption
  | "get-proof" => .GetProof
  | "get-unsat-assumptions" => .GetUnsatAssumptions
  | "get-unsat-core" => .GetUnsatCore
  | "get-value" => .GetValue
  | "pop" => .Pop
  | "push" => .Push
  | "reset" => .Reset
  | "reset-assertions" => .ResetAssertions
  | "set-info" => .SetInfo
  | "set-logic" => .SetLogic
  | "set-option" => .SetOption
  | _ =>
    if w.startsWith ":" then .Keyword (w.drop 1).toString
    else if w.startsWith "#x" then .Hexadecimal (w.drop 2).toString
    else if w.startsWith "#b" then .Binary (w.drop 2).toString
    else if w.all (·.isDigit) then .Numeral w
    else .Symbol w

private def lexSmt2 (input : String) : List Smt2Parser.Token := Id.run do
  let chars := input.toList.toArray
  let mut i := 0
  let mut out : Array Smt2Parser.Token := #[]
  while i < chars.size do
    let c := chars[i]!
    if c.isWhitespace then
      i := i + 1
    else if c == ';' then
      while i < chars.size && chars[i]! != '\n' do
        i := i + 1
    else if c == '(' then
      out := out.push .LeftParen
      i := i + 1
    else if c == ')' then
      out := out.push .RightParen
      i := i + 1
    else if c == '"' then
      i := i + 1
      let mut s := ""
      while i < chars.size && chars[i]! != '"' do
        s := s.push chars[i]!
        i := i + 1
      if i < chars.size then i := i + 1
      out := out.push (.Str s)
    else if c == '|' then
      i := i + 1
      let mut s := ""
      while i < chars.size && chars[i]! != '|' do
        s := s.push chars[i]!
        i := i + 1
      if i < chars.size then i := i + 1
      out := out.push (.Symbol s)
    else
      let mut w := ""
      while i < chars.size && !chars[i]!.isWhitespace && chars[i]! != '(' && chars[i]! != ')' && chars[i]! != ';' do
        w := w.push chars[i]!
        i := i + 1
      out := out.push (classifyWord w)
  return out.toList

private def parseSmt2 (input : String) : Except Smt2Parser.ParseError Command :=
  Smt2Parser.parseList (lexSmt2 input)

def runSmt2Tests : IO Unit := do
  -- Verify expected Pager LR(1) state count (274 states!)
  if Smt2Parser.table.numStates != 274 then
    throw (IO.userError s!"expected 274 Pager LR(1) states for Smt2Parser, got {Smt2Parser.table.numStates}")

  -- 1. echo
  match parseSmt2 "(echo \"foo\")" with
  | .ok (.echo "foo") => pure ()
  | other => throw (IO.userError s!"echo failed: {repr other}")

  -- 2. (assert (as A B))
  match parseSmt2 "(assert (as A B))" with
  | .ok (.assertCmd (.qualId (.sorted (.simple "A") (.simple (.simple "B"))))) => pure ()
  | other => throw (IO.userError s!"assert (as A B) failed: {repr other}")

  -- 3. let expression
  match parseSmt2 "(assert (let ((x (f x 2))) (= x 3)))" with
  | .ok (.assertCmd (.letExpr [("x", .app (.simple (.simple "f")) [.qualId (.simple (.simple "x")), .constant (.numeral "2")])] _)) =>
    pure ()
  | other => throw (IO.userError s!"let failed: {repr other}")

  -- 4. forall with comments + rejecting empty var list
  match parseSmt2 "(assert (forall ((x Bool) (y Int)) (f x y))\n ; comment \n )" with
  | .ok (.assertCmd (.forallExpr [("x", _), ("y", _)] _)) => pure ()
  | other => throw (IO.userError s!"forall failed: {repr other}")

  match parseSmt2 "(assert (forall () (f x y)))" with
  | .error (.syntaxError _ _) => pure ()
  | other => throw (IO.userError s!"empty forall should fail: {repr other}")

  -- 5. match + attributes
  match parseSmt2 "(assert ( ;foo\n match 3 ( (x (+ x 2)) ((Cons h t) h) ) ))" with
  | .ok (.assertCmd (.matchExpr _ [(["x"], _), (["Cons", "h", "t"], _)])) => pure ()
  | other => throw (IO.userError s!"match failed: {repr other}")

  match parseSmt2 "(assert ( ! 3 :f 1 :g (a 3) :empty ))" with
  | .ok (.assertCmd (.annotated _ [("f", .constant (.numeral "1")), ("g", .sexpr _), ("empty", .none)])) => pure ()
  | other => throw (IO.userError s!"attributes failed: {repr other}")

  -- 6. check-sat-assuming + semantic check rejecting non-`not` prop_literal
  match parseSmt2 "(check-sat-assuming (p (not q)))" with
  | .ok (.checkSatAssuming [("p", true), ("q", false)]) => pure ()
  | other => throw (IO.userError s!"check-sat-assuming failed: {repr other}")

  match parseSmt2 "(check-sat-assuming ((foo q)))" with
  | .error (.custom _) => pure ()
  | other => throw (IO.userError s!"invalid prop_literal should fail with custom error: {repr other}")

  -- 7. declare-datatypes from smt2parser's own test suite
  let dtInput := "(declare-datatypes ((T@$TypeValue 0)(T@$TypeValueArray 0)) ((($BooleanType ) ($IntegerType ) ($AddressType ) ($StrType ) ($VectorType (|t#$VectorType| T@$TypeValue) ) ($StructType (|name#$StructType| T@$TypeName) (|ts#$StructType| T@$TypeValueArray) ) ($TypeType ) ($ErrorType ) ) (($TypeValueArray (|v#$TypeValueArray| |T@[Int]$TypeValue|) (|l#$TypeValueArray| Int) ) ) ))"
  match parseSmt2 dtInput with
  | .ok (.declareDatatypes decs) =>
    if decs.length != 2 then
      throw (IO.userError s!"expected 2 datatypes, got {decs.length}")
  | other => throw (IO.userError s!"declare-datatypes failed: {repr other}")

  -- 8. declare-datatypes arity mismatch semantic error
  match parseSmt2 "(declare-datatypes ((A 0) (B 0)) (((C))))" with
  | .error (.custom _) => pure ()
  | other => throw (IO.userError s!"declare-datatypes mismatch should fail: {repr other}")

  IO.println s!"runSmt2Tests: PASS ({Smt2Parser.table.numStates} Pager LR(1) states, 0 conflicts)"

end Tests.Smt2Test
