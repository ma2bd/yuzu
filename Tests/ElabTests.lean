import Yuzu

namespace Tests.ElabTests

-- 1. Arithmetic expression parser with precedence, unary minus, and fallible division
yuzu CalcParser where
  %error String

  token Num : Int
  token Plus Minus Star Slash LParen RParen

  %left Plus Minus
  %left Star Slash
  %right UMinus

  start expr : Int
    | Num(n)                   => n
    | expr(a) Plus expr(b)     => a + b
    | expr(a) Minus expr(b)    => a - b
    | expr(a) Star expr(b)     => a * b
    | expr(a) Slash expr(b)    =>? do
        if b == 0 then
          throw "division by zero"
        else
          pure (a / b)
    | Minus expr(e) [UMinus]   => -e
    | LParen expr(e) RParen    => e

-- 2. Parser with %extra_token, optional `?` symbols, and %extra_argument + stateful `=>!`
structure Span where
  startPos : Nat
  endPos : Nat
  deriving Repr, BEq

structure CallAst where
  name : String
  nameSpan : Span
  args : List Int
  deriving Repr, BEq

yuzu CallParser where
  %error String
  %extra_token Span
  %extra_argument count : Nat

  token Ident : String
  token IntLit : Int
  token LParen RParen Comma

  start call : CallAst
    | Ident(sp, name) LParen args?(xs) RParen =>! do
        modify (· + 1)
        pure { name := name, nameSpan := sp, args := xs.getD [] }

  rule args : List Int
    | IntLit(_, n) =>! do
        modify (· + 1)
        pure [n]
    | args(xs) Comma IntLit(_, n) =>! do
        modify (· + 1)
        pure (xs ++ [n])

-- 3. Classic LR(1)-non-LALR grammar compiled with Pager LR(1) (0 conflicts, 0 warnings!)
yuzu PagerOnlyParser where
  token A B C D E

  start s : String
    | A e C => "aEc"
    | A f D => "aFd"
    | B f C => "bFc"
    | B e D => "bEd"

  rule e : Unit
    | E => ()

  rule f : Unit
    | E => ()

-- 4. `%fallback` test: soft keywords (`Select`, `From`) fall back to `Ident` when not in keyword position
yuzu FallbackParser where
  token Ident : String
  token Select : String
  token From : String
  token Semi

  %fallback Ident Select From

  start query : String × String
    | Select Ident(col) From Ident(tbl) Semi => (col, tbl)

-- 5. `%wildcard` test: `Any` matches any token inside `Skip ... End`
yuzu WildcardParser where
  token Skip End
  token Word : String
  token Num : Int
  token Any

  %wildcard Any

  start doc : Nat
    | Skip any_seq(n) End => n

  rule any_seq : Nat
    | => 0
    | any_seq(n) Any => n + 1

-- 6. `%token_class` test: both payload-bearing (`number`) and unit (`add_op` -> `Token`)
yuzu TokenClassParser where
  token DecInt : Int
  token HexInt : Int
  token Plus Minus

  %token_class number DecInt HexInt
  %token_class add_op Plus Minus

  start expr : Int
    | number(n) => n
    | expr(a) add_op(op) number(b) =>
        match op with
        | .Plus => a + b
        | .Minus => a - b
        | _ => 0

def runElabTests : IO Unit := do
  -- CalcParser tests
  match CalcParser.parseList [.Num 2, .Plus, .Num 3, .Star, .Num 4] with
  | .ok 14 => pure ()
  | other => throw (IO.userError s!"CalcParser 2+3*4 failed: {repr other}")

  match CalcParser.parseList [.Minus, .LParen, .Num 10, .Minus, .Num 3, .Minus, .Num 2, .RParen] with
  | .ok (-5) => pure ()
  | other => throw (IO.userError s!"CalcParser -(10-3-2) failed: {repr other}")

  match CalcParser.parseList [.Num 10, .Slash, .Num 0] with
  | .error (.custom "division by zero") => pure ()
  | other => throw (IO.userError s!"CalcParser div0 failed: {repr other}")

  -- Push-parser incremental test with CalcParser
  let mut p := CalcParser.Parser.init
  for tok in [CalcParser.Token.Num 6, .Star, .Num 7] do
    match p.parse tok with
    | .ok p' => p := p'
    | .error e => throw (IO.userError s!"CalcParser step failed: {repr e}")
  match p.endOfInput with
  | .ok 42 => pure ()
  | other => throw (IO.userError s!"CalcParser finish failed: {repr other}")

  -- CallParser with empty args (optional `?` -> none)
  let sp0 : Span := { startPos := 0, endPos := 3 }
  let sp1 : Span := { startPos := 3, endPos := 4 }
  let sp2 : Span := { startPos := 4, endPos := 5 }
  match CallParser.parseList 0 [.Ident sp0 "foo", .LParen sp1, .RParen sp2] with
  | .ok (ast, cnt) =>
    if ast != { name := "foo", nameSpan := sp0, args := [] } || cnt != 1 then
      throw (IO.userError s!"CallParser empty args mismatch: {repr ast}, cnt={cnt}")
  | .error e => throw (IO.userError s!"CallParser empty args failed: {repr e}")

  -- CallParser with 3 args
  match CallParser.parseList 0
      [.Ident sp0 "bar", .LParen sp1, .IntLit sp1 1, .Comma sp1, .IntLit sp1 2, .Comma sp1, .IntLit sp1 3, .RParen sp2] with
  | .ok (ast, cnt) =>
    if ast != { name := "bar", nameSpan := sp0, args := [1, 2, 3] } || cnt != 4 then
      throw (IO.userError s!"CallParser 3 args mismatch: {repr ast}, cnt={cnt}")
  | .error e => throw (IO.userError s!"CallParser 3 args failed: {repr e}")

  -- PagerOnlyParser tests
  match PagerOnlyParser.parseList [.A, .E, .C] with
  | .ok "aEc" => pure ()
  | other => throw (IO.userError s!"PagerOnlyParser aEc failed: {repr other}")
  match PagerOnlyParser.parseList [.B, .E, .C] with
  | .ok "bFc" => pure ()
  | other => throw (IO.userError s!"PagerOnlyParser bFc failed: {repr other}")
  match PagerOnlyParser.parseList [.A, .E, .D] with
  | .ok "aFd" => pure ()
  | other => throw (IO.userError s!"PagerOnlyParser aFd failed: {repr other}")
  match PagerOnlyParser.parseList [.B, .E, .D] with
  | .ok "bEd" => pure ()
  | other => throw (IO.userError s!"PagerOnlyParser bEd failed: {repr other}")

  -- FallbackParser tests: `Select` and `From` act as keywords in keyword positions
  -- and fall back to `Ident` (preserving their String payload!) in identifier positions
  match FallbackParser.parseList [.Select "select", .From "from", .From "from", .Select "select", .Semi] with
  | .ok ("from", "select") => pure ()
  | other => throw (IO.userError s!"FallbackParser failed: {repr other}")

  -- WildcardParser tests: `Any` consumes arbitrary tokens (`Word`, `Num`, `Skip`) until `End`
  match WildcardParser.parseList [.Skip, .Word "hello", .Num 42, .Skip, .Word "world", .End] with
  | .ok 4 => pure ()
  | other => throw (IO.userError s!"WildcardParser failed: {repr other}")

  -- TokenClassParser tests: `number` groups DecInt/HexInt, `add_op` groups Plus/Minus as `Token`
  match TokenClassParser.parseList [.DecInt 10, .Plus, .HexInt 16, .Minus, .DecInt 6] with
  | .ok 20 => pure ()
  | other => throw (IO.userError s!"TokenClassParser failed: {repr other}")

  -- Verify `start`, `token`, `rule` remain usable as ordinary identifiers
  let start := 1
  let token := 2
  let rule := 3
  if start + token + rule != 6 then
    throw (IO.userError "keyword hygiene check failed")

  IO.println "runElabTests: PASS"

end Tests.ElabTests
