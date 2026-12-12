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

-- 7. Generic parser with typeclass parameter (`Token` is non-generic, `Parser` is generic)
class ExprOps (α : Type) where
  lit : Int → α
  add : α → α → α
  mul : α → α → α

instance : ExprOps Int where
  lit n := n
  add a b := a + b
  mul a b := a * b

instance : ExprOps String where
  lit n := toString n
  add a b := s!"({a} + {b})"
  mul a b := s!"({a} * {b})"

yuzu GenExprParser (α : Type) [ExprOps α] where
  token Num : Int
  token Plus Star LParen RParen

  %left Plus
  %left Star

  start expr : α
    | Num(n)                 => ExprOps.lit n
    | expr(a) Plus expr(b)   => ExprOps.add a b
    | expr(a) Star expr(b)   => ExprOps.mul a b
    | LParen expr(e) RParen  => e

-- 8. Generic visitor parser with `%extra_argument` and `%error` (smt2parser-style)
class MiniVisitor (V : Type) (Out Err : outParam Type) where
  visitNum : Int → StateT V (Except Err) Out
  visitAdd : Out → Out → StateT V (Except Err) Out

structure EvalVisitor where
  ops : Nat := 0
  deriving Repr, BEq

instance : MiniVisitor EvalVisitor Int String where
  visitNum n := do modify fun s => { s with ops := s.ops + 1 }; pure n
  visitAdd a b := do modify fun s => { s with ops := s.ops + 1 }; pure (a + b)

yuzu VisitorParser (V : Type) {Out Err : Type} [MiniVisitor V Out Err] where
  %error Err
  %extra_argument vis : V

  token Num : Int
  token Plus
  %left Plus

  start expr : Out
    | Num(n)               =>! MiniVisitor.visitNum n
    | expr(a) Plus expr(b) =>! MiniVisitor.visitAdd a b

-- 9. Generic parser whose `Token` itself carries a generic type parameter
yuzu GenericTokParser (α : Type) where
  token Lit : α
  token Comma

  start items : List α
    | Lit(x) => [x]
    | items(xs) Comma Lit(x) => xs ++ [x]

-- 10. Bring-your-own external token inductive (`%token ExtLexToken`), including 0-, 1-, and 2-field ctors
inductive ExtLexToken where
  | Num (val : Int)
  | Ident (span : Span) (name : String)
  | Plus
  | Minus
  | Comment (text : String)
  deriving Repr, BEq

yuzu ExtTokParser where
  %token ExtLexToken
  %token_class op Plus Minus

  start item : String × Int
    | Ident(sp, name) op(o) Num(n) =>
        let v := match o with | .Plus => n | _ => -n
        (s!"{name}@{sp.startPos}", v)

-- 11. Generic bring-your-own external token (`%token (ExtGenToken α)`)
inductive ExtGenToken (α : Type) where
  | Val (x : α)
  | Sep
  deriving Repr, BEq

yuzu ExtGenParser (α : Type) where
  %token (ExtGenToken α)

  start vals : List α
    | Val(x) => [x]
    | vals(xs) Sep Val(x) => xs ++ [x]

-- 12. `%nonassoc`, non-`Inhabited` `%error`, and optional `?` on terminals (`Semi?`, `Num?`)
inductive StrictErr where
  | negative (n : Int)
  deriving Repr, BEq

yuzu CmpOptParser where
  %error StrictErr

  token Num : Int
  token Lt Semi

  %nonassoc Lt

  start stmt : Int × Bool
    | expr(v) Semi?(s) => (v, s.isSome)

  rule expr : Int
    | Num(n) =>? if n < 0 then throw (.negative n) else pure n
    | expr(a) Lt expr(b) => if a < b then 1 else 0

-- 13. `%allow_conflicts` + `%algorithm lalr` (dangling-else resolved cleanly by shift)
yuzu DanglingElseParser where
  %algorithm lalr
  %allow_conflicts

  token If Then Else Stmt

  start stmt : String
    | Stmt => "S"
    | If Then stmt(s) => s!"(if {s})"
    | If Then stmt(s1) Else stmt(s2) => s!"(if {s1} else {s2})"

-- 14. `%algorithm canonical` on LR(1)-non-LALR grammar + optional payload terminal (`Num?`)
yuzu CanonicalOptParser where
  %algorithm canonical

  token A B C D E
  token Num : Int

  start s : String × Option Int
    | A e C Num?(n) => ("aEc", n)
    | A f D Num?(n) => ("aFd", n)
    | B f C Num?(n) => ("bFc", n)
    | B e D Num?(n) => ("bEd", n)

  rule e : Unit
    | E => ()

  rule f : Unit
    | E => ()

-- 15. Shorthand `%extra_argument ByteArray` (default `extra` binder) + zero-copy `ByteSpan`
abbrev ByteSpan := UInt64

def ByteSpan.mk (lo len : Nat) : ByteSpan :=
  (lo.toUInt64 <<< 32) ||| len.toUInt64

def ByteSpan.decode (buf : ByteArray) (sp : ByteSpan) : String :=
  let lo := (sp >>> 32).toNat
  let len := (sp &&& 0xffffffff).toNat
  String.fromUTF8! (buf.extract lo (lo + len))

yuzu ZeroCopyKvParser where
  %extra_argument ByteArray

  token Word : ByteSpan
  token Eq

  start kv : String × String
    | Word(k) Eq Word(v) => (ByteSpan.decode extra k, ByteSpan.decode extra v)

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

  -- GenExprParser tests: instantiate same generated parser at `Int` and `String`
  match GenExprParser.parseList Int [.Num 2, .Plus, .Num 3, .Star, .Num 4] with
  | .ok 14 => pure ()
  | other => throw (IO.userError s!"GenExprParser Int failed: {repr other}")

  match GenExprParser.parseList String [.Num 2, .Plus, .Num 3, .Star, .Num 4] with
  | .ok "(2 + (3 * 4))" => pure ()
  | other => throw (IO.userError s!"GenExprParser String failed: {repr other}")

  -- Push API with dot notation on generic parser
  let mut gp := GenExprParser.Parser.init String
  for tok in [GenExprParser.Token.Num 6, .Star, .Num 7] do
    match gp.parse tok with
    | .ok gp' => gp := gp'
    | .error e => throw (IO.userError s!"GenExprParser step failed: {repr e}")
  match gp.endOfInput with
  | .ok "(6 * 7)" => pure ()
  | other => throw (IO.userError s!"GenExprParser endOfInput failed: {repr other}")

  -- VisitorParser tests
  match VisitorParser.parseList EvalVisitor {} [.Num 10, .Plus, .Num 20, .Plus, .Num 12] with
  | .ok (42, { ops := 5 }) => pure ()
  | other => throw (IO.userError s!"VisitorParser failed: {repr other}")

  -- GenericTokParser tests (generic Token payload)
  match GenericTokParser.parseList String [.Lit "a", .Comma, .Lit "b", .Comma, .Lit "c"] with
  | .ok ["a", "b", "c"] => pure ()
  | other => throw (IO.userError s!"GenericTokParser failed: {repr other}")

  -- Chunked push (`Parser.parseArray`) test on CalcParser
  let mut cp := CalcParser.Parser.init
  match cp.parseArray #[.Num 2, .Plus] with
  | .ok cp' => cp := cp'
  | .error e => throw (IO.userError s!"CalcParser chunk 1 failed: {repr e}")
  match cp.parseArray #[.Num 3, .Star, .Num 4] with
  | .ok cp' => cp := cp'
  | .error e => throw (IO.userError s!"CalcParser chunk 2 failed: {repr e}")
  match cp.endOfInput with
  | .ok 14 => pure ()
  | other => throw (IO.userError s!"CalcParser chunked endOfInput failed: {repr other}")

  -- Pull streaming (`parseStream` & `parseStreamWith`) tests
  let streamToks : Array CalcParser.Token := #[.LParen, .Num 10, .Plus, .Num 5, .RParen, .Star, .Num 2]
  match CalcParser.parseStream (fun i =>
      if h : i < streamToks.size then some (streamToks[i], i + 1) else none) 0 with
  | .ok 30 => pure ()
  | other => throw (IO.userError s!"CalcParser.parseStream failed: {repr other}")

  match CalcParser.parseStreamWith (LexErr := String) (fun i =>
      if i == 1 then .error "bad char"
      else if h : i < streamToks.size then .token streamToks[i] (i + 1)
      else .eof) 0 with
  | .error (.inl "bad char") => pure ()
  | other => throw (IO.userError s!"CalcParser.parseStreamWith lex error failed: {repr other}")

  -- Bring-your-own external token (`%token ExtLexToken`) tests
  let extSp : Span := { startPos := 7, endPos := 10 }
  match ExtTokParser.parseList [ExtLexToken.Ident extSp "foo", .Minus, .Num 5] with
  | .ok ("foo@7", -5) => pure ()
  | other => throw (IO.userError s!"ExtTokParser failed: {repr other}")

  -- Unused constructor (`Comment`) cleanly produces syntaxError
  match ExtTokParser.parseList [ExtLexToken.Comment "hi"] with
  | .error (.syntaxError (some (.Comment "hi")) _) => pure ()
  | other => throw (IO.userError s!"ExtTokParser unused ctor should fail: {repr other}")

  -- Generic external token (`%token (ExtGenToken α)`) test
  match ExtGenParser.parseList Nat [ExtGenToken.Val 1, .Sep, .Val 2, .Sep, .Val 3] with
  | .ok [1, 2, 3] => pure ()
  | other => throw (IO.userError s!"ExtGenParser failed: {repr other}")

  -- `%nonassoc`, non-`Inhabited` `%error`, and optional unit terminal (`Semi?`) tests
  match CmpOptParser.parseArray #[.Num 1, .Lt, .Num 2, .Semi] with
  | .ok (1, true) => pure ()
  | other => throw (IO.userError s!"CmpOptParser 1 < 2; failed: {repr other}")

  match CmpOptParser.parseList [.Num 5, .Lt, .Num 2] with
  | .ok (0, false) => pure ()
  | other => throw (IO.userError s!"CmpOptParser 5 < 2 failed: {repr other}")

  -- Non-associative chaining `1 < 2 < 3` MUST be rejected with syntaxError
  match CmpOptParser.parseList [.Num 1, .Lt, .Num 2, .Lt, .Num 3] with
  | .error (.syntaxError (some .Lt) _) => pure ()
  | other => throw (IO.userError s!"CmpOptParser 1 < 2 < 3 should fail: {repr other}")

  -- Non-Inhabited custom error propagation
  match CmpOptParser.parseList [.Num (-7)] with
  | .error (.custom (.negative (-7))) => pure ()
  | other => throw (IO.userError s!"CmpOptParser negative error failed: {repr other}")

  -- `%allow_conflicts` + `%algorithm lalr` dangling-else: `Else` binds to inner `If`
  match DanglingElseParser.parseList [.If, .Then, .If, .Then, .Stmt, .Else, .Stmt] with
  | .ok "(if (if S else S))" => pure ()
  | other => throw (IO.userError s!"DanglingElseParser failed: {repr other}")

  -- `%algorithm canonical` + optional payload terminal (`Num?`)
  match CanonicalOptParser.parseList [.B, .E, .C, .Num 99] with
  | .ok ("bFc", some 99) => pure ()
  | other => throw (IO.userError s!"CanonicalOptParser some failed: {repr other}")

  match CanonicalOptParser.parseList [.A, .E, .C] with
  | .ok ("aEc", none) => pure ()
  | other => throw (IO.userError s!"CanonicalOptParser none failed: {repr other}")

  -- Shorthand `%extra_argument ByteArray` (default `extra` binder) + zero-copy `ByteSpan`
  let kvBuf := "hello=world".toUTF8
  match ZeroCopyKvParser.parseArray kvBuf #[.Word (ByteSpan.mk 0 5), .Eq, .Word (ByteSpan.mk 6 5)] with
  | .ok (("hello", "world"), _) => pure ()
  | .ok (kv, _) => throw (IO.userError s!"ZeroCopyKvParser mismatch: {repr kv}")
  | .error e => throw (IO.userError s!"ZeroCopyKvParser failed: {repr e}")

  -- Exercise `parseArray`, `Parser.parseArray`, `Parser.expectedTokens`, `parseStream`, `parseStreamWith`
  -- on the pure-action codegen branch (`isPureParser = true`)
  match TokenClassParser.parseArray #[.DecInt 3, .Plus, .HexInt 4] with
  | .ok 7 => pure ()
  | other => throw (IO.userError s!"TokenClassParser.parseArray failed: {repr other}")

  let mut tp := TokenClassParser.Parser.init
  let initExp := tp.expectedTokens
  if !initExp.contains "DecInt" || !initExp.contains "HexInt" then
    throw (IO.userError s!"TokenClassParser.expectedTokens mismatch: {initExp}")
  match tp.parseArray #[.DecInt 10, .Minus] with
  | .ok tp' => tp := tp'
  | .error e => throw (IO.userError s!"TokenClassParser chunk 1 failed: {repr e}")
  match tp.parseArray #[.HexInt 3] with
  | .ok tp' => tp := tp'
  | .error e => throw (IO.userError s!"TokenClassParser chunk 2 failed: {repr e}")
  match tp.endOfInput with
  | .ok 7 => pure ()
  | other => throw (IO.userError s!"TokenClassParser chunked endOfInput failed: {repr other}")

  let pureStreamToks : Array TokenClassParser.Token := #[.DecInt 8, .Plus, .HexInt 12]
  match TokenClassParser.parseStream (fun i =>
      if h : i < pureStreamToks.size then some (pureStreamToks[i], i + 1) else none) 0 with
  | .ok 20 => pure ()
  | other => throw (IO.userError s!"TokenClassParser.parseStream failed: {repr other}")

  match TokenClassParser.parseStreamWith (LexErr := String) (fun i =>
      if h : i < pureStreamToks.size then .token pureStreamToks[i] (i + 1) else .eof) 0 with
  | .ok 20 => pure ()
  | other => throw (IO.userError s!"TokenClassParser.parseStreamWith failed: {repr other}")

  -- Exercise `Parser.extra`, `Parser.parseArray`, `parseArray`, `parseStream`, `parseStreamWith`
  -- on the `%extra_argument` codegen branch (`hasExtraArg = true`)
  let callToks : Array CallParser.Token := #[.Ident sp0 "f", .LParen sp1, .IntLit sp1 5, .RParen sp2]
  match CallParser.parseArray 10 callToks with
  | .ok (_, 12) => pure ()
  | other => throw (IO.userError s!"CallParser.parseArray failed: {repr other}")

  let mut callP := CallParser.Parser.init 10
  if callP.extra != 10 then
    throw (IO.userError s!"CallParser.extra mismatch: {callP.extra}")
  match callP.parseArray #[.Ident sp0 "f", .LParen sp1] with
  | .ok p' => callP := p'
  | .error e => throw (IO.userError s!"CallParser chunk 1 failed: {repr e}")
  match callP.parseArray #[.IntLit sp1 5, .RParen sp2] with
  | .ok p' => callP := p'
  | .error e => throw (IO.userError s!"CallParser chunk 2 failed: {repr e}")
  match callP.endOfInput with
  | .ok (ast, 12) =>
    if ast.args != [5] then
      throw (IO.userError s!"CallParser chunked args mismatch: {repr ast}")
  | other => throw (IO.userError s!"CallParser chunked endOfInput failed: {repr other}")

  match CallParser.parseStream 0 (fun i =>
      if h : i < callToks.size then some (callToks[i], i + 1) else none) 0 with
  | .ok (ast, 2) =>
    if ast.args != [5] then
      throw (IO.userError s!"CallParser.parseStream mismatch: {repr ast}")
  | other => throw (IO.userError s!"CallParser.parseStream failed: {repr other}")

  match CallParser.parseStreamWith (LexErr := String) 0 (fun i =>
      if h : i < callToks.size then .token callToks[i] (i + 1) else .eof) 0 with
  | .ok (ast, 2) =>
    if ast.args != [5] then
      throw (IO.userError s!"CallParser.parseStreamWith mismatch: {repr ast}")
  | other => throw (IO.userError s!"CallParser.parseStreamWith failed: {repr other}")

  -- Verify `start`, `token`, `rule` remain usable as ordinary identifiers
  let start := 1
  let token := 2
  let rule := 3
  if start + token + rule != 6 then
    throw (IO.userError "keyword hygiene check failed")

  IO.println "runElabTests: PASS"

end Tests.ElabTests
