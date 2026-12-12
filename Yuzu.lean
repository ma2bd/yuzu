import Yuzu.Grammar
import Yuzu.LR
import Yuzu.Table
import Yuzu.Runtime
import Yuzu.Elab
import Yuzu.Verify

/-!
# Yuzu — Inline Pager LR(1) / LALR(1) Push-Parser Generator for Lean 4

`yuzu` is a Lean 4 implementation of the **Lemon / Pomelo** parser-generator design,
implemented as a precompiled Lean 4 command elaborator (`yuzu Name where ...`) together
with a pure push-parser runtime and a machine-checked LR(1) soundness validator.

Just as Rust's [`pomelo`](https://docs.rs/pomelo) adapts SQLite's
[Lemon](https://sqlite.org/lemon.html) to algebraic data types and inline macros,
`yuzu` adapts the same bottom-up push-parser philosophy to Lean 4's type system,
monadic `Except`/`StateT` actions, and formal verification kernel.

## Table of Contents

1. [Quick Example](#Quick-Example)
2. [Theory of Operation](#Theory-of-Operation)
3. [The Generated Parser Interface](#The-Generated-Parser-Interface)
4. [Differences from Yacc, Bison, Lemon, and Pomelo](#Differences-from-Yacc-Bison-Lemon-and-Pomelo)
5. [DSL Input Reference](#DSL-Input-Reference)
   - [Terminals (`token`)](#Terminals-token-and-token)
   - [Non-Terminals (`start` and `rule`)](#Non-Terminals-start-and-rule)
   - [Grammar Rules, Bindings, and Optional Symbols (`?`)](#Grammar-Rules-Bindings-and-Optional-Symbols)
   - [Semantic Action Arrows (`=>`, `=>?`, `=>!`)](#Semantic-Action-Arrows)
   - [Precedence and Associativity Rules](#Precedence-and-Associativity-Rules)
   - [Special Directives](#Special-Directives)
6. [Generic Parsers](#Generic-Parsers)
7. [Streaming and Zero-Copy Byte Slices](#Streaming-and-Zero-Copy-Byte-Slices)
8. [Error Handling and Diagnostics](#Error-Handling-and-Diagnostics)
9. [Algorithms: Pager LR(1), LALR(1), and Canonical LR(1)](#Algorithms-Pager-LR-1-LALR-1-and-Canonical-LR-1)
10. [Formal Verification (`Yuzu.Verify`)](#Formal-Verification-Yuzu-Verify)
11. [Programmatic API (Without Macros)](#Programmatic-API-Without-Macros)

---

## Quick Example

```lean
import Yuzu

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

-- Batch parsing:
#eval CalcParser.parseList [.Num 2, .Plus, .Num 3, .Star, .Num 4]
-- Except.ok 14

-- Incremental push parsing:
def runPush : Except CalcParser.ParseError Int := do
  let mut p := CalcParser.Parser.init
  p ← p.parse (.Num 6)
  p ← p.parse .Star
  p ← p.parse (.Num 7)
  p.endOfInput
```

---

## Theory of Operation

When Lean elaborates a `yuzu Name where ...` command, the precompiled elaborator
(`Yuzu.Elab`) executes the following pipeline at compile time:

1. **Grammar normalization (`Yuzu.Grammar`):** Collects all declared terminals,
   non-terminals, precedence levels, and productions. Expands any optional symbols
   `sym?` into nullable helper productions `sym? ::= ε | sym` and augments the grammar
   with `$START ::= <start_symbol>`.
2. **LR(1) automaton construction (`Yuzu.LR`):** Computes `NULLABLE` and `FIRST`
   terminal bitsets, constructs LR(1) item closures, and builds the state machine using
   **Pager's weak-compatibility LR(1)** algorithm by default (or LALR(1) / canonical LR(1)
   if selected via `%algorithm`). Shift/reduce conflicts are resolved via declared
   precedence and associativity; any remaining unresolved shift/reduce or reduce/reduce
   conflicts are reported as Lean warnings underlined directly on the offending rule.
3. **Compressed Sparse Row table generation (`Yuzu.Table`):** Packs the action and goto
   tables into sorted sparse rows with `Int32` action codes and serializes them into a
   compact literal decoded once at module initialization.
4. **Namespace emission (`Yuzu.Elab`):** Emits a self-contained namespace `Name`
   containing a typed `inductive Token`, a private kernel-safe `SymVal` sum type
   (requiring zero `unsafeCast`), the `Parser` struct, and the push-parser functions.

At runtime (`Yuzu.Runtime`), the caller drives parsing by **pushing** one `Token` at a
time into `Parser.parse` and finally calling `Parser.endOfInput`.

---

## The Generated Parser Interface

For `yuzu MyParser where ...`, `yuzu` creates a namespace `MyParser` with the following
public definitions:

### `MyParser.Token`
Either:
- **Generated (default):** An `inductive` type deriving `Repr` and `BEq`, with one
  constructor per `token` declaration:
  - Without `%extra_token`:
    - `token Plus` generates `| Plus`
    - `token Num : Int` generates `| Num (val : Int)`
  - With `%extra_token Span`:
    - `token Plus` generates `| Plus (extra : Span)`
    - `token Num : Int` generates `| Num (extra : Span) (val : Int)`
- **External (`%token MyLexer.Token`):** An `abbrev Token := MyLexer.Token` alias to an
  existing `inductive` type whose constructors and field types are inspected directly from
  Lean's environment (supporting 0-field unit constructors, 1-field payloads, 2-field
  `Sym(a, b)` pair constructors, and generic inductives like `%token (MyGenToken α)`).

### `MyParser.ParseError`
An abbreviation for `Yuzu.ParseError MyParser.Token ErrTy` (where `ErrTy` defaults to
`Unit` unless `%error ErrTy` is specified):
- `ParseError.syntaxError (unexpected : Option Token) (expected : Array String)`
  — `unexpected = some tok` on an unexpected token, or `none` on unexpected end-of-input;
  `expected` lists all terminal names valid in the current LR state.
- `ParseError.custom (err : ErrTy)` — an error thrown by a fallible (`=>?`) or stateful
  (`=>!`) semantic action.
- `ParseError.internalError (msg : String)` — unreachable for valid non-cyclic grammars
  (e.g., reduction fuel exceeded on an infinite ε-cycle).

### `MyParser.Parser`
An opaque, pure, immutable push-parser state (`ParserState`):
- `Parser.init : Parser` *(or `Parser.init (extra : ExtraTy) : Parser` when
  `%extra_argument` is declared)* — creates a fresh parser at LR state `0`.
- `Parser.parse (p : Parser) (tok : Token) : Except ParseError Parser` — feeds one token
  into the parser, executing zero or more reductions followed by a shift.
- `Parser.parseArray (p : Parser) (tokens : @& Array Token) : Except ParseError Parser` —
  feeds a **chunk/batch** of tokens into an existing `Parser` using a single tight
  tail-recursive loop (ideal for $O(1)$-memory token batching in streaming lexers).
- `Parser.endOfInput (p : Parser) : Except ParseError StartTy` *(or
  `Except ParseError (StartTy × ExtraTy)` when `%extra_argument` is declared)* — signals
  end-of-input, runs final reductions, and returns the start symbol's value.
- `Parser.expectedTokens (p : Parser) : Array String` — returns the terminal names valid
  in the parser's current state (useful for diagnostics and IDE/REPL completion).
- `Parser.extra (p : Parser) : ExtraTy` *(generated when `%extra_argument` is declared)*
  — inspects the current threaded extra argument.

### Convenience Drivers, Streaming, & Metadata
- `MyParser.parseList` — feeds all tokens from a `List Token` and calls `endOfInput`.
- `MyParser.parseArray` — feeds all tokens from an `Array Token` and calls `endOfInput`.
- `MyParser.parseStream (nextToken : σ → Option (Token × σ)) (init : σ)` — zero-buffer
  pull streaming driver for infallible step lexers.
- `MyParser.parseStreamWith (nextToken : σ → Yuzu.StreamStep Token σ LexErr) (init : σ)`
  — zero-buffer pull streaming driver with custom lexer errors (`Yuzu.StreamStep`).
- `MyParser.table : Yuzu.ParseTable` — the generated CSR + O(1) flat parse table (can be
  inspected for state counts or passed to `Yuzu.Verify`).

---

## Differences from Yacc, Bison, Lemon, and Pomelo

### Compared to Yacc / Bison
- **Push parser instead of pull parser:** You call `p.parse tok` in a loop rather than
  having the parser call a global `yylex()` function. This makes streaming, async I/O,
  nested parsers, and unit testing trivial.
- **Pure and reentrant:** `Parser` is an immutable Lean value with zero global state.
  You can even snapshot and fork parser states by simply reusing an earlier `Parser`
  value!
- **Named symbol bindings:** Instead of error-prone positional `$1`, `$2`, `$$`
  references, RHS symbols bind explicit Lean variables (`expr(a) Plus expr(b) => a + b`).
- **Inline in Lean source:** No separate `.y` codegen step; semantic actions are
  typechecked directly by Lean with hover types and IDE diagnostics.

### Compared to Lemon (C)
- **Per-terminal payload types:** Every terminal has its own constructor and payload type
  in `inductive Token` rather than sharing a single C `%token_type`.
- **No manual destructors:** C's `%destructor`, `%token_destructor`, and
  `%default_destructor` are unnecessary in Lean.
- **Expression-oriented actions:** Semantic actions evaluate to the LHS value rather than
  mutating an LHS variable (`A = B + C;`).
- **Pager LR(1) by default:** Eliminates spurious LALR(1) reduce/reduce conflicts while
  keeping tables essentially LALR-sized.

### Compared to Pomelo (Rust)
- **Lean-native grouped rule syntax:** Productions are grouped under `start` and `rule`
  headers with `| ... => ...` alternatives (like Lean's `match` / `inductive`) instead of
  repeating `lhs ::= ...;` on every line.
- **Explicit `token` declarations:** Terminals are declared explicitly via `token` rather
  than inferred from uppercase naming, catching misspelled terminals immediately.
- **Three action arrows (`=>`, `=>?`, `=>!`):** Pure expressions don't need `Ok(...)`
  wrappers, fallible actions use `Except`, and stateful actions use `StateT Extra (Except Err)`.
- **Built-in translation validation (`Yuzu.Verify`):** Generated tables can be checked by
  a machine-checked soundness validator directly inside Lean.
- **Intentionally omitted from Lemon/Pomelo:** The `error` error-recovery pseudo-terminal
  (stack-unwinding recovery complicates verification and is rarely needed outside IDE
  error-tolerant parsers; `yuzu` instead reports immediate `ParseError.syntaxError` with
  exact `expected` terminals).

---

## DSL Input Reference

A `yuzu` block has the form:

```lean
yuzu MyParser (α : Type) [MyClass α] where
  <declarations...>
```

Type and typeclass binders after the parser name are optional (see
[Generic Parsers](#Generic-Parsers)). Declarations inside `where` must share the same
indentation level (`many1Indent`). Directives, `token`, `start`, and `rule` blocks may
appear in any order, except that the relative order of `%left`, `%right`, and `%nonassoc`
determines precedence levels (lowest first, highest last). Note that `token`, `start`,
and `rule` are contextual inside `yuzu` blocks and are **not** reserved as global Lean
keywords.

### Terminals (`token` and `%token`)

Declare unit (payload-less) terminals—one or several per line—or a terminal carrying a
Lean payload type:

```lean
token Plus Minus Star Slash LParen RParen
token Num : Int
token Ident : String
```

Duplicate token names are rejected at elaboration time.

Alternatively, bring an existing `inductive` token type from another module via `%token`:

```lean
inductive MyLexToken where
  | Ident (span : Span) (name : String)
  | Num (val : Int)
  | Plus | Minus
  | Comment (text : String) -- unused constructors cleanly trigger syntaxError if passed

yuzu MyParser where
  %token MyLexToken
  start item : String × Int
    | Ident(sp, name) Plus Num(n) => (s!"{name}@{sp.startPos}", n)
```

`%token` automatically registers every constructor of the inductive as a terminal, maps
0-field constructors to unboxed unit scalars, 1-field constructors to `Sym(v)`, and
2-field constructors to `Sym(a, b)` (or `Sym(pair)`). `%token` cannot be combined with
inline `token` or `%extra_token` declarations.

### Non-Terminals (`start` and `rule`)

Exactly one non-terminal should be marked with `start` (if omitted, the first `rule`
becomes the start symbol). Every non-terminal declares its Lean return type, followed by
zero or more indented `|` alternatives:

```lean
start program : List Stmt
  | => []
  | program(ps) stmt(s) => ps ++ [s]

rule stmt : Stmt
  | Ident(name) Eq expr(e) Semi => .assign name e
```

Multiple `rule` blocks for the same non-terminal are permitted; their alternatives are
appended in order.

### Grammar Rules, Bindings, and Optional Symbols (`?`)

Each alternative has the syntax:

```text
| <rhs_item>* [<prec_ident>]? <arrow> <term>
```

#### Empty (ε) Productions
Omit all RHS items before the arrow:
```lean
rule opt_semi : Bool
  |      => false
  | Semi => true
```

#### Symbol Bindings
Each RHS item can be:
- `Sym` — match `Sym` and discard its value.
- `Sym(x)` — match `Sym` and bind its value to `x` (or `Sym(_)` to discard explicitly).
  When `%extra_token Span` is active and `Sym` has payload `T`, `x` has type `Span × T`;
  for a payload-less token, `x` has type `Span`.
- `Sym(sp, v)` — valid when `%extra_token` is active and `Sym` has a payload type;
  destructures `(sp, v)` directly (wildcards like `Sym(_, v)` or `Sym(sp, _)` are also
  supported).

#### Optional Symbols (`?`)
Appending `?` to any declared terminal or non-terminal name on a rule's RHS
automatically generates a nullable helper non-terminal `sym? ::= ε | sym` whose semantic
value has type `Option BaseType`:

```lean
start call : CallAst
  | Ident(name) LParen args?(xs) RParen =>
      { name := name, args := xs.getD [] }
```

### Semantic Action Arrows

| Arrow | Expected body type | Access to `%extra_argument` | Can throw `%error`? |
| :--- | :--- | :--- | :--- |
| `=>` | `LhsTy` | Read-only via binder name | No |
| `=>?` | `Except ErrTy LhsTy` | Read-only via binder name | Yes (`throw e` / `.error e`) |
| `=>!` | `StateT ExtraTy (Except ErrTy) LhsTy` | Read & write (`get`, `set`, `modify`) | Yes (`throw e`) |

All action bodies are regular Lean `term`s and may be multi-line expressions or `do`
blocks (indent continuation lines further than the `|` bar).

### Precedence and Associativity Rules

```lean
%left Plus Minus        -- level 1 (lowest precedence)
%left Star Slash        -- level 2
%nonassoc Eq Lt         -- level 3 (non-associative: `a < b < c` is a syntax error)
%right UMinus           -- level 4 (highest precedence; pseudo-terminal)
```

- **Rule precedence:** By default, a rule inherits the precedence of its **rightmost
  terminal** on the RHS. Adding `[PrecName]` before the arrow overrides the rule's
  precedence explicitly (commonly used for unary minus: `| Minus expr(e) [UMinus] => -e`).
- **Shift/reduce conflict resolution** between shifting terminal `t` and reducing rule `r`:
  1. If both `t` and `r` have precedence:
     - Higher precedence wins (`level(t) > level(r)` shifts; `level(t) < level(r)` reduces).
     - On equal precedence: `%left` reduces, `%right` shifts, and `%nonassoc` installs an
       explicit syntax error rejecting chained operators.
  2. If either lacks precedence: defaults to **shift** and emits a compile-time warning
     (unless `%allow_conflicts` is set).
- **Reduce/reduce conflicts:** Always default to the earlier rule and emit a compile-time
  warning (unless `%allow_conflicts` is set).

### Special Directives

| Directive | Description |
| :--- | :--- |
| `%error Ty` | Sets the custom error type `ErrTy` returned by `=>?` / `=>!` actions and wrapped in `ParseError.custom`. Does **not** require `Inhabited`. Defaults to `Unit`. |
| `%token IndTy` | Uses an existing external `inductive` type (e.g. `MyLexer.Token` or `(MyGenToken α)`) as `Token` instead of generating a new `inductive Token`. |
| `%extra_token Ty` | Prepends an `extra : Ty` field (e.g. `Span`) to every constructor of a generated `Token`. |
| `%extra_argument name : Ty` | Threads an extra argument of type `Ty` through `Parser.init`, `Parser.endOfInput`, `parseList`, `parseArray`, and exposes it as `name` inside actions (and as state in `=>!`). |
| `%extra_argument Ty` | Shorthand for `%extra_argument extra : Ty`. |
| `%algorithm pager \| lalr \| canonical` | Selects the LR(1) state-machine construction algorithm. Defaults to `pager`. |
| `%allow_conflicts` | Suppresses compile-time warnings for unresolved shift/reduce or reduce/reduce conflicts (e.g., intentional dangling-else shift resolution). |
| `%left id+` | Declares left-associative precedence for one or more terminals / pseudo-terminals. |
| `%right id+` | Declares right-associative precedence. |
| `%nonassoc id+` | Declares non-associative precedence (conflicts resolve to syntax errors). |
| `%fallback Target Src+` | Declares `Target` as a fallback terminal for each `Src` whenever `Src` has no direct action in the current LR state. Statically compiled into the LR table with zero runtime overhead. Either `Target` has no payload type, or every `Src` shares `Target`'s payload type. |
| `%wildcard Tok` | Declares unit terminal `Tok` (must have no payload type) as a catch-all matching any terminal (except EOF) that has no direct or `%fallback` action in a state where `Tok` has a valid action. |
| `%token_class cls Tok+` | Groups multiple terminals under a compound symbol `cls`. If the grouped tokens carry a shared payload type `T`, `cls` has type `T`; if all are unit tokens (and no `%extra_token`), `cls` has type `Token`, allowing actions to inspect which token matched. |

#### Example: `%fallback`, `%wildcard`, and `%token_class`

```lean
yuzu SqlLikeParser where
  token Ident : String
  token Select : String
  token From : String
  token DecInt : Int
  token HexInt : Int
  token Plus Minus Semi Any

  -- Soft keywords fall back to `Ident` when not in keyword position:
  %fallback Ident Select From
  -- Catch-all wildcard token:
  %wildcard Any
  -- Token classes (payload-bearing and unit):
  %token_class number DecInt HexInt
  %token_class add_op Plus Minus

  start stmt : String × Int
    | Select Ident(col) From Ident(_) number(a) add_op(op) number(b) Semi =>
        let res := match op with | .Plus => a + b | _ => a - b
        (col, res)
```

---

## Generic Parsers

A `yuzu` parser may declare arbitrary Lean type, implicit, and typeclass binders right
after the parser name:

```lean
class MiniVisitor (V : Type) (Out Err : outParam Type) where
  visitNum : Int → StateT V (Except Err) Out
  visitAdd : Out → Out → StateT V (Except Err) Out

yuzu VisitorParser (V : Type) {Out Err : Type} [MiniVisitor V Out Err] where
  %error Err
  %extra_argument vis : V

  token Num : Int
  token Plus
  %left Plus

  start expr : Out
    | Num(n)               =>! MiniVisitor.visitNum n
    | expr(a) Plus expr(b) =>! MiniVisitor.visitAdd a b
```

Key properties of generic `yuzu` parsers:
- **Shared parse table:** `MyParser.table` is always a single non-generic top-level CAF,
  never duplicated per instantiation.
- **Smart `Token` & `ParseError` parameterization:** `Token` and `ParseError` only take
  the generic binders if a `token` payload, `%extra_token`, or `%error` actually
  references one of the binder names. Otherwise `MyParser.Token` stays parameter-free!
- **Ergonomic dot notation:** Entry points (`Parser.init`, `parseList`, `parseArray`)
  keep your exact binders, while methods on an existing `Parser` (`p.parse`,
  `p.endOfInput`, `p.expectedTokens`, `p.extra`) turn explicit type binders into implicit
  binders so `p.parse tok` and `p.endOfInput` infer type arguments automatically.

---

## Streaming and Zero-Copy Byte Slices

For large inputs (multi-megabyte scripts, streaming sockets, or REPLs), `yuzu` supports
two $O(1)$-memory streaming patterns that pair cleanly with zero-copy byte spans:

### 1. Batched Push (`Parser.parseArray`) — Best Throughput & Push Control Flow
Fill a small reusable chunk buffer (e.g. 256–1024 tokens, fitting in L1 cache) and push
each chunk via `p ← p.parseArray chunk`, keeping full push control flow (`IO`, async,
fallible lexers) while running `yuzu`'s tight tail-recursive shift/reduce loop:

```lean
def parseInChunks (chunks : Array (Array CalcParser.Token)) :
    Except CalcParser.ParseError Int := do
  let mut p := CalcParser.Parser.init
  for chunk in chunks do
    p ← p.parseArray chunk
  p.endOfInput
```

### 2. Zero-Buffer Pull (`parseStream` / `parseStreamWith`)
When your lexer is a pure step function, `parseStream` (infallible) or `parseStreamWith`
(returning `Yuzu.StreamStep Token σ LexErr`) pulls tokens directly inside the LR loop
with no intermediate `Array Token`:

```lean
-- Pull tokens directly from a lexer step function with custom `LexErr`:
def runStream (next : Nat → Yuzu.StreamStep CalcParser.Token Nat String) :
    Except (Sum String CalcParser.ParseError) Int :=
  CalcParser.parseStreamWith next 0
```

### 3. Zero-Copy `ByteSpan` Tokens
To avoid allocating `String` or `ByteArray` slices during lexing, pack `(offset, len)`
into an unboxed `UInt64` and pass the input `ByteArray` once via `%extra_argument`:

```lean
abbrev ByteSpan := UInt64   -- (lo.toUInt64 <<< 32) ||| len.toUInt64

yuzu ZeroCopyKvParser where
  %extra_argument ByteArray   -- accessible as `extra` in actions

  token Word : ByteSpan
  token Eq

  start kv : String × String
    | Word(k) Eq Word(v) =>
        let dec (sp : ByteSpan) :=
          let lo := (sp >>> 32).toNat
          let len := (sp &&& 0xffffffff).toNat
          String.fromUTF8! (extra.extract lo (lo + len))
        (dec k, dec v)
```

---

## Error Handling and Diagnostics

- **Exact syntax errors:** Because `yuzu` stores exact lookahead rows in `ParseTable`
  (without premature default reductions masking bad tokens), syntax errors trigger on the
  exact offending token and populate `expected : Array String` with every terminal that
  has a valid action in the current state.
- **Custom semantic errors:** Any rule using `=>?` or `=>!` can fail with a domain error
  (such as division by zero or mismatched arities in SMT-LIB2 `declare-datatypes`),
  immediately returning `Except.error (.custom err)`.
- **Compile-time conflict diagnostics:** Unresolved shift/reduce and reduce/reduce
  conflicts are reported via `logWarningAt` on the exact source span of the conflicting
  rule.
- **Automaton dumps:** When building grammars programmatically with `Yuzu.LR`, call
  `Automaton.formatDump` for a Lemon/Yacc-style `.out` listing of every state, LR(1) item
  with lookaheads, actions, and gotos.

---

## Algorithms: Pager LR(1), LALR(1), and Canonical LR(1)

`Yuzu.LR.buildAutomaton` implements all three classical LR(1) constructions over the same
worklist engine, differing only in state-merging compatibility:

- **`pager` (`LRAlgorithm.pagerLR1`, default):** Uses Pager's *weak compatibility* test
  to merge states sharing the same LR(0) core only when merging cannot introduce a new
  conflict. On real grammars (such as the 108-rule SMT-LIB 2.6 grammar in
  `Tests/Smt2Test.lean`), Pager LR(1) achieves the exact same 274-state table size as
  LALR(1) (versus 511 for canonical LR(1)) while accepting strictly LR(1) grammars that
  cause reduce/reduce conflicts in LALR(1).
- **`lalr` (`LRAlgorithm.lalr1`):** Always merges states with identical LR(0) cores.
- **`canonical` (`LRAlgorithm.canonicalLR1`):** Never merges distinct LR(1) lookahead sets.

---

## Formal Verification (`Yuzu.Verify`)

`Yuzu.Verify` implements **a-posteriori translation validation** following Jourdan,
Pottier, and Leroy (*Validating LR(1) Parsers*, ESOP 2012):

- The LR(1) table generator (`Yuzu.LR`, `Yuzu.Table`) stays **completely untrusted**.
- `Yuzu.Verify.Derives g sym toks` defines the standard inductive CFG derivation relation.
- `Yuzu.Verify.computePastSyms aut` computes an untrusted per-state stack-prefix
  certificate.
- `Yuzu.Verify.validateSoundness g table pastSyms : Bool` is a **100% kernel-reducible**
  checker verifying the LR(0) stack-shape invariants on every shift, goto, reduce, and
  accept entry.
- `Yuzu.Verify.verifiedParse_sound` is a `sorry`-free Lean theorem proving that for any
  `(g, table, pastSyms)` passing `validateSoundness`, every terminal sequence accepted by
  `verifiedRun` has a valid derivation `Derives g (.nonTerm g.startNonTerm) input`.

For concrete literal `(g, table, pastSyms)`, Lean's kernel can discharge the certificate
check with a one-line `by decide` proof (see `Tests/Main.lean` for a working example).

---

## Programmatic API (Without Macros)

All layers of `yuzu` are pure Lean modules that can be used directly without the `yuzu`
command elaborator:

- `Yuzu.Grammar` — `GrammarBuilder`, `Grammar`, `Rule`, `Symbol`, `Prec`, `Assoc`
- `Yuzu.LR` — `buildAutomaton`, `Automaton`, `LRAlgorithm`, `Action`, `Conflict`, `TermSet`
- `Yuzu.Table` — `ParseTable.fromAutomaton`, `lookupAction`, `lookupGoto`, `expectedTermNames`
- `Yuzu.Runtime` — `ParserState.init`, `step`, `finish`, `parseList`, `ParseError`
- `Yuzu.Verify` — `Derives`, `computePastSyms`, `validateSoundness`, `verifiedRun`, `verifiedParse_sound`
-/
