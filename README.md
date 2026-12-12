# yuzu

[![CI](https://github.com/ma2bd/yuzu/actions/workflows/ci.yml/badge.svg)](https://github.com/ma2bd/yuzu/actions/workflows/ci.yml)
[![Docs](https://github.com/ma2bd/yuzu/actions/workflows/docs.yml/badge.svg)](https://ma2bd.github.io/yuzu/docs/)

An inline **Pager LR(1) / LALR(1) push-parser generator** for **Lean 4**, inspired by SQLite's [Lemon](https://sqlite.org/lemon.html) and Rust's [Pomelo](https://github.com/rodrigorc/pomelo), with a machine-checked LR(1) soundness validator.

📖 **Full API & DSL Reference:** [ma2bd.github.io/yuzu/docs](https://ma2bd.github.io/yuzu/docs/Yuzu.html) (generated with [`doc-gen4`](https://github.com/leanprover/doc-gen4) from [Yuzu.lean](Yuzu.lean)).

## Features

- **Inline Lean 4 DSL (`yuzu Name where ...`)** — No external build tools or separate `.y` files; semantic actions are ordinary typechecked Lean expressions with full IDE diagnostics.
- **Pager LR(1) by default** (also supports `%algorithm lalr` and `%algorithm canonical`) — Produces LALR-sized tables while avoiding spurious LALR reduce/reduce conflicts.
- **Pure push & streaming API** — `Parser.init`, `Parser.parse` (single token), `Parser.parseArray` (chunked/batched push), `Parser.endOfInput`, `parseStream` / `parseStreamWith` (zero-buffer pull streaming), `parseList` / `parseArray` helpers, and exact `expectedTokens` error reporting.
- **Pomelo-style ergonomics:**
  - Generated `inductive Token` with per-terminal payload types, **or** bring-your-own external token inductive via `%token MyLexer.Token`
  - Optional RHS symbols (`args?(xs)` → `Option α`)
  - Operator precedence & associativity (`%left`, `%right`, `%nonassoc`, rule `[Prec]` overrides)
  - Token fallbacks (`%fallback`), wildcards (`%wildcard`), and token classes (`%token_class`)
  - Generic parser parameters (`yuzu Name (V : Type) [Visitor V] where ...`)
  - `%error E` custom error types (no `Inhabited` required)
  - `%extra_token Span` for attaching source spans/metadata to every token, with `Sym(sp, val)` pair bindings
  - `%extra_argument env : Env` threaded through actions
  - Pure (`=>`), fallible (`=>?` returning `Except E α`), and stateful (`=>!` returning `StateT Env (Except E) α`) actions
  - Conflict diagnostics underlined directly on offending rules
- **Fast, precompiled runtime** — `precompileModules := true`, O(1) flat `Int32`/`UInt32` tables, borrowed slice reductions, zero-alloc unit tokens, and tail-recursive `@[specialize]` loops (~68 MB/s parse-only on SMT-LIB 2).
- **Translation validation (`Yuzu.Verify`)** — A `sorry`-free Jourdan–Pottier–Leroy soundness validator (`validateSoundness` + `verifiedParse_sound`) proving that every input accepted by a validated `ParseTable` has a valid CFG derivation (`Derives`).

## Quickstart

Add `yuzu` to your `lakefile.toml`:

```toml
[[require]]
name = "yuzu"
git = "https://github.com/ma2bd/yuzu"
rev = "main"
```

Then declare a parser inline:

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
        if b == 0 then throw "division by zero"
        else pure (a / b)
    | Minus expr(e) [UMinus]   => -e
    | LParen expr(e) RParen    => e

-- Batch convenience helper:
#eval CalcParser.parseList [.Num 2, .Plus, .Num 3, .Star, .Num 4]
-- Except.ok 14

-- Or push tokens incrementally:
def stepExample : Except CalcParser.ParseError Int := do
  let mut p := CalcParser.Parser.init
  p ← p.parse (.Num 6)
  p ← p.parse .Star
  p ← p.parse (.Num 7)
  p.endOfInput
```

## Directives & Action Arrows

| Construct | Meaning |
| :--- | :--- |
| `%error Ty` | Custom error type `ErrTy` for `=>?`/`=>!` actions (default: `Unit`). |
| `%token IndTy` | Bring your own external `inductive` token type (e.g. `MyLexer.Token` or `(MyGenToken α)`). |
| `%extra_token Ty` | Extra payload (e.g. `Span`) prepended to every generated `Token` constructor; destructure with `Sym(sp, val)`. |
| `%extra_argument name : Ty` | Threaded context passed to `Parser.init` and returned from `Parser.endOfInput`. |
| `%algorithm pager \| lalr \| canonical` | Select LR(1) construction algorithm (default: `pager`). |
| `%allow_conflicts` | Suppress warnings for unresolved shift/reduce or reduce/reduce conflicts. |
| `%left` / `%right` / `%nonassoc` | Precedence & associativity levels (lowest to highest); override per rule with `[Prec]`. |
| `%fallback Target Src+` | Statically fall back from `Src` to `Target` when `Src` has no action in the current state (zero runtime overhead). |
| `%wildcard Tok` | Unit catch-all terminal matching any otherwise-unhandled non-EOF token. |
| `%token_class cls Tok+` | Group terminals under `cls` (shared payload type, or `Token` for unit tokens). |
| `yuzu Name (T : Type) [C T] where` | Generic parser parameterized over Lean type/typeclass binders. |
| `token Name [: Ty]` | Declare a terminal symbol (with optional payload type). |
| `start name : Ty` / `rule name : Ty` | Declare non-terminals and grouped `\| ... => ...` alternatives (`sym?` expands to `Option`). |
| `=>` / `=>?` / `=>!` | Pure (`α`), fallible (`Except Err α`), or stateful+fallible (`StateT Extra (Except Err) α`) action. |

See the full reference manual in [Yuzu.lean](Yuzu.lean) or the [hosted API docs](https://ma2bd.github.io/yuzu/docs/Yuzu.html).

## Architecture

- [`Yuzu.lean`](Yuzu.lean) — Umbrella import and complete DSL & API reference manual.
- [`Yuzu/Grammar.lean`](Yuzu/Grammar.lean) — Pure normalized CFG representation (`Grammar`, `GrammarBuilder`, optional `?` expansion).
- [`Yuzu/LR.lean`](Yuzu/LR.lean) — Compact `TermSet` bitsets, `NULLABLE`/`FIRST` sets, Pager LR(1) / LALR(1) / canonical LR(1) automaton construction, conflict resolution, and `.out`-style dumps.
- [`Yuzu/Table.lean`](Yuzu/Table.lean) — Compressed-Sparse-Row (`ParseTable`) representation, binary-search lookup, and compact serialization.
- [`Yuzu/Runtime.lean`](Yuzu/Runtime.lean) — Pure, total fuel-bounded push-parser engine (`ParserState`, `step`, `finish`).
- [`Yuzu/Elab.lean`](Yuzu/Elab.lean) — Lean 4 command elaborator for `yuzu ... where`.
- [`Yuzu/Verify.lean`](Yuzu/Verify.lean) — Machine-checked translation validation for LR(1) soundness (`Derives`, `computePastSyms`, `validateSoundness`, `verifiedParse_sound`).
- [`Tests/Smt2Test.lean`](Tests/Smt2Test.lean) — Full SMT-LIB 2.6 command parser (108 rules, 274 Pager LR(1) states, 0 conflicts).

## Building, Testing, and Docs

```sh
lake build
lake test
```

To build HTML API documentation locally with `doc-gen4`:

```sh
cd docbuild
lake update doc-gen4
lake build Yuzu:docs
```

## License

Licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option.
