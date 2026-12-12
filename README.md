# yuzu

An inline **Pager LR(1) / LALR(1) push-parser generator** for **Lean 4**, inspired by SQLite's [Lemon](https://sqlite.org/lemon.html) and Rust's [Pomelo](https://github.com/rodrigorc/pomelo), with a machine-checked LR(1) soundness validator.

## Features

- **Inline Lean 4 DSL (`yuzu Name where ...`)** — No external build tools or separate `.y` files; semantic actions are ordinary typechecked Lean expressions with full IDE diagnostics.
- **Pager LR(1) by default** (also supports `%algorithm lalr` and `%algorithm canonical`) — Produces LALR-sized tables while avoiding spurious LALR reduce/reduce conflicts.
- **Pure push-parser API** — `Parser.init`, `Parser.parse : Parser → Token → Except ParseError Parser`, and `Parser.endOfInput` (reentrant, streaming-friendly, decoupled from lexing), plus `parseList` / `parseArray` helpers and exact `expectedTokens` error reporting.
- **Pomelo-style ergonomics:**
  - Typed `inductive Token` with per-terminal payload types
  - Optional RHS symbols (`args?(xs)` → `Option α`)
  - Operator precedence & associativity (`%left`, `%right`, `%nonassoc`, rule `[Prec]` overrides)
  - `%error E` custom error types (no `Inhabited` required)
  - `%extra_token Span` for attaching source spans/metadata to every token, with `Sym(sp, val)` pair bindings
  - `%extra_argument env : Env` threaded through actions
  - Pure (`=>`), fallible (`=>?` returning `Except E α`), and stateful (`=>!` returning `StateT Env (Except E) α`) actions
  - Conflict diagnostics underlined directly on offending rules
- **Precompiled generator** (`precompileModules := true`) + compact CSR table encoding so large grammars (such as the full 274-state SMT-LIB 2.6 grammar in `Tests/Smt2Test.lean`) elaborate quickly.
- **Translation validation (`Yuzu.Verify`)** — A `sorry`-free Jourdan–Pottier–Leroy soundness validator (`validateSoundness` + `verifiedParse_sound`) proving that every input accepted by a validated `ParseTable` has a valid CFG derivation (`Derives`).

## Quickstart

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

## Architecture

- [`Yuzu/Grammar.lean`](Yuzu/Grammar.lean) — Pure normalized CFG representation (`Grammar`, `GrammarBuilder`, optional `?` expansion).
- [`Yuzu/LR.lean`](Yuzu/LR.lean) — Compact `TermSet` bitsets, `NULLABLE`/`FIRST` sets, Pager LR(1) / LALR(1) / canonical LR(1) automaton construction, conflict resolution, and `.out`-style dumps.
- [`Yuzu/Table.lean`](Yuzu/Table.lean) — Compressed-Sparse-Row (`ParseTable`) representation, binary-search lookup, and compact serialization.
- [`Yuzu/Runtime.lean`](Yuzu/Runtime.lean) — Pure, total fuel-bounded push-parser engine (`ParserState`, `step`, `finish`).
- [`Yuzu/Elab.lean`](Yuzu/Elab.lean) — Lean 4 command elaborator for `yuzu ... where`.
- [`Yuzu/Verify.lean`](Yuzu/Verify.lean) — Machine-checked translation validation for LR(1) soundness (`Derives`, `computePastSyms`, `validateSoundness`, `verifiedParse_sound`).
- [`Tests/Smt2Test.lean`](Tests/Smt2Test.lean) — Full SMT-LIB 2.6 command parser (108 rules, 274 Pager LR(1) states, 0 conflicts).

## Building & Testing

```sh
lake build
lake exe yuzu_tests
```

## License

Licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option.
