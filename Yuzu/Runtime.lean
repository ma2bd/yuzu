import Yuzu.Table

/-!
# Pure Push-Parser Runtime

Provides the immutable, reentrant push-parser state (`ParserState`), total fuel-bounded
`step` / `finish` transitions, `ParseError`, and convenience drivers (`parseList`).
-/

namespace Yuzu

/-- Parse error returned by the push parser. -/
inductive ParseError (Tok Err : Type) where
  | syntaxError (unexpected : Option Tok) (expected : Array String)
  | custom (err : Err)
  | internalError (msg : String)
  deriving Repr, BEq, Inhabited

/-- Pure, immutable push-parser state.
- `states` is always non-empty; `states.back!` is the current LR state.
- `values` holds the semantic values corresponding to shifted/reduced symbols (`values.size + 1 = states.size`).
- `extra` threads user-defined `%extra_argument` state through reductions.
-/
structure ParserState (Val Extra : Type) where
  states : Array Nat := #[0]
  values : Array Val := #[]
  extra : Extra
  deriving Repr, Inhabited

namespace ParserState

/-- Create a fresh parser state at LR state `0`. -/
def init (extra : Extra) : ParserState Val Extra :=
  { states := #[0], values := #[], extra := extra }

/-- Current LR state ID at the top of the parser stack. -/
def currentState (p : ParserState Val Extra) : Nat :=
  p.states.back?.getD 0

/-- Human-readable names of terminals valid in the current state. -/
def expectedTokens (table : ParseTable) (p : ParserState Val Extra) : Array String :=
  table.expectedTermNames p.currentState

/-- Perform one reduction of `ruleId` on `p`. -/
private def applyReduce
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra)
    (ruleId : Nat) : Except (ParseError Tok Err) (ParserState Val Extra) := do
  let len := table.ruleLen.getD ruleId 0
  let lhs := table.ruleLhs.getD ruleId 0
  if len > p.values.size || len + 1 > p.states.size then
    throw (.internalError s!"stack underflow reducing rule {ruleId} (len={len}, stack={p.values.size})")
  let splitIdx := p.values.size - len
  let args := p.values.extract splitIdx p.values.size
  let values' := p.values.shrink splitIdx
  let states' := p.states.shrink (p.states.size - len)
  let (val, extra') ←
    match reduceFn ruleId args p.extra with
    | .ok res => pure res
    | .error e => throw (.custom e)
  let topState := states'.back?.getD 0
  match table.lookupGoto topState lhs with
  | none =>
    throw (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
  | some nextState =>
    return {
      states := states'.push nextState
      values := values'.push val
      extra := extra'
    }

/-- Total fuel-bounded step loop for pushing one token into the parser. -/
def stepWithFuel
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra)
    (tok : Tok)
    (termId : Nat)
    (tokVal : Val)
    (fuel : Nat) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  match fuel with
  | 0 => .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
  | fuel + 1 =>
    let cur := p.currentState
    match table.lookupAction cur termId with
    | none | some .nonassocError | some .accept =>
      .error (.syntaxError (some tok) (table.expectedTermNames cur))
    | some (.shift nextState) =>
      .ok {
        states := p.states.push nextState
        values := p.values.push tokVal
        extra := p.extra
      }
    | some (.reduce ruleId) =>
      match applyReduce table reduceFn p ruleId with
      | .error e => .error e
      | .ok p' => stepWithFuel table reduceFn p' tok termId tokVal fuel

/-- Push a single token into the parser. -/
def step
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra)
    (tok : Tok)
    (termId : Nat)
    (tokVal : Val) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  let fuel := max 65536 (p.values.size * 16 + 4096)
  stepWithFuel table reduceFn p tok termId tokVal fuel

/-- Total fuel-bounded end-of-input loop. -/
def finishWithFuel
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra)
    (fuel : Nat) : Except (ParseError Tok Err) (Val × Extra) :=
  match fuel with
  | 0 => .error (.internalError "reduction limit exceeded at end of input")
  | fuel + 1 =>
    let cur := p.currentState
    match table.lookupAction cur Grammar.eofId with
    | none | some .nonassocError | some (.shift _) =>
      .error (.syntaxError none (table.expectedTermNames cur))
    | some .accept =>
      match p.values.back? with
      | some v => .ok (v, p.extra)
      | none => .error (.internalError "empty value stack on accept")
    | some (.reduce ruleId) =>
      match applyReduce table reduceFn p ruleId with
      | .error e => .error e
      | .ok p' => finishWithFuel table reduceFn p' fuel

/-- Signal end-of-input and return the start symbol's semantic value plus final `extra`. -/
def finish
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra) : Except (ParseError Tok Err) (Val × Extra) :=
  let fuel := max 65536 (p.values.size * 16 + 4096)
  finishWithFuel table reduceFn p fuel

/-- Convenience driver: push all tokens from a `List` and call `finish`. -/
def parseList
    (table : ParseTable)
    (classify : Tok → Nat × Val)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (extra : Extra)
    (tokens : List Tok) : Except (ParseError Tok Err) (Val × Extra) := do
  let mut p := ParserState.init extra
  for tok in tokens do
    let (tid, v) := classify tok
    p ← step table reduceFn p tok tid v
  finish table reduceFn p

end ParserState

end Yuzu
