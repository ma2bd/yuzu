import Yuzu.Table

/-!
# Pure Push-Parser Runtime

Provides the immutable, reentrant push-parser state (`ParserState`), `ParseError`, and
zero-allocation `@[specialize]` hot-loop drivers (`stepSlice`, `finishSlice`,
`parseArraySlice`, `parseListSlice`, plus zero-alloc pure-action variants `stepPure`,
`finishPure`, `parseArrayPure`, `parseListPure`).
-/

namespace Yuzu

/-- Parse error returned by the push parser. -/
inductive ParseError (Tok Err : Type) where
  | syntaxError (unexpected : Option Tok) (expected : Array String)
  | custom (err : Err)
  | internalError (msg : String)
  deriving Repr, BEq, Inhabited

/-- Flat result type for fallible/stateful reductions (avoids nested `Except` + `Prod` boxing). -/
inductive ReduceResult (Tok Err Val Extra : Type) where
  | ok (val : Val) (extra : Extra)
  | error (err : ParseError Tok Err)

/-- Flat step result for pull-based streaming lexers (`parseStreamWith`).
Avoids nested `Except` + `Option` + `Prod` allocations on every token. -/
inductive StreamStep (Tok σ LexErr : Type) where
  | token (tok : Tok) (next : σ)
  | eof
  | error (err : LexErr)
  deriving Repr, BEq

/-- Pure, immutable push-parser state.
- `states` is always non-empty; `states.back!` is the current LR state (stored as unboxed `UInt32`).
- `values` holds the semantic values corresponding to shifted/reduced symbols (`values.size + 1 = states.size`).
- `extra` threads user-defined `%extra_argument` state through reductions.
-/
structure ParserState (Val Extra : Type) where
  states : Array UInt32 := #[0]
  values : Array Val := #[]
  extra : Extra
  deriving Repr, Inhabited

namespace ParserState

/-- Create a fresh parser state at LR state `0` with pre-sized stacks. -/
@[inline]
def init (extra : Extra) : ParserState Val Extra :=
  let states := (Array.mkEmpty 32).push 0
  let values := Array.mkEmpty 32
  { states := states, values := values, extra := extra }

/-- Current LR state ID at the top of the parser stack. -/
@[inline]
def currentState (p : ParserState Val Extra) : Nat :=
  (p.states.back?.getD 0).toNat

/-- Human-readable names of terminals valid in the current state. -/
def expectedTokens (table : ParseTable) (p : ParserState Val Extra) : Array String :=
  table.expectedTermNames p.currentState

/-- Fast in-place stack update for `values` after popping `len` items and pushing `val`. -/
@[inline]
private def updateValues [Inhabited Val] (values : Array Val) (len : Nat) (splitIdx : Nat) (val : Val) : Array Val :=
  if len == 1 then
    values.set! splitIdx val
  else if len == 0 then
    values.push val
  else if len == 2 then
    (values.pop).set! splitIdx val
  else
    (values.shrink splitIdx).push val

/-- Fast in-place stack update for `states` after popping `len` states, returning `(states', topState)`. -/
@[inline]
private def popStates (states : Array UInt32) (len : Nat) : Array UInt32 × UInt32 :=
  if len == 0 then
    (states, states.back?.getD 0)
  else if len == 1 then
    let s' := states.pop
    (s', s'.back?.getD 0)
  else if len == 2 then
    let s' := states.pop.pop
    (s', s'.back?.getD 0)
  else
    let s' := states.shrink (states.size - len)
    (s', s'.back?.getD 0)

/-- High-performance inner loop for fallible/stateful reductions. -/
@[specialize]
private partial def stepSliceLoop [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32)
    (tok : Tok)
    (termId : UInt32)
    (tokVal : Val)
    (fuel : UInt32) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  if fuel == 0 then
    .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
  else
    let code := table.lookupActionCodeFast cur termId
    if code > 0 then
      let nextState := code.toUInt32 - 1
      .ok { states := states.push nextState, values := values.push tokVal, extra := extra }
    else if code < -1 then
      let ruleId := (-code).toUInt32 - 1
      let rIdx := ruleId.toUSize
      let len := table.ruleLenFast rIdx
      let lhs := table.ruleLhsFast rIdx
      if len > values.size || len + 1 > states.size then
        .error (.internalError s!"stack underflow reducing rule {ruleId}")
      else
        let splitIdx := values.size - len
        match reduceFn ruleId values splitIdx extra with
        | .error e => .error e
        | .ok val extra' =>
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              stepSliceLoop table reduceFn states' values' extra' nextState tok termId tokVal (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              stepSliceLoop table reduceFn (statesPopped.push nextState) values' extra' nextState tok termId tokVal (fuel - 1)
    else
      .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

/-- High-performance push of a single token (fallible/stateful actions). -/
@[inline]
def stepSlice [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (p : ParserState Val Extra)
    (tok : Tok)
    (termId : UInt32)
    (tokVal : Val) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  let cur := p.states.back?.getD 0
  stepSliceLoop table reduceFn p.states p.values p.extra cur tok termId tokVal 1000000

/-- High-performance end-of-input loop (fallible/stateful actions). -/
@[specialize]
private partial def finishSliceLoop [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32)
    (fuel : UInt32) : Except (ParseError Tok Err) (Val × Extra) :=
  if fuel == 0 then
    .error (.internalError "reduction limit exceeded at end of input")
  else
    let code := table.lookupActionCodeFast cur 0
    if code == -1 then
      match values.back? with
      | some v => .ok (v, extra)
      | none => .error (.internalError "empty value stack on accept")
    else if code < -1 then
      let ruleId := (-code).toUInt32 - 1
      let rIdx := ruleId.toUSize
      let len := table.ruleLenFast rIdx
      let lhs := table.ruleLhsFast rIdx
      if len > values.size || len + 1 > states.size then
        .error (.internalError s!"stack underflow reducing rule {ruleId}")
      else
        let splitIdx := values.size - len
        match reduceFn ruleId values splitIdx extra with
        | .error e => .error e
        | .ok val extra' =>
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              finishSliceLoop table reduceFn states' values' extra' nextState (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              finishSliceLoop table reduceFn (statesPopped.push nextState) values' extra' nextState (fuel - 1)
    else
      .error (.syntaxError none (table.expectedTermNames cur.toNat))

/-- High-performance end-of-input completion (fallible/stateful actions). -/
@[inline]
def finishSlice [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (p : ParserState Val Extra) : Except (ParseError Tok Err) (Val × Extra) :=
  let cur := p.states.back?.getD 0
  finishSliceLoop table reduceFn p.states p.values p.extra cur 1000000

/-- Tail-recursive shift/reduce loop inside `parseArraySlice` (zero `forIn` tuple boxing). -/
@[specialize]
private partial def parseArraySliceGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (tokens : @& Array Tok)
    (idx : USize)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32) : Except (ParseError Tok Err) (Val × Extra) :=
  if h : idx.toNat < tokens.size then
    let tok := tokens.uget idx h
    let (tid, tokVal) := classify tok
    reduceLoop states values extra cur tok tid tokVal 1000000
  else
    finishSliceLoop table reduceFn states values extra cur 1000000
where
  reduceLoop (states : Array UInt32) (values : Array Val) (extra : Extra) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) (Val × Extra) :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseArraySliceGo table classify reduceFn tokens (idx + 1)
          (states.push nextState) (values.push tokVal) extra nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          match reduceFn ruleId values splitIdx extra with
          | .error e => .error e
          | .ok val extra' =>
            let values' := updateValues values len splitIdx val
            if len == 1 then
              let topState := states[states.size - 2]!
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                let states' := states.set! (states.size - 1) nextState
                reduceLoop states' values' extra' nextState tok tid tokVal (fuel - 1)
            else
              let (statesPopped, topState) := popStates states len
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                reduceLoop (statesPopped.push nextState) values' extra' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

/-- Single-loop batch driver over an `Array Tok` (zero per-token `ParserState`/`Except`/`forIn` allocation). -/
@[inline]
def parseArraySlice [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (extra : Extra)
    (tokens : @& Array Tok) : Except (ParseError Tok Err) (Val × Extra) :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseArraySliceGo table classify reduceFn tokens 0 states values extra 0

/-- Tail-recursive shift/reduce loop inside `parseListSlice`. -/
@[specialize]
private partial def parseListSliceGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (tokens : List Tok)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32) : Except (ParseError Tok Err) (Val × Extra) :=
  match tokens with
  | [] => finishSliceLoop table reduceFn states values extra cur 1000000
  | tok :: rest =>
    let (tid, tokVal) := classify tok
    reduceLoop rest states values extra cur tok tid tokVal 1000000
where
  reduceLoop (rest : List Tok) (states : Array UInt32) (values : Array Val) (extra : Extra)
      (cur : UInt32) (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) (Val × Extra) :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseListSliceGo table classify reduceFn rest
          (states.push nextState) (values.push tokVal) extra nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          match reduceFn ruleId values splitIdx extra with
          | .error e => .error e
          | .ok val extra' =>
            let values' := updateValues values len splitIdx val
            if len == 1 then
              let topState := states[states.size - 2]!
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                let states' := states.set! (states.size - 1) nextState
                reduceLoop rest states' values' extra' nextState tok tid tokVal (fuel - 1)
            else
              let (statesPopped, topState) := popStates states len
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                reduceLoop rest (statesPopped.push nextState) values' extra' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

/-- Single-loop batch driver over a `List Tok`. -/
@[inline]
def parseListSlice [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (extra : Extra)
    (tokens : List Tok) : Except (ParseError Tok Err) (Val × Extra) :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseListSliceGo table classify reduceFn tokens states values extra 0

/-- Chunked push loop feeding an `Array Tok` into an existing `(states, values, extra, cur)`
without calling `finish`. Enables `BSmtLib`-style token batching with $O(1)$ memory. -/
@[specialize]
private partial def stepArraySliceGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (tokens : @& Array Tok)
    (idx : USize)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  if h : idx.toNat < tokens.size then
    let tok := tokens.uget idx h
    let (tid, tokVal) := classify tok
    reduceLoop states values extra cur tok tid tokVal 1000000
  else
    .ok { states := states, values := values, extra := extra }
where
  reduceLoop (states : Array UInt32) (values : Array Val) (extra : Extra) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) (ParserState Val Extra) :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        stepArraySliceGo table classify reduceFn tokens (idx + 1)
          (states.push nextState) (values.push tokVal) extra nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          match reduceFn ruleId values splitIdx extra with
          | .error e => .error e
          | .ok val extra' =>
            let values' := updateValues values len splitIdx val
            if len == 1 then
              let topState := states[states.size - 2]!
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                let states' := states.set! (states.size - 1) nextState
                reduceLoop states' values' extra' nextState tok tid tokVal (fuel - 1)
            else
              let (statesPopped, topState) := popStates states len
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
              else
                let nextState := gotoCode - 1
                reduceLoop (statesPopped.push nextState) values' extra' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

/-- Feed a batch/chunk of tokens into an existing push `ParserState` (fallible/stateful actions). -/
@[inline]
def stepArraySlice [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (p : ParserState Val Extra)
    (tokens : @& Array Tok) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  let cur := p.states.back?.getD 0
  stepArraySliceGo table classify reduceFn tokens 0 p.states p.values p.extra cur

/-- Zero-buffer pull streaming loop (fallible/stateful actions + custom lexer error). -/
@[specialize]
private partial def parseStreamSliceGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (nextToken : σ → StreamStep Tok σ LexErr)
    (lexState : σ)
    (states : Array UInt32)
    (values : Array Val)
    (extra : Extra)
    (cur : UInt32) : Except (Sum LexErr (ParseError Tok Err)) (Val × Extra) :=
  match nextToken lexState with
  | .error le => .error (.inl le)
  | .eof =>
    match finishSliceLoop table reduceFn states values extra cur 1000000 with
    | .ok res => .ok res
    | .error pe => .error (.inr pe)
  | .token tok nextLex =>
    let (tid, tokVal) := classify tok
    reduceLoop nextLex states values extra cur tok tid tokVal 1000000
where
  reduceLoop (nextLex : σ) (states : Array UInt32) (values : Array Val) (extra : Extra)
      (cur : UInt32) (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (Sum LexErr (ParseError Tok Err)) (Val × Extra) :=
    if fuel == 0 then
      .error (.inr (.internalError "reduction limit exceeded (possible cyclic grammar)"))
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseStreamSliceGo table classify reduceFn nextToken nextLex
          (states.push nextState) (values.push tokVal) extra nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.inr (.internalError s!"stack underflow reducing rule {ruleId}"))
        else
          let splitIdx := values.size - len
          match reduceFn ruleId values splitIdx extra with
          | .error e => .error (.inr e)
          | .ok val extra' =>
            let values' := updateValues values len splitIdx val
            if len == 1 then
              let topState := states[states.size - 2]!
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.inr (.internalError s!"missing goto for state {topState}, non-terminal {lhs}"))
              else
                let nextState := gotoCode - 1
                let states' := states.set! (states.size - 1) nextState
                reduceLoop nextLex states' values' extra' nextState tok tid tokVal (fuel - 1)
            else
              let (statesPopped, topState) := popStates states len
              let gotoCode := table.lookupGotoFast topState lhs
              if gotoCode == 0 then
                .error (.inr (.internalError s!"missing goto for state {topState}, non-terminal {lhs}"))
              else
                let nextState := gotoCode - 1
                reduceLoop nextLex (statesPopped.push nextState) values' extra' nextState tok tid tokVal (fuel - 1)
      else
        .error (.inr (.syntaxError (some tok) (table.expectedTermNames cur.toNat)))

/-- Zero-buffer pull streaming driver (fallible/stateful actions + custom `LexErr`). -/
@[inline]
def parseStreamSlice [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Extra → ReduceResult Tok Err Val Extra)
    (extra : Extra)
    (nextToken : σ → StreamStep Tok σ LexErr)
    (initLex : σ) : Except (Sum LexErr (ParseError Tok Err)) (Val × Extra) :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseStreamSliceGo table classify reduceFn nextToken initLex states values extra 0

/-! ### Zero-allocation pure-action fast path (no `%extra_argument`, no fallible rules) -/

@[specialize]
private partial def stepPureLoop [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32)
    (tok : Tok)
    (termId : UInt32)
    (tokVal : Val)
    (fuel : UInt32) : Except (ParseError Tok Err) (ParserState Val Unit) :=
  if fuel == 0 then
    .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
  else
    let code := table.lookupActionCodeFast cur termId
    if code > 0 then
      let nextState := code.toUInt32 - 1
      .ok { states := states.push nextState, values := values.push tokVal, extra := () }
    else if code < -1 then
      let ruleId := (-code).toUInt32 - 1
      let rIdx := ruleId.toUSize
      let len := table.ruleLenFast rIdx
      let lhs := table.ruleLhsFast rIdx
      if len > values.size || len + 1 > states.size then
        .error (.internalError s!"stack underflow reducing rule {ruleId}")
      else
        let splitIdx := values.size - len
        let val := reduceFn ruleId values splitIdx
        let values' := updateValues values len splitIdx val
        if len == 1 then
          let topState := states[states.size - 2]!
          let gotoCode := table.lookupGotoFast topState lhs
          if gotoCode == 0 then
            .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
          else
            let nextState := gotoCode - 1
            let states' := states.set! (states.size - 1) nextState
            stepPureLoop table reduceFn states' values' nextState tok termId tokVal (fuel - 1)
        else
          let (statesPopped, topState) := popStates states len
          let gotoCode := table.lookupGotoFast topState lhs
          if gotoCode == 0 then
            .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
          else
            let nextState := gotoCode - 1
            stepPureLoop table reduceFn (statesPopped.push nextState) values' nextState tok termId tokVal (fuel - 1)
    else
      .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

@[inline]
def stepPure [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (p : ParserState Val Unit)
    (tok : Tok)
    (termId : UInt32)
    (tokVal : Val) : Except (ParseError Tok Err) (ParserState Val Unit) :=
  let cur := p.states.back?.getD 0
  stepPureLoop table reduceFn p.states p.values cur tok termId tokVal 1000000

@[specialize]
private partial def finishPureLoop [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32)
    (fuel : UInt32) : Except (ParseError Tok Err) Val :=
  if fuel == 0 then
    .error (.internalError "reduction limit exceeded at end of input")
  else
    let code := table.lookupActionCodeFast cur 0
    if code == -1 then
      match values.back? with
      | some v => .ok v
      | none => .error (.internalError "empty value stack on accept")
    else if code < -1 then
      let ruleId := (-code).toUInt32 - 1
      let rIdx := ruleId.toUSize
      let len := table.ruleLenFast rIdx
      let lhs := table.ruleLhsFast rIdx
      if len > values.size || len + 1 > states.size then
        .error (.internalError s!"stack underflow reducing rule {ruleId}")
      else
        let splitIdx := values.size - len
        let val := reduceFn ruleId values splitIdx
        let values' := updateValues values len splitIdx val
        if len == 1 then
          let topState := states[states.size - 2]!
          let gotoCode := table.lookupGotoFast topState lhs
          if gotoCode == 0 then
            .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
          else
            let nextState := gotoCode - 1
            let states' := states.set! (states.size - 1) nextState
            finishPureLoop table reduceFn states' values' nextState (fuel - 1)
        else
          let (statesPopped, topState) := popStates states len
          let gotoCode := table.lookupGotoFast topState lhs
          if gotoCode == 0 then
            .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
          else
            let nextState := gotoCode - 1
            finishPureLoop table reduceFn (statesPopped.push nextState) values' nextState (fuel - 1)
    else
      .error (.syntaxError none (table.expectedTermNames cur.toNat))

@[inline]
def finishPure [Inhabited Val]
    (table : ParseTable)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (p : ParserState Val Unit) : Except (ParseError Tok Err) Val :=
  let cur := p.states.back?.getD 0
  finishPureLoop table reduceFn p.states p.values cur 1000000

@[specialize]
private partial def parseArrayPureGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (tokens : @& Array Tok)
    (idx : USize)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32) : Except (ParseError Tok Err) Val :=
  if h : idx.toNat < tokens.size then
    let tok := tokens.uget idx h
    let (tid, tokVal) := classify tok
    reduceLoop states values cur tok tid tokVal 1000000
  else
    finishPureLoop table reduceFn states values cur 1000000
where
  reduceLoop (states : Array UInt32) (values : Array Val) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) Val :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseArrayPureGo table classify reduceFn tokens (idx + 1)
          (states.push nextState) (values.push tokVal) nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          let val := reduceFn ruleId values splitIdx
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              reduceLoop states' values' nextState tok tid tokVal (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              reduceLoop (statesPopped.push nextState) values' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

@[inline]
def parseArrayPure [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (tokens : @& Array Tok) : Except (ParseError Tok Err) Val :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseArrayPureGo table classify reduceFn tokens 0 states values 0

@[specialize]
private partial def parseListPureGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (tokens : List Tok)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32) : Except (ParseError Tok Err) Val :=
  match tokens with
  | [] => finishPureLoop table reduceFn states values cur 1000000
  | tok :: rest =>
    let (tid, tokVal) := classify tok
    reduceLoop rest states values cur tok tid tokVal 1000000
where
  reduceLoop (rest : List Tok) (states : Array UInt32) (values : Array Val) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) Val :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseListPureGo table classify reduceFn rest
          (states.push nextState) (values.push tokVal) nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          let val := reduceFn ruleId values splitIdx
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              reduceLoop rest states' values' nextState tok tid tokVal (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              reduceLoop rest (statesPopped.push nextState) values' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

@[inline]
def parseListPure [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (tokens : List Tok) : Except (ParseError Tok Err) Val :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseListPureGo table classify reduceFn tokens states values 0

/-- Chunked push loop for pure-action parsers (no `finish`, $O(1)$ batching). -/
@[specialize]
private partial def stepArrayPureGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (tokens : @& Array Tok)
    (idx : USize)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32) : Except (ParseError Tok Err) (ParserState Val Unit) :=
  if h : idx.toNat < tokens.size then
    let tok := tokens.uget idx h
    let (tid, tokVal) := classify tok
    reduceLoop states values cur tok tid tokVal 1000000
  else
    .ok { states := states, values := values, extra := () }
where
  reduceLoop (states : Array UInt32) (values : Array Val) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (ParseError Tok Err) (ParserState Val Unit) :=
    if fuel == 0 then
      .error (.internalError "reduction limit exceeded (possible cyclic grammar)")
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        stepArrayPureGo table classify reduceFn tokens (idx + 1)
          (states.push nextState) (values.push tokVal) nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.internalError s!"stack underflow reducing rule {ruleId}")
        else
          let splitIdx := values.size - len
          let val := reduceFn ruleId values splitIdx
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              reduceLoop states' values' nextState tok tid tokVal (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.internalError s!"missing goto for state {topState}, non-terminal {lhs}")
            else
              let nextState := gotoCode - 1
              reduceLoop (statesPopped.push nextState) values' nextState tok tid tokVal (fuel - 1)
      else
        .error (.syntaxError (some tok) (table.expectedTermNames cur.toNat))

/-- Feed a batch/chunk of tokens into an existing push `ParserState` (pure-action fast path). -/
@[inline]
def stepArrayPure [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (p : ParserState Val Unit)
    (tokens : @& Array Tok) : Except (ParseError Tok Err) (ParserState Val Unit) :=
  let cur := p.states.back?.getD 0
  stepArrayPureGo table classify reduceFn tokens 0 p.states p.values cur

/-- Zero-buffer pull streaming loop (pure-action fast path + custom lexer error). -/
@[specialize]
private partial def parseStreamPureGo [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (nextToken : σ → StreamStep Tok σ LexErr)
    (lexState : σ)
    (states : Array UInt32)
    (values : Array Val)
    (cur : UInt32) : Except (Sum LexErr (ParseError Tok Err)) Val :=
  match nextToken lexState with
  | .error le => .error (.inl le)
  | .eof =>
    match finishPureLoop table reduceFn states values cur 1000000 with
    | .ok res => .ok res
    | .error pe => .error (.inr pe)
  | .token tok nextLex =>
    let (tid, tokVal) := classify tok
    reduceLoop nextLex states values cur tok tid tokVal 1000000
where
  reduceLoop (nextLex : σ) (states : Array UInt32) (values : Array Val) (cur : UInt32)
      (tok : Tok) (tid : UInt32) (tokVal : Val) (fuel : UInt32) :
      Except (Sum LexErr (ParseError Tok Err)) Val :=
    if fuel == 0 then
      .error (.inr (.internalError "reduction limit exceeded (possible cyclic grammar)"))
    else
      let code := table.lookupActionCodeFast cur tid
      if code > 0 then
        let nextState := code.toUInt32 - 1
        parseStreamPureGo table classify reduceFn nextToken nextLex
          (states.push nextState) (values.push tokVal) nextState
      else if code < -1 then
        let ruleId := (-code).toUInt32 - 1
        let rIdx := ruleId.toUSize
        let len := table.ruleLenFast rIdx
        let lhs := table.ruleLhsFast rIdx
        if len > values.size || len + 1 > states.size then
          .error (.inr (.internalError s!"stack underflow reducing rule {ruleId}"))
        else
          let splitIdx := values.size - len
          let val := reduceFn ruleId values splitIdx
          let values' := updateValues values len splitIdx val
          if len == 1 then
            let topState := states[states.size - 2]!
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.inr (.internalError s!"missing goto for state {topState}, non-terminal {lhs}"))
            else
              let nextState := gotoCode - 1
              let states' := states.set! (states.size - 1) nextState
              reduceLoop nextLex states' values' nextState tok tid tokVal (fuel - 1)
          else
            let (statesPopped, topState) := popStates states len
            let gotoCode := table.lookupGotoFast topState lhs
            if gotoCode == 0 then
              .error (.inr (.internalError s!"missing goto for state {topState}, non-terminal {lhs}"))
            else
              let nextState := gotoCode - 1
              reduceLoop nextLex (statesPopped.push nextState) values' nextState tok tid tokVal (fuel - 1)
      else
        .error (.inr (.syntaxError (some tok) (table.expectedTermNames cur.toNat)))

/-- Zero-buffer pull streaming driver (pure-action fast path + custom `LexErr`). -/
@[inline]
def parseStreamPure [Inhabited Val]
    (table : ParseTable)
    (classify : Tok → UInt32 × Val)
    (reduceFn : UInt32 → @& Array Val → Nat → Val)
    (nextToken : σ → StreamStep Tok σ LexErr)
    (initLex : σ) : Except (Sum LexErr (ParseError Tok Err)) Val :=
  let states : Array UInt32 := (Array.mkEmpty 32).push 0
  let values : Array Val := Array.mkEmpty 32
  parseStreamPureGo table classify reduceFn nextToken initLex states values 0

/-! ### Simple programmatic API (`Array Val` args) -/

/-- Push a single token into the parser (programmatic API passing extracted `args : Array Val`). -/
def step [Inhabited Val]
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra)
    (tok : Tok)
    (termId : Nat)
    (tokVal : Val) : Except (ParseError Tok Err) (ParserState Val Extra) :=
  let wrapped (ruleId : UInt32) (values : @& Array Val) (base : Nat) (extra : Extra) :
      ReduceResult Tok Err Val Extra :=
    let args := values.extract base values.size
    match reduceFn ruleId.toNat args extra with
    | .ok (v, e) => .ok v e
    | .error e => .error (.custom e)
  stepSlice table wrapped p tok termId.toUInt32 tokVal

/-- Signal end-of-input (programmatic API passing extracted `args : Array Val`). -/
def finish [Inhabited Val]
    (table : ParseTable)
    (reduceFn : Nat → Array Val → Extra → Except Err (Val × Extra))
    (p : ParserState Val Extra) : Except (ParseError Tok Err) (Val × Extra) :=
  let wrapped (ruleId : UInt32) (values : @& Array Val) (base : Nat) (extra : Extra) :
      ReduceResult Tok Err Val Extra :=
    let args := values.extract base values.size
    match reduceFn ruleId.toNat args extra with
    | .ok (v, e) => .ok v e
    | .error e => .error (.custom e)
  finishSlice table wrapped p

/-- Convenience driver: push all tokens from a `List` and call `finish`. -/
def parseList [Inhabited Val]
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
