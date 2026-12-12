import Yuzu.LR

/-!
# Compressed Sparse Row (CSR) & O(1) Flat LR(1) Parse Tables

Packs LR(1) action and goto transitions into sorted per-state sparse arrays with
`Int32`-encoded actions for compact serialization (`encodeCompact` / `decodeCompact`)
and kernel-reducible verification (`lookupAction` / `lookupGoto`), while also building
O(1) direct-indexed `flatAction` / `flatGoto` caches for hot-loop runtime dispatch
(`lookupActionCodeFast` / `lookupGotoFast`).
-/

namespace Yuzu

/-- Encode an LR `Action` into a compact `Int32`:
- `0`   : error / nonassoc error (omitted from sparse table)
- `> 0` : `shift (code - 1)`
- `-1`  : `accept`
- `< -1`: `reduce ((-code) - 1)`
-/
def encodeAction : Action → Int32
  | .shift s => (s + 1).toInt32
  | .accept => -1
  | .reduce r => -((r + 1).toInt32)
  | .nonassocError => 0

/-- Decode a compact `Int32` action code back into an `Action`. -/
def decodeAction (code : Int32) : Option Action :=
  if code == 0 then none
  else if code > 0 then some (.shift (code.toInt - 1).toNat)
  else if code == -1 then some .accept
  else some (.reduce ((-code.toInt) - 1).toNat)

/-- Compact Compressed-Sparse-Row (CSR) LR(1) parse table with optional O(1) flat caches.

- The CSR arrays (`actionRowStart`, `actionTerm`, `actionCode`, `gotoRowStart`,
  `gotoNonTerm`, `gotoState`) are small to serialize and used by `Yuzu.Verify` and
  `expectedTermNames`.
- The flat caches (`flatAction`, `flatGoto`, `ruleLhs32`, `ruleLen32`) are populated
  once by `fromAutomaton` / `decodeCompact` for O(1) runtime dispatch.
-/
structure ParseTable where
  numStates : Nat
  numTerms : Nat
  numNonTerms : Nat
  termNames : Array String
  ruleLhs : Array Nat
  ruleLen : Array Nat
  /-- CSR row offsets for action table (`size = numStates + 1`). -/
  actionRowStart : Array Nat
  /-- Sorted terminal IDs for each state's valid actions. -/
  actionTerm : Array Nat
  /-- Encoded `Int32` actions parallel to `actionTerm`. -/
  actionCode : Array Int32
  /-- CSR row offsets for goto table (`size = numStates + 1`). -/
  gotoRowStart : Array Nat
  /-- Sorted non-terminal IDs for each state's goto transitions. -/
  gotoNonTerm : Array Nat
  /-- Target states parallel to `gotoNonTerm`. -/
  gotoState : Array Nat
  /-- Cached O(1) action matrix (`numStates * numTerms`), `0` = syntax error. -/
  flatAction : Array Int32 := #[]
  /-- Cached O(1) goto matrix (`numStates * numNonTerms`), `0` = missing, `> 0` = `state + 1`. -/
  flatGoto : Array UInt32 := #[]
  /-- Unboxed `UInt32` rule LHS array for hot-loop reductions. -/
  ruleLhs32 : Array UInt32 := #[]
  /-- Unboxed `UInt32` rule length array for hot-loop reductions. -/
  ruleLen32 : Array UInt32 := #[]
  /-- Cached `USize` terminal stride (`numTerms.toUSize`). -/
  numTermsU : USize := 0
  /-- Cached `USize` non-terminal stride (`numNonTerms.toUSize`). -/
  numNonTermsU : USize := 0
  deriving Repr, BEq, Inhabited

namespace ParseTable

private def maxFlatEntries : Nat := 2000000

/-- Populate O(1) flat caches (`flatAction`, `flatGoto`, `ruleLhs32`, `ruleLen32`) from CSR arrays. -/
def withFlatCache (t : ParseTable) : ParseTable := Id.run do
  let ruleLhs32 := t.ruleLhs.map (·.toUInt32)
  let ruleLen32 := t.ruleLen.map (·.toUInt32)
  let actSize := t.numStates * t.numTerms
  let flatAction ← do
    if actSize == 0 || actSize > maxFlatEntries then
      pure #[]
    else
      let mut arr : Array Int32 := Array.replicate actSize 0
      for s in [:t.numStates] do
        if s + 1 < t.actionRowStart.size then
          let lo := t.actionRowStart[s]!
          let hi := t.actionRowStart[s + 1]!
          let base := s * t.numTerms
          for idx in [lo:hi] do
            let tid := t.actionTerm[idx]!
            let code := t.actionCode[idx]!
            if tid < t.numTerms then
              arr := arr.set! (base + tid) code
      pure arr
  let gotoSize := t.numStates * t.numNonTerms
  let flatGoto ← do
    if gotoSize == 0 || gotoSize > maxFlatEntries then
      pure #[]
    else
      let mut arr : Array UInt32 := Array.replicate gotoSize 0
      for s in [:t.numStates] do
        if s + 1 < t.gotoRowStart.size then
          let lo := t.gotoRowStart[s]!
          let hi := t.gotoRowStart[s + 1]!
          let base := s * t.numNonTerms
          for idx in [lo:hi] do
            let nid := t.gotoNonTerm[idx]!
            let tgt := t.gotoState[idx]!
            if nid < t.numNonTerms then
              arr := arr.set! (base + nid) (tgt + 1).toUInt32
      pure arr
  return { t with
    flatAction := flatAction
    flatGoto := flatGoto
    ruleLhs32 := ruleLhs32
    ruleLen32 := ruleLen32
    numTermsU := t.numTerms.toUSize
    numNonTermsU := t.numNonTerms.toUSize }

/-- Binary search for `key` in `arr[lo ..< hi]`. Returns the matching index if found. -/
private def binarySearchIdx (arr : Array Nat) (lo hi key : Nat) : Option Nat :=
  let rec go (l r : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if l >= r then none
      else
        let mid := l + (r - l) / 2
        let v := arr[mid]!
        if v == key then some mid
        else if v < key then go (mid + 1) r fuel
        else go l mid fuel
  go lo hi (hi - lo + 1)

/-- Build a `ParseTable` (with O(1) flat caches) from a constructed `Automaton`. -/
def fromAutomaton (aut : Automaton) : ParseTable := Id.run do
  let g := aut.grammar
  let ruleLhs := g.rules.map (·.lhs)
  let ruleLen := g.rules.map (·.rhs.size)

  let mut actionRowStart : Array Nat := Array.mkEmpty (aut.states.size + 1)
  let mut actionTerm : Array Nat := #[]
  let mut actionCode : Array Int32 := #[]

  let mut gotoRowStart : Array Nat := Array.mkEmpty (aut.states.size + 1)
  let mut gotoNonTerm : Array Nat := #[]
  let mut gotoState : Array Nat := #[]

  for st in aut.states do
    actionRowStart := actionRowStart.push actionTerm.size
    for (tid, act) in st.actions do
      let code := encodeAction act
      if code != 0 then
        actionTerm := actionTerm.push tid
        actionCode := actionCode.push code

    gotoRowStart := gotoRowStart.push gotoNonTerm.size
    for (nid, tgt) in st.gotos do
      gotoNonTerm := gotoNonTerm.push nid
      gotoState := gotoState.push tgt

  actionRowStart := actionRowStart.push actionTerm.size
  gotoRowStart := gotoRowStart.push gotoNonTerm.size

  return withFlatCache {
    numStates := aut.states.size
    numTerms := g.numTerms
    numNonTerms := g.numNonTerms
    termNames := g.termNames
    ruleLhs := ruleLhs
    ruleLen := ruleLen
    actionRowStart := actionRowStart
    actionTerm := actionTerm
    actionCode := actionCode
    gotoRowStart := gotoRowStart
    gotoNonTerm := gotoNonTerm
    gotoState := gotoState
  }

/-- Look up the action for `(state, termId)` via CSR. Returns `none` on syntax error. -/
def lookupAction (t : ParseTable) (state : Nat) (termId : Nat) : Option Action :=
  if state + 1 < t.actionRowStart.size then
    let lo := t.actionRowStart[state]!
    let hi := t.actionRowStart[state + 1]!
    match binarySearchIdx t.actionTerm lo hi termId with
    | some idx => decodeAction t.actionCode[idx]!
    | none => none
  else
    none

/-- Look up the goto target state for `(state, nonTermId)` via CSR. -/
def lookupGoto (t : ParseTable) (state : Nat) (nonTermId : Nat) : Option Nat :=
  if state + 1 < t.gotoRowStart.size then
    let lo := t.gotoRowStart[state]!
    let hi := t.gotoRowStart[state + 1]!
    match binarySearchIdx t.gotoNonTerm lo hi nonTermId with
    | some idx => some t.gotoState[idx]!
    | none => none
  else
    none

private theorem usize_lt_to_nat_lt {α : Type} {a : Array α} {i : USize}
    (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (show i.toNat < a.size % USize.size from h) (Nat.mod_le _ _)

/-- Fast O(1) encoded action lookup (`0` = error, `> 0` = shift `code-1`, `-1` = accept, `< -1` = reduce `(-code)-1`).
Falls back to CSR if `flatAction` was not populated. -/
@[inline]
def lookupActionCodeFast (t : ParseTable) (state : UInt32) (termId : UInt32) : Int32 :=
  let idx := state.toUSize * t.numTermsU + termId.toUSize
  if h : idx < t.flatAction.usize then
    t.flatAction.uget idx (usize_lt_to_nat_lt h)
  else
    match t.lookupAction state.toNat termId.toNat with
    | some act => encodeAction act
    | none => 0

/-- Fast O(1) goto lookup (`0` = missing, `> 0` = `nextState + 1`).
Falls back to CSR if `flatGoto` was not populated. -/
@[inline]
def lookupGotoFast (t : ParseTable) (state : UInt32) (nonTermId : UInt32) : UInt32 :=
  let idx := state.toUSize * t.numNonTermsU + nonTermId.toUSize
  if h : idx < t.flatGoto.usize then
    t.flatGoto.uget idx (usize_lt_to_nat_lt h)
  else
    match t.lookupGoto state.toNat nonTermId.toNat with
    | some s => (s + 1).toUInt32
    | none => 0

/-- Fast unboxed rule length lookup (`UInt32`). -/
@[inline]
def ruleLenFast (t : ParseTable) (ruleId : USize) : Nat :=
  if h : ruleId < t.ruleLen32.usize then
    (t.ruleLen32.uget ruleId (usize_lt_to_nat_lt h)).toNat
  else
    t.ruleLen.getD ruleId.toNat 0

/-- Fast unboxed rule LHS lookup (`UInt32`). -/
@[inline]
def ruleLhsFast (t : ParseTable) (ruleId : USize) : UInt32 :=
  if h : ruleId < t.ruleLhs32.usize then
    t.ruleLhs32.uget ruleId (usize_lt_to_nat_lt h)
  else
    (t.ruleLhs.getD ruleId.toNat 0).toUInt32

/-- Return all terminal IDs that have a valid action in `state`. -/
def expectedTermIds (t : ParseTable) (state : Nat) : Array Nat :=
  if state + 1 < t.actionRowStart.size then
    let lo := t.actionRowStart[state]!
    let hi := t.actionRowStart[state + 1]!
    t.actionTerm.extract lo hi
  else
    #[]

/-- Return human-readable names of all terminals expected in `state`. -/
def expectedTermNames (t : ParseTable) (state : Nat) : Array String :=
  (t.expectedTermIds state).map fun tid => t.termNames.getD tid s!"<term:{tid}>"

private def encodeNatArray (arr : Array Nat) : String :=
  ",".intercalate (arr.toList.map toString)

private def encodeInt32Array (arr : Array Int32) : String :=
  ",".intercalate (arr.toList.map fun x => toString x.toInt)

private def decodeNatArray (s : String) : Array Nat :=
  if s.isEmpty then #[]
  else (s.splitOn ",").foldl (init := #[]) fun acc tok =>
    acc.push (tok.toNat?.getD 0)

private def decodeInt32Array (s : String) : Array Int32 :=
  if s.isEmpty then #[]
  else (s.splitOn ",").foldl (init := #[]) fun acc tok =>
    acc.push ((tok.toInt?.getD 0).toInt32)

/-- Serialize numeric tables into a compact ASCII string for fast Lean elaboration. -/
def encodeCompact (t : ParseTable) : String :=
  let parts := [
    toString t.numStates,
    toString t.numTerms,
    toString t.numNonTerms,
    encodeNatArray t.ruleLhs,
    encodeNatArray t.ruleLen,
    encodeNatArray t.actionRowStart,
    encodeNatArray t.actionTerm,
    encodeInt32Array t.actionCode,
    encodeNatArray t.gotoRowStart,
    encodeNatArray t.gotoNonTerm,
    encodeNatArray t.gotoState
  ]
  "|".intercalate parts

/-- Reconstruct a `ParseTable` (with O(1) flat caches) from `termNames` and an `encodeCompact` string. -/
def decodeCompact (termNames : Array String) (encoded : String) : ParseTable :=
  match encoded.splitOn "|" with
  | [ns, nt, nn, rLhs, rLen, aRow, aTerm, aCode, gRow, gNt, gSt] =>
    withFlatCache {
      numStates := ns.toNat?.getD 0
      numTerms := nt.toNat?.getD 0
      numNonTerms := nn.toNat?.getD 0
      termNames := termNames
      ruleLhs := decodeNatArray rLhs
      ruleLen := decodeNatArray rLen
      actionRowStart := decodeNatArray aRow
      actionTerm := decodeNatArray aTerm
      actionCode := decodeInt32Array aCode
      gotoRowStart := decodeNatArray gRow
      gotoNonTerm := decodeNatArray gNt
      gotoState := decodeNatArray gSt
    }
  | _ => default

end ParseTable

end Yuzu
