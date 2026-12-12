import Yuzu.LR

/-!
# Compressed Sparse Row (CSR) LR(1) Parse Tables

Packs LR(1) action and goto transitions into sorted per-state sparse arrays with
`Int32`-encoded actions, binary-search lookup, expected-token queries, and compact
string serialization (`encodeCompact` / `decodeCompact`).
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

/-- Compact Compressed-Sparse-Row (CSR) LR(1) parse table.

Designed to be both fast to query (binary search over small sorted per-state rows)
and compact to emit directly into generated Lean source files.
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
  deriving Repr, BEq, Inhabited

namespace ParseTable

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

/-- Build a `ParseTable` from a constructed `Automaton`. -/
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

  return {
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

/-- Look up the action for `(state, termId)`. Returns `none` on syntax error. -/
def lookupAction (t : ParseTable) (state : Nat) (termId : Nat) : Option Action :=
  if state + 1 < t.actionRowStart.size then
    let lo := t.actionRowStart[state]!
    let hi := t.actionRowStart[state + 1]!
    match binarySearchIdx t.actionTerm lo hi termId with
    | some idx => decodeAction t.actionCode[idx]!
    | none => none
  else
    none

/-- Look up the goto target state for `(state, nonTermId)`. -/
def lookupGoto (t : ParseTable) (state : Nat) (nonTermId : Nat) : Option Nat :=
  if state + 1 < t.gotoRowStart.size then
    let lo := t.gotoRowStart[state]!
    let hi := t.gotoRowStart[state + 1]!
    match binarySearchIdx t.gotoNonTerm lo hi nonTermId with
    | some idx => some t.gotoState[idx]!
    | none => none
  else
    none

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

/-- Reconstruct a `ParseTable` from `termNames` and an `encodeCompact` string. -/
def decodeCompact (termNames : Array String) (encoded : String) : ParseTable :=
  match encoded.splitOn "|" with
  | [ns, nt, nn, rLhs, rLen, aRow, aTerm, aCode, gRow, gNt, gSt] =>
    { numStates := ns.toNat?.getD 0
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
      gotoState := decodeNatArray gSt }
  | _ => default

end ParseTable

end Yuzu
