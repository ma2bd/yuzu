import Std.Data.HashMap
import Yuzu.Grammar

/-!
# LR(1) Automaton Construction (Pager LR(1), LALR(1), Canonical LR(1))

Implements compact `UInt64`-bitset `TermSet`s, `NULLABLE`/`FIRST` fixed-point
computation, LR(1) item closures, Pager weak-compatibility state merging, operator
precedence/associativity conflict resolution, and human-readable state dumps.
-/

namespace Yuzu

/-- Compact bitset over terminal IDs `0 ..< numTerms`. -/
structure TermSet where
  words : Array UInt64
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

namespace TermSet

def numWords (numTerms : Nat) : Nat :=
  (numTerms + 63) / 64

def empty (numTerms : Nat) : TermSet :=
  { words := Array.replicate (numWords numTerms) 0 }

def singleton (numTerms : Nat) (tid : Nat) : TermSet :=
  let w := tid / 64
  let b := tid % 64
  let arr := Array.replicate (numWords numTerms) 0
  if h : w < arr.size then
    { words := arr.set w (1 <<< b.toUInt64) }
  else
    { words := arr }

def contains (s : TermSet) (tid : Nat) : Bool :=
  let w := tid / 64
  let b := tid % 64
  if h : w < s.words.size then
    (s.words[w] &&& (1 <<< b.toUInt64)) != 0
  else
    false

def insert (s : TermSet) (tid : Nat) : TermSet :=
  let w := tid / 64
  let b := tid % 64
  if h : w < s.words.size then
    let old := s.words[w]
    let next := old ||| (1 <<< b.toUInt64)
    if next == old then s else { words := s.words.set w next }
  else
    s

def union (a b : TermSet) : TermSet := Id.run do
  let n := max a.words.size b.words.size
  let mut res := Array.replicate n (0 : UInt64)
  for i in [:n] do
    let wa := a.words.getD i 0
    let wb := b.words.getD i 0
    res := res.set! i (wa ||| wb)
  return { words := res }

def intersects (a b : TermSet) : Bool := Id.run do
  let n := min a.words.size b.words.size
  for i in [:n] do
    if (a.words[i]! &&& b.words[i]!) != 0 then
      return true
  return false

def isSubsetOf (a b : TermSet) : Bool := Id.run do
  for i in [:a.words.size] do
    let wa := a.words[i]!
    let wb := b.words.getD i 0
    if (wa &&& (~~~wb)) != 0 then
      return false
  return true

def toList (s : TermSet) (numTerms : Nat) : List Nat := Id.run do
  let mut res : List Nat := []
  for i in [:numTerms] do
    if s.contains i then
      res := i :: res
  return res.reverse

def toArray (s : TermSet) (numTerms : Nat) : Array Nat :=
  (s.toList numTerms).toArray

end TermSet

/-- An LR(0) item `(ruleId, dot)` representing `lhs ::= α • β`. -/
structure LR0Item where
  ruleId : Nat
  dot : Nat
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

instance : Ord LR0Item where
  compare a b :=
    match compare a.ruleId b.ruleId with
    | .eq => compare a.dot b.dot
    | o => o

/-- An LR(1) item: an LR(0) item together with its lookahead terminal set. -/
structure LR1Item where
  item : LR0Item
  lookaheads : TermSet
  deriving Repr, BEq, Inhabited

/-- Parser table construction algorithm. -/
inductive LRAlgorithm where
  | pagerLR1
  | lalr1
  | canonicalLR1
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A single LR parser action on a lookahead terminal. -/
inductive Action where
  | shift (nextState : Nat)
  | reduce (ruleId : Nat)
  | accept
  | nonassocError
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Kind of grammar conflict encountered in an LR state. -/
inductive ConflictKind where
  | shiftReduce (shiftState : Nat) (reduceRule : Nat)
  | reduceReduce (rule1 : Nat) (rule2 : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A conflict (either resolved via precedence/associativity or unresolved). -/
structure Conflict where
  stateId : Nat
  termId : Nat
  kind : ConflictKind
  resolved : Action
  byPrecedence : Bool
  deriving Repr, BEq, Inhabited

/-- One state of the constructed LR(1) automaton. -/
structure LRState where
  id : Nat
  /-- Incoming grammar symbol (`none` only for the initial state 0). -/
  accessSym : Option Symbol
  /-- Kernel LR(1) items, sorted by `(ruleId, dot)`. -/
  kernel : Array LR1Item
  /-- Full LR(1) closure items, sorted by `(ruleId, dot)`. -/
  items : Array LR1Item
  /-- Resolved terminal actions, sorted by terminal ID. -/
  actions : Array (Nat × Action)
  /-- Non-terminal goto transitions, sorted by non-terminal ID. -/
  gotos : Array (Nat × Nat)
  deriving Repr, BEq, Inhabited

/-- Result of LR(1) automaton construction. -/
structure Automaton where
  grammar : Grammar
  algorithm : LRAlgorithm
  nullable : Array Bool
  first : Array TermSet
  states : Array LRState
  conflicts : Array Conflict
  deriving Repr, BEq, Inhabited

namespace Automaton

def numStates (a : Automaton) : Nat := a.states.size

/-- Conflicts that were NOT resolved by explicit precedence/associativity directives. -/
def unresolvedConflicts (a : Automaton) : Array Conflict :=
  a.conflicts.filter (!·.byPrecedence)

def shiftReduceCount (a : Automaton) : Nat :=
  (a.unresolvedConflicts.filter fun c =>
    match c.kind with | .shiftReduce _ _ => true | _ => false).size

def reduceReduceCount (a : Automaton) : Nat :=
  (a.unresolvedConflicts.filter fun c =>
    match c.kind with | .reduceReduce _ _ => true | _ => false).size

def formatConflict (a : Automaton) (c : Conflict) : String :=
  let g := a.grammar
  let tName := g.termName c.termId
  match c.kind with
  | .shiftReduce s r =>
    let ruleStr := match g.rules[r]? with | some rule => g.formatRule rule | none => s!"rule {r}"
    s!"state {c.stateId}, lookahead '{tName}': shift/reduce conflict (shift to {s} vs reduce [{ruleStr}])"
  | .reduceReduce r1 r2 =>
    let s1 := match g.rules[r1]? with | some rule => g.formatRule rule | none => s!"rule {r1}"
    let s2 := match g.rules[r2]? with | some rule => g.formatRule rule | none => s!"rule {r2}"
    s!"state {c.stateId}, lookahead '{tName}': reduce/reduce conflict ([{s1}] vs [{s2}])"

/-- Render a Lemon/Yacc-style `.out` state dump for debugging grammars. -/
def formatDump (a : Automaton) : String := Id.run do
  let g := a.grammar
  let mut lines : Array String := #[]
  for st in a.states do
    let acc := match st.accessSym with
      | none => "<init>"
      | some sym => g.symbolName sym
    lines := lines.push s!"State {st.id} (via {acc}):"
    for it in st.items do
      let las := (it.lookaheads.toList g.numTerms).map g.termName
      let laStr := ", ".intercalate las
      lines := lines.push s!"  {g.formatItem it.item.ruleId it.item.dot}   [{laStr}]"
    for (tid, act) in st.actions do
      let actStr := match act with
        | .shift ns => s!"shift {ns}"
        | .reduce r => s!"reduce {r} ({g.formatRule g.rules[r]!})"
        | .accept => "accept"
        | .nonassocError => "error (nonassoc)"
      lines := lines.push s!"  on '{g.termName tid}' => {actStr}"
    for (nid, ns) in st.gotos do
      lines := lines.push s!"  goto {g.nonTermName nid} => {ns}"
    lines := lines.push ""
  return "\n".intercalate lines.toList

end Automaton

section Construction

/-- Compute `NULLABLE` for every non-terminal via fixed-point iteration. -/
def computeNullable (g : Grammar) : Array Bool := Id.run do
  let mut nullable := Array.replicate g.numNonTerms false
  let mut changed := true
  while changed do
    changed := false
    for r in g.rules do
      if !nullable[r.lhs]! then
        let allNull := r.rhs.all fun
          | .term _ => false
          | .nonTerm nid => nullable[nid]!
        if allNull then
          nullable := nullable.set! r.lhs true
          changed := true
  return nullable

/-- Compute `FIRST` terminal bitsets for every non-terminal via fixed-point iteration. -/
def computeFirst (g : Grammar) (nullable : Array Bool) : Array TermSet := Id.run do
  let nT := g.numTerms
  let mut first := Array.replicate g.numNonTerms (TermSet.empty nT)
  let mut changed := true
  while changed do
    changed := false
    for r in g.rules do
      let mut acc := first[r.lhs]!
      for sym in r.rhs do
        match sym with
        | .term tid =>
          acc := acc.insert tid
          break
        | .nonTerm nid =>
          acc := acc.union first[nid]!
          if !nullable[nid]! then
            break
      if acc != first[r.lhs]! then
        first := first.set! r.lhs acc
        changed := true
  return first

/-- Compute `FIRST(rhs[start..])` combined with `trailing` lookaheads if the suffix is nullable. -/
private def firstOfSuffix (nullable : Array Bool) (first : Array TermSet)
    (rhs : Array Symbol) (start : Nat) (trailing : TermSet) (numTerms : Nat) : TermSet := Id.run do
  let mut acc := TermSet.empty numTerms
  let mut allNull := true
  for i in [start:rhs.size] do
    match rhs[i]! with
    | .term tid =>
      acc := acc.insert tid
      allNull := false
      break
    | .nonTerm nid =>
      acc := acc.union first[nid]!
      if !nullable[nid]! then
        allNull := false
        break
  if allNull then
    acc := acc.union trailing
  return acc

/-- Internal kernel representation: sorted core items paired with parallel lookahead sets. -/
private structure Kernel where
  core : Array LR0Item
  las : Array TermSet
  deriving BEq, Inhabited

private def kernelToItems (k : Kernel) : Array LR1Item := Id.run do
  let mut res := Array.mkEmpty k.core.size
  for i in [:k.core.size] do
    res := res.push { item := k.core[i]!, lookaheads := k.las[i]! }
  return res

/-- Compute the LR(1) closure of a kernel, sorted by `(ruleId, dot)`. -/
private def computeClosure (g : Grammar) (byLhs : Array (Array Nat))
    (nullable : Array Bool) (first : Array TermSet) (k : Kernel) : Array LR1Item := Id.run do
  let nT := g.numTerms
  let mut map : Std.HashMap LR0Item TermSet := {}
  let mut work : Array LR0Item := #[]
  let mut inWork : Std.HashMap LR0Item Bool := {}

  for i in [:k.core.size] do
    let it := k.core[i]!
    let la := k.las[i]!
    map := map.insert it la
    work := work.push it
    inWork := inWork.insert it true

  let mut head := 0
  while head < work.size do
    let it := work[head]!
    head := head + 1
    inWork := inWork.insert it false
    let r := g.rules[it.ruleId]!
    if it.dot < r.rhs.size then
      if let .nonTerm nextNt := r.rhs[it.dot]! then
        let itLa := map[it]!
        let nextLa := firstOfSuffix nullable first r.rhs (it.dot + 1) itLa nT
        for r2 in byLhs[nextNt]! do
          let target : LR0Item := { ruleId := r2, dot := 0 }
          let prev := map.getD target (TermSet.empty nT)
          let merged := prev.union nextLa
          if merged != prev || !map.contains target then
            map := map.insert target merged
            if !(inWork.getD target false) then
              work := work.push target
              inWork := inWork.insert target true

  let entries := map.toArray.qsort fun a b => compare a.1 b.1 == .lt
  return entries.map fun (item, lookaheads) => { item, lookaheads }

/-- Group outgoing transitions from a closed LR(1) state by symbol into sorted target `Kernel`s. -/
private def computeTransitions (g : Grammar) (items : Array LR1Item) : Array (Symbol × Kernel) := Id.run do
  let mut bySym : Std.HashMap Symbol (Array LR1Item) := {}
  for lr1 in items do
    let r := g.rules[lr1.item.ruleId]!
    if lr1.item.dot < r.rhs.size then
      let sym := r.rhs[lr1.item.dot]!
      let nextItem : LR1Item := {
        item := { ruleId := lr1.item.ruleId, dot := lr1.item.dot + 1 }
        lookaheads := lr1.lookaheads
      }
      let arr := bySym.getD sym #[]
      bySym := bySym.insert sym (arr.push nextItem)

  let entries := bySym.toArray.qsort fun a b => compare a.1 b.1 == .lt
  let mut res : Array (Symbol × Kernel) := Array.mkEmpty entries.size
  for (sym, rawItems) in entries do
    let sorted := rawItems.qsort fun a b => compare a.item b.item == .lt
    -- Deduplicate in case (should already be unique since `items` is unique)
    let mut core : Array LR0Item := Array.mkEmpty sorted.size
    let mut las : Array TermSet := Array.mkEmpty sorted.size
    for lr1 in sorted do
      core := core.push lr1.item
      las := las.push lr1.lookaheads
    res := res.push (sym, { core, las })
  return res

/-- Pager's weak compatibility predicate for two kernels sharing the same LR(0) core.
Two kernels `k1, k2` are weakly compatible iff merging them does not create any new
pair of items `(i, j)` with overlapping lookaheads that wasn't already overlapping
in `k1` or `k2`. -/
private def pagerWeaklyCompatible (k1 k2 : Kernel) : Bool := Id.run do
  let n := k1.core.size
  for i in [:n] do
    for j in [i + 1 : n] do
      let u1 := k1.las[i]!
      let v1 := k1.las[j]!
      let u2 := k2.las[i]!
      let v2 := k2.las[j]!
      let cross := u1.intersects v2 || u2.intersects v1
      if cross then
        let same := u1.intersects v1 || u2.intersects v2
        if !same then
          return false
  return true

private def kernelsCompatible (alg : LRAlgorithm) (k1 k2 : Kernel) : Bool :=
  match alg with
  | .lalr1 => true
  | .pagerLR1 => pagerWeaklyCompatible k1 k2
  | .canonicalLR1 => k1.las == k2.las

private def mergeKernel (dst src : Kernel) : Kernel × Bool := Id.run do
  let mut las := dst.las
  let mut changed := false
  for i in [:las.size] do
    let merged := las[i]!.union src.las[i]!
    if merged != las[i]! then
      las := las.set! i merged
      changed := true
  return ({ dst with las }, changed)

/-- Resolve a shift/reduce conflict using operator precedence & associativity.
Returns `(chosenAction, resolvedByPrecedence)`. -/
private def resolveShiftReduce (g : Grammar) (termId : Nat) (shiftState : Nat)
    (reduceRule : Nat) : Action × Bool :=
  match g.termPrec termId, g.rules[reduceRule]!.prec with
  | some tp, some rp =>
    if tp.level > rp.level then
      (.shift shiftState, true)
    else if tp.level < rp.level then
      (.reduce reduceRule, true)
    else
      match tp.assoc with
      | .left => (.reduce reduceRule, true)
      | .right => (.shift shiftState, true)
      | .nonassoc => (.nonassocError, true)
  | _, _ =>
    -- Standard default: prefer shift and flag as unresolved conflict
    (.shift shiftState, false)

/-- Build an LR(1) automaton (Pager LR(1) by default) from a normalized `Grammar`. -/
def buildAutomaton (g : Grammar) (alg : LRAlgorithm := .pagerLR1) : Automaton := Id.run do
  let nT := g.numTerms
  let byLhs := g.rulesByLhs
  let nullable := computeNullable g
  let first := computeFirst g nullable

  -- Initial kernel: [$START ::= • start, {$EOF}]
  let initCore : Array LR0Item := #[{ ruleId := 0, dot := 0 }]
  let initLas : Array TermSet := #[TermSet.singleton nT Grammar.eofId]
  let initKernel : Kernel := { core := initCore, las := initLas }
  let initClosure := computeClosure g byLhs nullable first initKernel

  let mut kernels : Array Kernel := #[initKernel]
  let mut closures : Array (Array LR1Item) := #[initClosure]
  let mut accessSyms : Array (Option Symbol) := #[none]
  let mut byCore : Std.HashMap (Array LR0Item) (Array Nat) :=
    ({} : Std.HashMap (Array LR0Item) (Array Nat)).insert initCore #[0]
  let mut trans : Std.HashMap (Nat × Symbol) Nat := {}

  let mut work : Array Nat := #[0]
  let mut inWork : Array Bool := #[true]
  let mut head := 0

  while head < work.size do
    let sid := work[head]!
    head := head + 1
    inWork := inWork.set! sid false

    let outgoing := computeTransitions g closures[sid]!
    for (sym, kNew) in outgoing do
      let cands := byCore.getD kNew.core #[]
      -- Prefer existing target if still compatible
      let existing? := trans[(sid, sym)]?
      let mut chosen? : Option Nat := none
      if let some prevTgt := existing? then
        if kernelsCompatible alg kernels[prevTgt]! kNew then
          chosen? := some prevTgt
      if chosen?.isNone then
        for cand in cands do
          if kernelsCompatible alg kernels[cand]! kNew then
            chosen? := some cand
            break

      match chosen? with
      | none =>
        let newId := kernels.size
        kernels := kernels.push kNew
        closures := closures.push (computeClosure g byLhs nullable first kNew)
        accessSyms := accessSyms.push (some sym)
        byCore := byCore.insert kNew.core (cands.push newId)
        trans := trans.insert (sid, sym) newId
        work := work.push newId
        inWork := inWork.push true
      | some tgt =>
        trans := trans.insert (sid, sym) tgt
        let (mergedK, changed) := mergeKernel kernels[tgt]! kNew
        if changed then
          kernels := kernels.set! tgt mergedK
          closures := closures.set! tgt (computeClosure g byLhs nullable first mergedK)
          if !inWork[tgt]! then
            work := work.push tgt
            inWork := inWork.set! tgt true

  -- BFS from state 0 to prune any states orphaned by Pager redirects & assign dense IDs
  let mut reachable : Array Bool := Array.replicate kernels.size false
  let mut oldToNew : Array (Option Nat) := Array.replicate kernels.size none
  let mut order : Array Nat := #[]
  reachable := reachable.set! 0 true
  oldToNew := oldToNew.set! 0 (some 0)
  order := order.push 0
  let mut bHead := 0
  while bHead < order.size do
    let u := order[bHead]!
    bHead := bHead + 1
    let outgoing := computeTransitions g closures[u]!
    for (sym, _) in outgoing do
      if let some v := trans[(u, sym)]? then
        if !reachable[v]! then
          reachable := reachable.set! v true
          oldToNew := oldToNew.set! v (some order.size)
          order := order.push v

  -- Build final states, action tables, goto tables, and conflict list
  let mut states : Array LRState := Array.mkEmpty order.size
  let mut allConflicts : Array Conflict := #[]

  for newId in [:order.size] do
    let oldId := order[newId]!
    let cl := closures[oldId]!
    let mut actMap : Std.HashMap Nat Action := {}
    let mut gotoMap : Std.HashMap Nat Nat := {}

    -- 1. Collect shift and goto transitions
    for lr1 in cl do
      let r := g.rules[lr1.item.ruleId]!
      if lr1.item.dot < r.rhs.size then
        let sym := r.rhs[lr1.item.dot]!
        if let some oldTgt := trans[(oldId, sym)]? then
          if let some newTgt := oldToNew[oldTgt]! then
            match sym with
            | .term tid =>
              actMap := actMap.insert tid (.shift newTgt)
            | .nonTerm nid =>
              gotoMap := gotoMap.insert nid newTgt

    -- 2. Collect reduce and accept actions, resolving any conflicts
    for lr1 in cl do
      let r := g.rules[lr1.item.ruleId]!
      if lr1.item.dot == r.rhs.size then
        for tid in lr1.lookaheads.toList nT do
          let newAct : Action :=
            if lr1.item.ruleId == 0 && tid == Grammar.eofId then .accept
            else .reduce lr1.item.ruleId
          match actMap[tid]? with
          | none =>
            actMap := actMap.insert tid newAct
          | some prevAct =>
            if prevAct == newAct then
              pure ()
            else
              match prevAct, newAct with
              | .shift s, .reduce rId =>
                let (chosen, byPrec) := resolveShiftReduce g tid s rId
                actMap := actMap.insert tid chosen
                allConflicts := allConflicts.push {
                  stateId := newId
                  termId := tid
                  kind := .shiftReduce s rId
                  resolved := chosen
                  byPrecedence := byPrec
                }
              | .reduce rId, .shift s =>
                let (chosen, byPrec) := resolveShiftReduce g tid s rId
                actMap := actMap.insert tid chosen
                allConflicts := allConflicts.push {
                  stateId := newId
                  termId := tid
                  kind := .shiftReduce s rId
                  resolved := chosen
                  byPrecedence := byPrec
                }
              | .reduce r1, .reduce r2 =>
                let chosen := .reduce (min r1 r2)
                actMap := actMap.insert tid chosen
                allConflicts := allConflicts.push {
                  stateId := newId
                  termId := tid
                  kind := .reduceReduce r1 r2
                  resolved := chosen
                  byPrecedence := false
                }
              | _, _ =>
                -- Nonassoc error or accept already present; keep earlier action
                pure ()

    -- 3. Statically materialize `%fallback` chains into missing terminal entries
    if !g.fallbacks.isEmpty then
      let origActMap := actMap
      for tid in [1:nT] do
        if !actMap.contains tid then
          let mut cur := tid
          let mut steps := 0
          while steps < nT do
            match g.fallbacks.getD cur none with
            | none => break
            | some fb =>
              if let some fbAct := origActMap[fb]? then
                if fbAct != .nonassocError then
                  actMap := actMap.insert tid fbAct
                break
              cur := fb
              steps := steps + 1

    -- 4. Statically materialize `%wildcard` into any remaining missing terminal entries (excluding $EOF)
    if let some wid := g.wildcardTerm then
      if let some wAct := actMap[wid]? then
        if wAct != .nonassocError then
          for tid in [1:nT] do
            if !actMap.contains tid then
              actMap := actMap.insert tid wAct

    let actions := actMap.toArray.qsort fun a b => a.1 < b.1
    let gotos := gotoMap.toArray.qsort fun a b => a.1 < b.1
    states := states.push {
      id := newId
      accessSym := accessSyms[oldId]!
      kernel := kernelToItems kernels[oldId]!
      items := cl
      actions := actions
      gotos := gotos
    }

  return {
    grammar := g
    algorithm := alg
    nullable := nullable
    first := first
    states := states
    conflicts := allConflicts
  }

end Construction

end Yuzu
