import Yuzu.Table

namespace Yuzu.Verify

/-!
# Translation Validation for LR(1) Parse Tables

Following Jourdan, Pottier, and Leroy (*Validating LR(1) Parsers*, ESOP 2012),
this module leaves the LR(1)/Pager/LALR table generator completely untrusted and
provides:

1. `Derives g sym toks`: the inductive context-free grammar derivation relation.
2. `computePastSyms`: untrusted certificate generator computing each state's
   guaranteed top-of-stack symbol prefix.
3. `validateSoundness`: a decidable boolean validator checking that a `ParseTable`
   and `pastSyms` certificate satisfy the LR(0) stack-shape invariants.
4. `verifiedParse_sound`: a machine-checked Lean theorem proving that for any
   `ParseTable` passing `validateSoundness`, every accepted token stream has a
   valid derivation `Derives g (.nonTerm g.startNonTerm) toks`.
-/

/-- `Derives g sym toks` holds when symbol `sym` derives terminal sequence `toks`
under context-free grammar `g`. -/
inductive Derives (g : Grammar) : Symbol → List Nat → Prop where
  | term (tid : Nat) : Derives g (.term tid) [tid]
  | rule (r : Rule) (hr : r ∈ g.rules.toList)
      (chunks : List (Symbol × List Nat))
      (hSyms : chunks.map Prod.fst = r.rhs.toList)
      (hParts : ∀ p ∈ chunks, Derives g p.1 p.2) :
      Derives g (.nonTerm r.lhs) (chunks.map Prod.snd).flatten

/-- Boolean prefix check `p <+: l`. -/
def isPrefixBool [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && isPrefixBool xs ys

theorem isPrefixBool_true_iff [DecidableEq α] {p l : List α} :
    isPrefixBool p l = true ↔ ∃ rest, l = p ++ rest := by
  induction p generalizing l with
  | nil => simp [isPrefixBool]
  | cons x xs ih =>
    cases l with
    | nil => simp [isPrefixBool]
    | cons y ys =>
      simp only [isPrefixBool, Bool.and_eq_true, decide_eq_true_eq, ih, List.cons_append]
      constructor
      · rintro ⟨rfl, rest, rfl⟩
        exact ⟨rest, rfl⟩
      · rintro ⟨rest, h⟩
        injection h with hxy hys
        exact ⟨hxy.symm, rest, hys⟩

/-- Longest common prefix of two lists. -/
def lcp [BEq α] : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => if x == y then x :: lcp xs ys else []

/-- Compute a `pastSyms` soundness certificate from an `Automaton` via greatest
fixed-point iteration over state transitions. -/
def computePastSyms (aut : Automaton) : Array (List Symbol) := Id.run do
  let n := aut.states.size
  let maxLen := aut.grammar.rules.foldl (fun m r => max m r.rhs.size) 1
  let mut past : Array (Option (List Symbol)) := Array.replicate n none
  if n == 0 then return #[]
  past := past.set! 0 (some [])

  let mut changed := true
  while changed do
    changed := false
    for st in aut.states do
      if let some ps := past[st.id]! then
        for (tid, act) in st.actions do
          if let .shift tgt := act then
            let cand := ((Symbol.term tid) :: ps).take maxLen
            match past[tgt]! with
            | none =>
              past := past.set! tgt (some cand)
              changed := true
            | some old =>
              let next := lcp old cand
              if next != old then
                past := past.set! tgt (some next)
                changed := true
        for (nid, tgt) in st.gotos do
          let cand := ((Symbol.nonTerm nid) :: ps).take maxLen
          match past[tgt]! with
          | none =>
            past := past.set! tgt (some cand)
            changed := true
          | some old =>
            let next := lcp old cand
            if next != old then
              past := past.set! tgt (some next)
              changed := true

  return past.map (·.getD [])

/-- Soundness certificate check for a single state `s` and terminal `t`. -/
def checkActionEntry (g : Grammar) (table : ParseTable) (pastSyms : Array (List Symbol))
    (s t : Nat) : Bool :=
  match table.lookupAction s t with
  | none | some .nonassocError => true
  | some (.shift s') =>
    s' < table.numStates &&
    isPrefixBool (pastSyms.getD s' []) (.term t :: pastSyms.getD s [])
  | some (.reduce rId) =>
    if h : rId < g.rules.size then
      let r := g.rules[rId]
      r.lhs < table.numNonTerms &&
      table.ruleLhs.getD rId 0 == r.lhs &&
      table.ruleLen.getD rId 0 == r.rhs.size &&
      isPrefixBool r.rhs.toList.reverse (pastSyms.getD s [])
    else false
  | some .accept =>
    t == Grammar.eofId &&
    isPrefixBool [.nonTerm g.startNonTerm] (pastSyms.getD s [])

/-- Soundness certificate check for a single goto `(s, nt)`. -/
def checkGotoEntry (table : ParseTable) (pastSyms : Array (List Symbol))
    (s nt : Nat) : Bool :=
  match table.lookupGoto s nt with
  | none => true
  | some s' =>
    s' < table.numStates &&
    isPrefixBool (pastSyms.getD s' []) (.nonTerm nt :: pastSyms.getD s [])

/-- Decidable soundness validator for `(g, table, pastSyms)`.
If this returns `true`, then every parse accepted by `table` is provably a valid
derivation of `g.startNonTerm` (see `verifiedParse_sound`). -/
def validateSoundness (g : Grammar) (table : ParseTable) (pastSyms : Array (List Symbol)) : Bool :=
  (0 < table.numStates) &&
  (pastSyms.size == table.numStates) &&
  (pastSyms.getD 0 []).isEmpty &&
  ((List.range table.numStates).all fun s =>
    ((List.range table.numTerms).all fun t =>
      checkActionEntry g table pastSyms s t) &&
    ((List.range table.numNonTerms).all fun nt =>
      checkGotoEntry table pastSyms s nt))

/-- One entry on the verified LR stack: `(state, symbol, derivedTerminalYield)`. -/
structure StackFrame where
  state : Nat
  sym : Symbol
  yield : List Nat
  deriving Repr, BEq

/-- Top LR state of a stack (`0` when empty). -/
def topState (stack : List StackFrame) : Nat :=
  match stack with
  | [] => 0
  | f :: _ => f.state

/-- All tokens represented on the stack, in left-to-right input order. -/
def stackYield (stack : List StackFrame) : List Nat :=
  (stack.reverse.map (·.yield)).flatten

/-- Stack invariant connecting the LR state stack to `pastSyms` and `Derives`. -/
structure StackInv (g : Grammar) (table : ParseTable) (pastSyms : Array (List Symbol))
    (stack : List StackFrame) : Prop where
  top_lt : topState stack < table.numStates
  past_prefix : ∃ rest, stack.map (·.sym) = pastSyms.getD (topState stack) [] ++ rest
  all_derive : ∀ f ∈ stack, Derives g f.sym f.yield
  tail_valid : ∀ f rest, stack = f :: rest →
    topState rest < table.numStates ∧
    ∃ rest', rest.map (·.sym) = pastSyms.getD (topState rest) [] ++ rest'

/-- Inductive recursive version of `StackInv` so popping any prefix preserves it cleanly. -/
inductive ValidStack (g : Grammar) (table : ParseTable) (pastSyms : Array (List Symbol)) :
    List StackFrame → Prop where
  | nil (h0 : 0 < table.numStates) (hp0 : pastSyms.getD 0 [] = []) :
      ValidStack g table pastSyms []
  | cons (f : StackFrame) (rest : List StackFrame)
      (hRest : ValidStack g table pastSyms rest)
      (hLt : f.state < table.numStates)
      (hDer : Derives g f.sym f.yield)
      (hPref : ∃ tail, f.sym :: rest.map (·.sym) = pastSyms.getD f.state [] ++ tail) :
      ValidStack g table pastSyms (f :: rest)

theorem ValidStack.top_lt {g table pastSyms stack}
    (h : ValidStack g table pastSyms stack) : topState stack < table.numStates := by
  cases h with
  | nil h0 _ => exact h0
  | cons _ _ _ hLt _ _ => exact hLt

theorem ValidStack.past_prefix {g table pastSyms stack}
    (h : ValidStack g table pastSyms stack) :
    ∃ tail, stack.map (·.sym) = pastSyms.getD (topState stack) [] ++ tail := by
  cases h with
  | nil _ hp0 => exact ⟨[], by simp [topState, hp0]⟩
  | cons _ _ _ _ _ hPref => exact hPref

theorem ValidStack.all_derive {g table pastSyms stack}
    (h : ValidStack g table pastSyms stack) :
    ∀ f ∈ stack, Derives g f.sym f.yield := by
  induction h with
  | nil => intro f hf; cases hf
  | cons f rest _ _ hDer _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hDer
    · exact ih x hx'

theorem ValidStack.drop {g table pastSyms stack} (n : Nat)
    (h : ValidStack g table pastSyms stack) :
    ValidStack g table pastSyms (stack.drop n) := by
  induction n generalizing stack with
  | zero => simpa using h
  | succ n ih =>
    cases h with
    | nil h0 hp0 => exact .nil h0 hp0
    | cons _ rest hRest _ _ _ => exact ih hRest

/-- Reference fuel-bounded LR(1) recognizer operating on `ParseTable`. -/
def verifiedRun (table : ParseTable) (stack : List StackFrame) (input : List Nat) :
    Nat → Option (List StackFrame)
  | 0 => none
  | fuel + 1 =>
    let s := topState stack
    let la := input.headD Grammar.eofId
    match table.lookupAction s la with
    | none | some .nonassocError => none
    | some .accept =>
      match input with
      | [] =>
        match stack with
        | [f] => some [f]
        | _ => none
      | _ :: _ => none
    | some (.shift s') =>
      match input with
      | [] => none
      | t :: rest =>
        verifiedRun table ({ state := s', sym := .term t, yield := [t] } :: stack) rest fuel
    | some (.reduce rId) =>
      let len := table.ruleLen.getD rId 0
      let lhs := table.ruleLhs.getD rId 0
      if len ≤ stack.length then
        let popped := stack.take len
        let restStack := stack.drop len
        let newYield := (popped.reverse.map (·.yield)).flatten
        match table.lookupGoto (topState restStack) lhs with
        | none => none
        | some s' =>
          verifiedRun table ({ state := s', sym := .nonTerm lhs, yield := newYield } :: restStack) input fuel
      else
        none

/-- Helper lemma extracting validation facts from `validateSoundness = true`. -/
private theorem validateSoundness_facts {g table pastSyms}
    (hv : validateSoundness g table pastSyms = true) :
    (0 < table.numStates) ∧
    (pastSyms.getD 0 [] = []) ∧
    (∀ s < table.numStates, ∀ t < table.numTerms,
      checkActionEntry g table pastSyms s t = true) ∧
    (∀ s < table.numStates, ∀ nt < table.numNonTerms,
      checkGotoEntry table pastSyms s nt = true) := by
  unfold validateSoundness at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, List.mem_range] at hv
  rcases hv with ⟨⟨⟨h0, _⟩, hp0⟩, hStates⟩
  refine ⟨h0, hp0, ?_, ?_⟩
  · intro s hs t ht
    exact (hStates s hs).1 t ht
  · intro s hs nt hnt
    exact (hStates s hs).2 nt hnt

private theorem list_take_eq_of_prefix {α : Type} {p l tail : List α}
    (h : l = p ++ tail) : l.take p.length = p := by
  subst h
  simp

private theorem stackYield_cons (f : StackFrame) (rest : List StackFrame) :
    stackYield (f :: rest) = stackYield rest ++ f.yield := by
  simp [stackYield, List.reverse_cons, List.map_append, List.flatten_append]

private theorem stackYield_reduce (stack : List StackFrame) (len : Nat) (s' lhs : Nat) :
    stackYield ({ state := s', sym := .nonTerm lhs,
                  yield := ((stack.take len).reverse.map (·.yield)).flatten } :: stack.drop len) =
    stackYield stack := by
  rw [stackYield_cons]
  unfold stackYield
  rw [← List.flatten_append, ← List.map_append, ← List.reverse_append, List.take_append_drop]

private theorem list_prefix_trans {α : Type} {a b c : List α}
    (h1 : ∃ t1, b = a ++ t1) (h2 : ∃ t2, c = b ++ t2) : ∃ t3, c = a ++ t3 := by
  rcases h1 with ⟨t1, rfl⟩
  rcases h2 with ⟨t2, rfl⟩
  exact ⟨t1 ++ t2, by rw [List.append_assoc]⟩

/-- Every valid shift/reduce run preserves `ValidStack` and total yield, proving soundness! -/
theorem verifiedRun_sound {g table pastSyms}
    (hv : validateSoundness g table pastSyms = true)
    (fuel : Nat) (stack : List StackFrame) (input : List Nat) (finalStack : List StackFrame)
    (hStack : ValidStack g table pastSyms stack)
    (hInputBound : ∀ t ∈ input, t < table.numTerms)
    (hEofBound : Grammar.eofId < table.numTerms)
    (hRun : verifiedRun table stack input fuel = some finalStack) :
    ∃ f, finalStack = [f] ∧
      f.sym = .nonTerm g.startNonTerm ∧
      Derives g (.nonTerm g.startNonTerm) (stackYield stack ++ input) := by
  obtain ⟨_, _, hAct, hGoto⟩ := validateSoundness_facts hv
  induction fuel generalizing stack input with
  | zero => simp [verifiedRun] at hRun
  | succ fuel ih =>
    unfold verifiedRun at hRun
    dsimp only at hRun
    have hsLt : topState stack < table.numStates := hStack.top_lt
    have hlaLt : input.headD Grammar.eofId < table.numTerms := by
      cases input with
      | nil => exact hEofBound
      | cons t ts => exact hInputBound t (by simp)
    have hEntry := hAct (topState stack) hsLt (input.headD Grammar.eofId) hlaLt
    unfold checkActionEntry at hEntry
    cases hLookup : table.lookupAction (topState stack) (input.headD Grammar.eofId) with
    | none => rw [hLookup] at hRun; simp at hRun
    | some act =>
      rw [hLookup] at hRun hEntry
      cases act with
      | nonassocError => simp at hRun
      | accept =>
        cases input with
        | cons _ _ => simp at hRun
        | nil =>
          cases stack with
          | nil => simp at hRun
          | cons f rest =>
            cases rest with
            | cons _ _ => simp at hRun
            | nil =>
              simp only [Option.some.injEq] at hRun
              simp only [Bool.and_eq_true, beq_iff_eq, isPrefixBool_true_iff] at hEntry
              rcases hStack.past_prefix with ⟨tail, hMap⟩
              rcases hEntry.2 with ⟨t2, hPast⟩
              rw [hPast] at hMap
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hMap
              injection hMap with hSym _
              have hDer : Derives g f.sym f.yield := hStack.all_derive f (by simp)
              rw [hSym] at hDer
              refine ⟨f, hRun.symm, hSym, ?_⟩
              simpa [stackYield] using hDer
      | shift s' =>
        cases input with
        | nil => simp at hRun
        | cons t rest =>
          simp only [List.headD_cons] at hEntry
          simp only [Bool.and_eq_true, decide_eq_true_eq, isPrefixBool_true_iff] at hEntry
          rcases hEntry with ⟨hs'Lt, t2, hPast'⟩
          have hPref : ∃ tail, Symbol.term t :: stack.map (·.sym) = pastSyms.getD s' [] ++ tail := by
            rcases hStack.past_prefix with ⟨tail, hMap⟩
            refine list_prefix_trans ⟨t2, hPast'⟩ ⟨tail, ?_⟩
            simp [hMap]
          have hStack' : ValidStack g table pastSyms
              ({ state := s', sym := .term t, yield := [t] } :: stack) :=
            .cons _ _ hStack hs'Lt (.term t) hPref
          have hRestBound : ∀ x ∈ rest, x < table.numTerms :=
            fun x hx => hInputBound x (List.mem_cons_of_mem t hx)
          have hRes := ih _ rest hStack' hRestBound hRun
          rcases hRes with ⟨f, hfEq, hfSym, hDer⟩
          refine ⟨f, hfEq, hfSym, ?_⟩
          rw [stackYield_cons, List.append_assoc] at hDer
          simpa using hDer
      | reduce rId =>
        dsimp only at hEntry
        split at hEntry
        · rename_i hrLt
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, isPrefixBool_true_iff] at hEntry
          rcases hEntry with ⟨⟨⟨hLhsLt, hLhsEq⟩, hLenEq⟩, hRhsPref⟩
          dsimp only at hRun
          split at hRun
          · rename_i hLenLe
            let popped := stack.take (table.ruleLen.getD rId 0)
            let restStack := stack.drop (table.ruleLen.getD rId 0)
            let newYield := (popped.reverse.map (·.yield)).flatten
            cases hG : table.lookupGoto (topState restStack) (table.ruleLhs.getD rId 0) with
            | none => rw [hG] at hRun; simp at hRun
            | some s' =>
              rw [hG] at hRun
              have hRestValid : ValidStack g table pastSyms restStack := hStack.drop _
              have hRestTopLt : topState restStack < table.numStates := hRestValid.top_lt
              have hrMem : g.rules[rId] ∈ g.rules.toList := Array.getElem_mem_toList hrLt
              have hGotoEntry := hGoto (topState restStack) hRestTopLt (table.ruleLhs.getD rId 0) (hLhsEq ▸ hLhsLt)
              unfold checkGotoEntry at hGotoEntry
              rw [hG] at hGotoEntry
              simp only [Bool.and_eq_true, decide_eq_true_eq, isPrefixBool_true_iff] at hGotoEntry
              rcases hGotoEntry with ⟨hs'Lt, t2, hPast'⟩
              -- Prove `popped.reverse` matches `g.rules[rId].rhs`
              have hStackRhsPref : ∃ tail', stack.map (·.sym) = g.rules[rId].rhs.toList.reverse ++ tail' :=
                list_prefix_trans hRhsPref hStack.past_prefix
              have hPopSyms : popped.map (·.sym) = g.rules[rId].rhs.toList.reverse := by
                rcases hStackRhsPref with ⟨tail', hMap⟩
                have hLenRhs : (g.rules[rId].rhs.toList.reverse).length = table.ruleLen.getD rId 0 := by
                  simp [hLenEq]
                calc popped.map (·.sym)
                    = (stack.map (·.sym)).take (table.ruleLen.getD rId 0) := by simp [popped, List.map_take]
                  _ = (stack.map (·.sym)).take (g.rules[rId].rhs.toList.reverse).length := by rw [hLenRhs]
                  _ = g.rules[rId].rhs.toList.reverse := list_take_eq_of_prefix hMap
              have hDerNew : Derives g (.nonTerm (table.ruleLhs.getD rId 0)) newYield := by
                rw [hLhsEq]
                let chunks := popped.reverse.map fun f => (f.sym, f.yield)
                have hChunksSyms : chunks.map Prod.fst = g.rules[rId].rhs.toList := by
                  simp [chunks, List.map_reverse, Function.comp_def, hPopSyms]
                have hChunksYield : (chunks.map Prod.snd).flatten = newYield := by
                  simp [chunks, newYield, Function.comp_def]
                have hChunksDer : ∀ p ∈ chunks, Derives g p.1 p.2 := by
                  intro p hp
                  simp only [chunks, List.mem_map, List.mem_reverse] at hp
                  rcases hp with ⟨f, hfPop, rfl⟩
                  exact hStack.all_derive f (List.mem_of_mem_take hfPop)
                rw [← hChunksYield]
                exact .rule g.rules[rId] hrMem chunks hChunksSyms hChunksDer
              have hPref' : ∃ tail, Symbol.nonTerm (table.ruleLhs.getD rId 0) :: restStack.map (·.sym) =
                  pastSyms.getD s' [] ++ tail := by
                rcases hRestValid.past_prefix with ⟨tail, hRestMap⟩
                refine list_prefix_trans ⟨t2, hPast'⟩ ⟨tail, ?_⟩
                simp [hRestMap]
              have hStack' : ValidStack g table pastSyms
                  ({ state := s', sym := .nonTerm (table.ruleLhs.getD rId 0), yield := newYield } :: restStack) :=
                .cons _ _ hRestValid hs'Lt hDerNew hPref'
              have hRes := ih _ input hStack' hInputBound hRun
              rcases hRes with ⟨f, hfEq, hfSym, hDer⟩
              refine ⟨f, hfEq, hfSym, ?_⟩
              have hYieldEq : stackYield ({ state := s', sym := .nonTerm (table.ruleLhs.getD rId 0), yield := newYield } :: restStack) =
                  stackYield stack := stackYield_reduce stack (table.ruleLen.getD rId 0) s' (table.ruleLhs.getD rId 0)
              rw [hYieldEq] at hDer
              exact hDer
          · simp at hRun
        · simp at hEntry

/-- Top-level soundness theorem: for any `(g, table, pastSyms)` accepted by
`validateSoundness`, every terminal sequence accepted by `verifiedRun` from the
initial empty stack has a valid CFG derivation `Derives g (.nonTerm g.startNonTerm) input`. -/
theorem verifiedParse_sound {g table pastSyms}
    (hv : validateSoundness g table pastSyms = true)
    (input : List Nat) (fuel : Nat) (finalStack : List StackFrame)
    (hInputBound : ∀ t ∈ input, t < table.numTerms)
    (hEofBound : Grammar.eofId < table.numTerms)
    (hAccept : verifiedRun table [] input fuel = some finalStack) :
    Derives g (.nonTerm g.startNonTerm) input := by
  obtain ⟨h0, hp0, _, _⟩ := validateSoundness_facts hv
  have hInit : ValidStack g table pastSyms [] := .nil h0 hp0
  have ⟨_, _, _, hDer⟩ := verifiedRun_sound hv fuel [] input finalStack hInit hInputBound hEofBound hAccept
  simpa [stackYield] using hDer

end Yuzu.Verify
