import Yuzu

open Yuzu

def check (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure ()
  else throw (IO.userError s!"Assertion failed: {msg}")

def testGrammarBuilder : IO Unit := do
  let g? := GrammarBuilder.empty
    |>.addTerminals ["Num", "Plus", "Star", "LParen", "RParen"]
    |>.addPrec .left ["Plus"]
    |>.addPrec .left ["Star"]
    |>.setStart "expr"
    |>.addRule "expr" ["Num"]
    |>.addRule "expr" ["expr", "Plus", "expr"]
    |>.addRule "expr" ["expr", "Star", "expr"]
    |>.addRule "expr" ["LParen", "expr?", "RParen"]
    |>.build
  match g? with
  | .error e => throw (IO.userError s!"Unexpected grammar error: {e}")
  | .ok g =>
    check (g.numRules == 7) s!"expected 7 rules, got {g.numRules}"
    check (g.numTerms == 6) s!"expected 6 terminals (incl. $EOF), got {g.numTerms}"
    check (g.numNonTerms == 3) s!"expected 3 non-terminals ($START, expr, expr?), got {g.numNonTerms}"
    check (g.rules[2]!.prec == some { level := 1, assoc := .left }) "rule 2 prec mismatch"
    check (g.rules[3]!.prec == some { level := 2, assoc := .left }) "rule 3 prec mismatch"
    IO.println "testGrammarBuilder: PASS"

def testArithPrecAutomaton : IO Unit := do
  let .ok g := GrammarBuilder.empty
    |>.addTerminals ["Num", "Plus", "Minus", "Star", "Slash", "LParen", "RParen"]
    |>.addPrec .left ["Plus", "Minus"]
    |>.addPrec .left ["Star", "Slash"]
    |>.addPrec .right ["UMinus"]
    |>.setStart "expr"
    |>.addRule "expr" ["Num"]
    |>.addRule "expr" ["expr", "Plus", "expr"]
    |>.addRule "expr" ["expr", "Minus", "expr"]
    |>.addRule "expr" ["expr", "Star", "expr"]
    |>.addRule "expr" ["expr", "Slash", "expr"]
    |>.addRule "expr" ["Minus", "expr"] (precOverride := some "UMinus")
    |>.addRule "expr" ["LParen", "expr", "RParen"]
    |>.build
    | throw (IO.userError "arith grammar build failed")
  let aut := buildAutomaton g .pagerLR1
  check (aut.unresolvedConflicts.isEmpty)
    s!"expected 0 unresolved conflicts, got {aut.unresolvedConflicts.size}"
  check (aut.conflicts.size > 0) "expected precedence-resolved conflicts to be recorded"
  IO.println s!"testArithPrecAutomaton: PASS ({aut.numStates} states, 0 unresolved conflicts)"

def testPagerVsLalr : IO Unit := do
  -- Classic grammar that is LR(1) and Pager LR(1), but NOT LALR(1)
  let .ok g := GrammarBuilder.empty
    |>.addTerminals ["a", "b", "c", "d", "e"]
    |>.setStart "S"
    |>.addRule "S" ["a", "E", "c"]
    |>.addRule "S" ["a", "F", "d"]
    |>.addRule "S" ["b", "F", "c"]
    |>.addRule "S" ["b", "E", "d"]
    |>.addRule "E" ["e"]
    |>.addRule "F" ["e"]
    |>.build
    | throw (IO.userError "LR(1)-non-LALR grammar build failed")
  let pagerAut := buildAutomaton g .pagerLR1
  let lalrAut := buildAutomaton g .lalr1
  let canonAut := buildAutomaton g .canonicalLR1
  check (pagerAut.unresolvedConflicts.isEmpty)
    s!"Pager LR(1) should have 0 conflicts, got {pagerAut.unresolvedConflicts.size}"
  check (canonAut.unresolvedConflicts.isEmpty)
    s!"Canonical LR(1) should have 0 conflicts, got {canonAut.unresolvedConflicts.size}"
  check (lalrAut.reduceReduceCount == 2)
    s!"LALR(1) should have 2 R/R conflicts, got {lalrAut.reduceReduceCount}"
  IO.println s!"testPagerVsLalr: PASS (Pager: {pagerAut.numStates} states / 0 conflicts, LALR: {lalrAut.numStates} states / {lalrAut.reduceReduceCount} R/R)"

def testDanglingElse : IO Unit := do
  let .ok g := GrammarBuilder.empty
    |>.addTerminals ["If", "Then", "Else", "Other"]
    |>.setStart "stmt"
    |>.addRule "stmt" ["Other"]
    |>.addRule "stmt" ["If", "Then", "stmt"]
    |>.addRule "stmt" ["If", "Then", "stmt", "Else", "stmt"]
    |>.build
    | throw (IO.userError "dangling else grammar build failed")
  let aut := buildAutomaton g .pagerLR1
  check (aut.shiftReduceCount == 1) s!"expected 1 S/R conflict, got {aut.shiftReduceCount}"
  check (aut.reduceReduceCount == 0) s!"expected 0 R/R conflicts, got {aut.reduceReduceCount}"
  IO.println s!"testDanglingElse: PASS ({aut.numStates} states, 1 expected S/R conflict)"

def testNonAssoc : IO Unit := do
  let .ok g := GrammarBuilder.empty
    |>.addTerminals ["Num", "Lt"]
    |>.addPrec .nonassoc ["Lt"]
    |>.setStart "expr"
    |>.addRule "expr" ["Num"]
    |>.addRule "expr" ["expr", "Lt", "expr"]
    |>.build
    | throw (IO.userError "nonassoc grammar build failed")
  let aut := buildAutomaton g .pagerLR1
  check (aut.unresolvedConflicts.isEmpty) "nonassoc should resolve S/R conflict"
  let hasNonAssocErr := aut.states.any fun st =>
    st.actions.any fun (_, act) => act == .nonassocError
  check hasNonAssocErr "expected a nonassocError action in automaton"
  IO.println s!"testNonAssoc: PASS ({aut.numStates} states)"

def main : IO Unit := do
  testGrammarBuilder
  testArithPrecAutomaton
  testPagerVsLalr
  testDanglingElse
  testNonAssoc
  IO.println "All tests passed!"
