import Yuzu
import Tests.ElabTests
import Tests.Smt2Test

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
  let dump := aut.formatDump
  check ((dump.splitOn "State 0").length > 1) "formatDump missing State 0"
  check ((dump.splitOn "goto expr").length > 1) "formatDump missing goto expr"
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

private inductive ArithTok where
  | num (n : Int)
  | plus | minus | star | slash | lparen | rparen
  deriving Repr, BEq

def testRuntimeArith : IO Unit := do
  let .ok g := GrammarBuilder.empty
    |>.addTerminals ["Num", "Plus", "Minus", "Star", "Slash", "LParen", "RParen"]
    |>.addPrec .left ["Plus", "Minus"]
    |>.addPrec .left ["Star", "Slash"]
    |>.addPrec .right ["UMinus"]
    |>.setStart "expr"
    |>.addRule "expr" ["Num"]                     -- rule 1
    |>.addRule "expr" ["expr", "Plus", "expr"]    -- rule 2
    |>.addRule "expr" ["expr", "Minus", "expr"]   -- rule 3
    |>.addRule "expr" ["expr", "Star", "expr"]    -- rule 4
    |>.addRule "expr" ["expr", "Slash", "expr"]   -- rule 5
    |>.addRule "expr" ["Minus", "expr"] (precOverride := some "UMinus") -- rule 6
    |>.addRule "expr" ["LParen", "expr", "RParen"] -- rule 7
    |>.build
    | throw (IO.userError "runtime arith grammar failed")
  let table := ParseTable.fromAutomaton (buildAutomaton g .pagerLR1)
  let classify : ArithTok → Nat × Int
    | .num n => (1, n)
    | .plus => (2, 0)
    | .minus => (3, 0)
    | .star => (4, 0)
    | .slash => (5, 0)
    | .lparen => (6, 0)
    | .rparen => (7, 0)
  let reduceFn (ruleId : Nat) (args : Array Int) (_ : Unit) : Except String (Int × Unit) :=
    match ruleId with
    | 1 => .ok (args[0]!, ())
    | 2 => .ok (args[0]! + args[2]!, ())
    | 3 => .ok (args[0]! - args[2]!, ())
    | 4 => .ok (args[0]! * args[2]!, ())
    | 5 => if args[2]! == 0 then .error "div by zero" else .ok (args[0]! / args[2]!, ())
    | 6 => .ok (-args[1]!, ())
    | 7 => .ok (args[1]!, ())
    | _ => .error s!"unexpected rule {ruleId}"

  -- 1 + 2 * 3 = 7
  match ParserState.parseList table classify reduceFn () [.num 1, .plus, .num 2, .star, .num 3] with
  | .ok (7, ()) => pure ()
  | r1 => throw (IO.userError s!"expected 7, got {repr r1}")

  -- (1 + 2) * -3 = -9
  match ParserState.parseList table classify reduceFn ()
      [.lparen, .num 1, .plus, .num 2, .rparen, .star, .minus, .num 3] with
  | .ok (-9, ()) => pure ()
  | r2 => throw (IO.userError s!"expected -9, got {repr r2}")

  -- 10 - 3 - 2 = 5 (left-associative)
  match ParserState.parseList table classify reduceFn ()
      [.num 10, .minus, .num 3, .minus, .num 2] with
  | .ok (5, ()) => pure ()
  | r3 => throw (IO.userError s!"expected 5, got {repr r3}")

  -- Custom error on division by zero
  match ParserState.parseList table classify reduceFn () [.num 8, .slash, .num 0] with
  | .error (.custom "div by zero") => pure ()
  | r4 => throw (IO.userError s!"expected div by zero, got {repr r4}")

  -- Syntax error on unexpected RParen
  let r5 := ParserState.parseList table classify reduceFn () [.num 1, .plus, .rparen]
  match r5 with
  | .error (.syntaxError (some .rparen) expected) =>
    check (expected.contains "Num") s!"expected Num in {expected}"
  | other => throw (IO.userError s!"expected syntaxError on rparen, got {repr other}")

  -- Push-parser step-by-step incremental test
  let mut p := ParserState.init (Val := Int) ()
  for tok in [ArithTok.num 4, .star, .num 5] do
    let (tid, v) := classify tok
    match ParserState.step table reduceFn p tok tid v with
    | .ok p' => p := p'
    | .error e => throw (IO.userError s!"unexpected step error: {repr e}")
  match ParserState.finish (Tok := ArithTok) table reduceFn p with
  | .ok (20, ()) => pure ()
  | r6 => throw (IO.userError s!"expected 20, got {repr r6}")
  IO.println "testRuntimeArith: PASS"

-- Kernel-checked soundness certificate example (proved by Lean's kernel via `decide`,
-- with zero `native_decide` and zero `sorry`!): grammar `s ::= A | s A`.
private def litGrammar : Grammar := {
  termNames := #["$EOF", "A"]
  termPrecs := #[none, none]
  nonTermNames := #["$START", "s"]
  rules := #[
    { id := 0, lhs := 0, rhs := #[.nonTerm 1] },
    { id := 1, lhs := 1, rhs := #[.term 1] },
    { id := 2, lhs := 1, rhs := #[.nonTerm 1, .term 1] }
  ]
  startNonTerm := 1
}

private def litTable : ParseTable := {
  numStates := 4
  numTerms := 2
  numNonTerms := 2
  termNames := #["$EOF", "A"]
  ruleLhs := #[0, 1, 1]
  ruleLen := #[1, 1, 2]
  actionRowStart := #[0, 1, 3, 5, 7]
  actionTerm := #[1, 0, 1, 0, 1, 0, 1]
  actionCode := #[2, -2, -2, -1, 4, -3, -3]
  gotoRowStart := #[0, 1, 1, 1, 1]
  gotoNonTerm := #[1]
  gotoState := #[2]
}

private def litPastSyms : Array (List Symbol) := #[
  [],
  [.term 1],
  [.nonTerm 1],
  [.term 1, .nonTerm 1]
]

private theorem litTable_valid :
    Verify.validateSoundness litGrammar litTable litPastSyms = true := by
  decide

/-- Machine-checked soundness theorem for `litTable`: every accepted token stream
is provably a valid derivation of `s` in `litGrammar`. -/
theorem litTable_sound (input : List Nat) (fuel : Nat) (finalStack : List Verify.StackFrame)
    (hBound : ∀ t ∈ input, t < litTable.numTerms)
    (hAccept : Verify.verifiedRun litTable [] input fuel = some finalStack) :
    Verify.Derives litGrammar (.nonTerm litGrammar.startNonTerm) input :=
  Verify.verifiedParse_sound litTable_valid input fuel finalStack hBound (by decide) hAccept

def testVerifySoundness : IO Unit := do
  -- Confirm `litTable` matches what `buildAutomaton` generates
  let autLit := buildAutomaton litGrammar .pagerLR1
  check (Verify.validateSoundness litGrammar (ParseTable.fromAutomaton autLit) (Verify.computePastSyms autLit))
    "litGrammar generated table failed validateSoundness"

  -- Positive checks on Pager LR(1), LALR(1), and canonical LR(1) automata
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
    | throw (IO.userError "verify grammar failed")
  for alg in [LRAlgorithm.pagerLR1, .lalr1, .canonicalLR1] do
    let aut := buildAutomaton g alg
    let tbl := ParseTable.fromAutomaton aut
    let past := Verify.computePastSyms aut
    check (Verify.validateSoundness g tbl past) s!"validateSoundness failed for {repr alg}"

  -- Negative check: corrupting a rule length in the table MUST be rejected!
  let badTable := { litTable with ruleLen := litTable.ruleLen.set! 1 99 }
  check (!Verify.validateSoundness litGrammar badTable litPastSyms)
    "corrupted table should fail validateSoundness"

  -- Run verifiedRun on `A A A` ([1, 1, 1])
  match Verify.verifiedRun litTable [] [1, 1, 1] 100 with
  | some [_] => pure ()
  | other => throw (IO.userError s!"verifiedRun failed: {repr other}")

  IO.println "testVerifySoundness: PASS"

def main : IO Unit := do
  testGrammarBuilder
  testArithPrecAutomaton
  testPagerVsLalr
  testDanglingElse
  testNonAssoc
  testRuntimeArith
  testVerifySoundness
  Tests.ElabTests.runElabTests
  Tests.Smt2Test.runSmt2Tests
  IO.println "All tests passed!"
