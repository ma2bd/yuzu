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

def main : IO Unit := do
  testGrammarBuilder
  testArithPrecAutomaton
  testPagerVsLalr
  testDanglingElse
  testNonAssoc
  testRuntimeArith
  Tests.ElabTests.runElabTests
  Tests.Smt2Test.runSmt2Tests
  IO.println "All tests passed!"
