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
    -- Augmented start + 4 user rules + 2 expanded rules for `expr?` = 7 rules
    check (g.numRules == 7) s!"expected 7 rules, got {g.numRules}"
    check (g.numTerms == 6) s!"expected 6 terminals (incl. $EOF), got {g.numTerms}"
    check (g.numNonTerms == 3) s!"expected 3 non-terminals ($START, expr, expr?), got {g.numNonTerms}"
    -- Rule 2 (`expr ::= expr Plus expr`) should inherit Plus prec (level 1)
    check (g.rules[2]!.prec == some { level := 1, assoc := .left }) "rule 2 prec mismatch"
    -- Rule 3 (`expr ::= expr Star expr`) should inherit Star prec (level 2)
    check (g.rules[3]!.prec == some { level := 2, assoc := .left }) "rule 3 prec mismatch"
    IO.println "testGrammarBuilder: PASS"

def main : IO Unit := do
  testGrammarBuilder
  IO.println "All tests passed!"
