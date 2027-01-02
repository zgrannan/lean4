import LazyParser.Def

/-!
Tests that imported parsers are evaluated only on first use, at most once, and otherwise behave as
before: trailing parsers, parsers in a user category, parsers referring to other parser decls,
scoped parsers, tactic parsers as seen by `firstTacticTokens`, and parsers using a parser alias
registered by an imported initializer.
-/

open Lean Elab Command

/-- info: 0 -/
#guard_msgs in
#eval forceCount.get

example : counted_term = 0 := rfl
example : counted_term = 0 := rfl

/-- info: 1 -/
#guard_msgs in
#eval forceCount.get

example : (1 +++ 2) = 3 := rfl
example : [lazyCat| lc_one] = 1 := rfl
example : use_atom la_three = 3 := rfl

run_cmd do
  let env ← getEnv
  let choice ← ofExcept <| Parser.runParserCategory env `term "lazy_choice"
  unless choice.getKind == `lazyHigh do throwError "unexpected parser priority"
  let .error msg := Parser.runParserCategory env `lazyForward "lc_one"
    | throwError "a global parser saw a category declared later"
  unless msg.contains "failed to load parser `forwardDescr`: unknown parser category `lazyCat`" do
    throwError "{msg}"

-- Scoped entries are imported after all global categories are available.
open N in
run_cmd do
  discard <| ofExcept <| Parser.runParserCategory (← getEnv) `lazyForward "lc_one"

/-- error: Unknown identifier `zork_term` -/
#guard_msgs in
example := zork_term

open N in
example : zork_term = 4 := rfl

example : True := by lazy_tac

example : aliased bang! = 5 := rfl

/-- info: some "lazy_tac" -/
#guard_msgs in
#eval show CommandElabM _ from return (← Lean.Elab.Tactic.Doc.firstTacticTokens).find? `lazyTac
