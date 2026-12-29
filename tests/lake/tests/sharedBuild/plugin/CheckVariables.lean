import Lean
/-! A plugin that rejects section variables through the stateful linter API. -/

open Lean Elab Command

initialize
  let _ ← registerStatefulLinter (τ := Unit) () (post := fun stx _ _ _ _ => do
    if stx.isOfKind ``Parser.Command.variable then
      logErrorAt stx "section variable rejected by test plugin")
