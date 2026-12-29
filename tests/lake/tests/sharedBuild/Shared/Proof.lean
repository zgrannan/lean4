module

import all Init.Data.Nat.Basic
import all Lean.Data.Json.Basic
public import Lean.Environment

/-! Upgrade imports from the prepared library and check the resulting declarations. -/

public theorem sum : 20 + 22 = 42 := by decide
