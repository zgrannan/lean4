module

meta import Lean.CoreM

/-!
Universe substitution must release references into temporary imports before
`withImportModules` unmaps them, even when the caller's thread then exits.
-/

open Lean

meta section

private unsafe def checkSubstitution : IO Unit :=
  withImportModules #[{ module := `Init.Prelude }] {} fun env => do
    let some decl := env.find? `id | throw <| IO.userError "missing id"
    let type := decl.type.instantiateLevelParams decl.levelParams [Level.zero]
    if type.hasLevelParam then
      throw <| IO.userError "id still has a universe parameter"

#eval show IO Unit from do
  let task ← IO.asTask (prio := .dedicated) checkSubstitution
  IO.ofExcept (← IO.wait task)
