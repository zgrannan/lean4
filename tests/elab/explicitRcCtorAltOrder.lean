module
meta import all Lean.Compiler.LCNF.ExplicitRC

/-! A constructor discriminant and the first projection in its branch need distinct
indices to keep reference-count operations in the same order across free variable renamings. -/

open Lean Compiler.LCNF

#eval show CoreM Unit from CompilerM.run (phase := .impure) do
  let xs ← mkAuxParam (pu := .impure) ImpureType.tobject
  let tail ← mkLetDecl (pu := .impure) `tail ImpureType.tobject (.oproj 1 xs.fvarId)
  let cons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
  let checkOrder : RcM Unit := withParams #[xs] do
    withCtorAlt xs.fvarId cons do
      withLetDecl tail do
        unless (← getVarInfo xs.fvarId).idx < (← getVarInfo tail.fvarId).idx do
          throwError "the discriminant needs a smaller RC index than its projection"
  checkOrder.run { resetTargets := {} } |>.run' {}
