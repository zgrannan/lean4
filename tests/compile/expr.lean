import Lean

open Lean

private def checkReplacedExprData : IO Unit := do
  let old : Expr := .const `Nat []
  let replacement : Expr := .const `Int []
  let contexts : List (String × (Expr → Expr)) :=
    [ ("lambda", fun e => .lam `x e (.bvar 0) .default)
    , ("forall", fun e => .forallE `x e (.const `Bool []) .default)
    , ("let", fun e => .letE `x e (.lit (.natVal 0)) (.bvar 0) false)
    , ("nondependent let", fun e => .letE `x e (.lit (.natVal 0)) (.const `Bool []) true)
    , ("metadata", fun e => .mdata MData.empty e)
    , ("projection", fun e => .proj `Prod 0 e)
    , ("large projection index", fun e => .proj `Prod (2 ^ 70 + 3) e) ]
  for (label, context) in contexts do
    let actual := (context old).replace fun e => if e == old then some replacement else none
    let expected := context replacement
    unless actual.data == expected.data do
      throw (IO.userError s!"different Expr.data for {label}: {actual.hash} vs {expected.hash}")

def main : IO UInt32 := do
checkReplacedExprData
let e := mkAppN (mkConst `f) #[mkConst `a, mkConst `b]
IO.println e
IO.println s!"hash: {e.hash}"
IO.println e.getAppArgs
pure 0
