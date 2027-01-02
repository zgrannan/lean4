module

/-!
Check that resolving a promise wakes all readers of its result and of tasks that depend on it.
Readers of a second promise must keep waiting, including a task that receives a cancellation request.
-/

private def startReader (read : BaseIO α) (prio := Task.Priority.default) : BaseIO (Task α) := do
  let started ← IO.Promise.new (α := Unit)
  let reader ← BaseIO.asTask (prio := prio) do
    started.resolve ()
    read
  discard <| IO.wait started.result?
  return reader

private def checkResult (reader : Task (Option Nat)) (expected : Nat) : IO Unit := do
  let actual := reader.get
  unless actual == some expected do
    throw <| IO.userError s!"expected {expected}, got {actual}"

private def checkLateEnqueue (n : Nat) : IO Unit := do
  let value ← IO.Promise.new (α := Nat)
  let reader ← startReader (IO.wait value.result?)
  -- The writer can reach the queue just before or just after the reader blocks.
  let writer ← BaseIO.asTask (value.resolve n)
  IO.wait writer
  checkResult reader n

private def runRound (n : Nat) : IO Unit := do
  let p ← IO.Promise.new (α := Nat)
  let q ← IO.Promise.new (α := Nat)
  let onlyAny ← IO.Promise.new (α := Nat)
  let first := p.result?
  let second := q.result?
  let mapped := first.map (Option.map Nat.succ)
  let bound := first.bind (sync := true) fun _ => second
  let either ← startReader (IO.waitAny [second, onlyAny.result?]) .dedicated
  let eitherMapped ← startReader (IO.waitAny [second, mapped]) .dedicated
  let reader₁ ← BaseIO.asTask (IO.wait first)
  let reader₂ ← BaseIO.asTask (IO.wait first)
  let mappedReader ← BaseIO.asTask (IO.wait mapped)
  let boundReader ← BaseIO.asTask (IO.wait bound)
  let canceled ← BaseIO.asTask do
    let result ← IO.wait second
    return (result, ← IO.checkCanceled)

  -- With a pool limit of one, the marker runs only after all earlier pool tasks have blocked.
  let marker ← BaseIO.asTask (pure ())
  IO.wait marker
  IO.cancel canceled
  onlyAny.resolve (n + 3)
  checkResult either (n + 3)
  p.resolve n
  for reader in [reader₁, reader₂] do
    checkResult reader n
  for reader in [mappedReader, eitherMapped] do
    checkResult reader (n + 1)
  if (← IO.hasFinished boundReader) || (← IO.hasFinished canceled) then
    throw <| IO.userError "reader finished before the second promise resolved"

  q.resolve (n + 2)
  checkResult boundReader (n + 2)
  unless (← IO.wait canceled) == (some (n + 2), true) do
    throw <| IO.userError "reader lost its result or its cancellation request"

public def main : IO Unit := do
  let rounds := 32
  for n in [:rounds] do
    checkLateEnqueue n
    runRound n
