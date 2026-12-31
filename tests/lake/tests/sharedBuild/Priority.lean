module

import Lake.Build.Actions
import Lake.Build.Context
public meta import Lake.Build.Context
import Lean.Setup

/-! Test shared-build priorities before, during and after import discovery. -/

open Lake

private def key (name : Lean.Name) := BuildKey.packageModule `app name
private def base := BuildKey.packageModule `lib `Base
private def chain (i : Nat) := key (.num `Chain i)
private def longestPath := 32
private def empty := ModulePriorities.collecting []
private def budget := 2

#guard empty.priority base == Task.Priority.default
#guard empty.workerPriority base == .normal
#guard ((empty.record base #[]).finish budget).priority base == Task.Priority.default

private def small := empty.record base #[]
  |>.record (key `Short) #[base]
  |>.record (key `Root) #[key `Short]
  |>.record (key `Isolated) #[]

#guard (small.finish budget).workerPriority (key `Isolated) == .normal

-- The two paths to Base form a diamond. The shorter path reaches Base last during ranking.
private def graph : ModulePriorities := Id.run do
  let mut g := empty.record base #[]
  g := g.record (key `Short) #[base]
  let mut previous := base
  for i in [:longestPath - 1] do
    g := g.record (chain i) #[previous]
    previous := chain i
  g := g.record (key `Root) #[key `Short, previous]
  g := g.record (key `Base) #[]
  for i in [:Task.Priority.max] do
    g := g.record (key (.num `Wide i)) #[key `Base]
  return g.record (key `Isolated) #[]

private def ready := graph.finish budget

#guard graph.priority base == Task.Priority.default
#guard graph.workerPriority (key `Short) == .normal
#guard ready.priority base == Task.Priority.max - 1
#guard ready.priority (chain 0) > ready.priority (key `Base)
#guard ready.priority (key `Short) > ready.priority (key `Root)
#guard ready.priority (key `Root) == Task.Priority.default
#guard ready.workerPriority base == .normal
#guard ready.workerPriority (chain (longestPath / 2)) == .normal
#guard ready.workerPriority (key `Root) == .normal
#guard ready.workerPriority (key `Short) == .background
#guard ready.workerPriority (key `Base) == .background
#guard ready.workerPriority (key (.num `Wide 0)) == .background
#guard ready.workerPriority (key `Isolated) == .background
#guard ready.workerPriority (key `Missing) == .normal

-- The path through Short has two edges. A gap equal to the budget stays normal.
private def gap := longestPath - 2
#guard (graph.finish gap).workerPriority (key `Short) == .normal
#guard (graph.finish (gap - 1)).workerPriority (key `Short) == .background

#guard ModulePriorities.continuationPriority false == Task.Priority.default
#guard ModulePriorities.continuationPriority true == Task.Priority.max
#guard ModulePriorities.continuationPriority true (needsLeanIR := true) == Task.Priority.default

private def late := ready.record (key `Late) #[key `Root]
#guard late.priority (key `Late) == Task.Priority.default
#guard late.priority (key `Root) == Task.Priority.default
#guard late.priority base == ready.priority base
#guard late.workerPriority (key `Late) == .normal
#guard late.workerPriority (key `Short) == .background

#guard WorkerPriority.background.underLoad 12 5 == .normal
#guard WorkerPriority.background.underLoad 12 6 == .background
#guard WorkerPriority.normal.underLoad 12 6 == .normal
#guard WorkerPriority.background.underLoad 3 1 == .normal
#guard WorkerPriority.background.underLoad 3 2 == .background
#guard WorkerPriority.background.underLoad 1 0 == .normal
#guard WorkerPriority.background.underLoad 1 1 == .background
#guard WorkerPriority.background.underLoad 0 6 == .normal

private def checkWorkers (dir : System.FilePath) : LogIO Unit := do
  let schedule? ← if ← useSharedBuild then
    let schedule ← SharedBuildSchedule.create budget
    let .collecting edges := graph | error "expected an unfinished graph"
    for (mod, imports) in edges.reverse do
      schedule.record mod imports
    pure (some schedule)
  else
    pure none
  let probe := fun (mod : BuildKey) (file : String) (args : Array String) =>
    withModuleWorker schedule? mod args fun leanArgs =>
      compileLeanModule "Worker.lean" "Worker.lean" {name := `Worker} (dir / file) {} leanArgs
  -- The first worker starts during discovery and stays active across all three probes.
  withModuleWorker schedule? (key `Short) #[] fun early => do
    unless early.isEmpty do error "early worker was throttled"
    if let some schedule := schedule? then schedule.finish
    probe base "base.json" #[]
    probe (key `Short) "short.json" #[]
    probe (key `Short) "override.json" #["-j2"]
  let expected := "test failure"
  let failed : LogIO Unit := withModuleWorker schedule? base #[] fun _ => error expected
  let caught ← try
    failed
    pure false
  catch pos =>
    let log ← takeLogFrom pos
    pure (log.entries.map (·.message) == #[expected])
  unless caught do error "expected worker failure was lost"
  -- A leaked count after either success or failure would throttle this worker.
  probe (key `Short) "idle.json" #[]

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a setup directory"
  unless (← (checkWorkers dir).toBaseIO {outLv := .trace}).isSome do
    throw <| IO.userError "worker compilation failed"
