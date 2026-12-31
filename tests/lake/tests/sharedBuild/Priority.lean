module

import Lake.Build.Context
public meta import Lake.Build.Context

/-! Test shared-build priorities before, during and after import discovery. -/

open Lake

private def key (name : Lean.Name) := BuildKey.packageModule `app name
private def base := BuildKey.packageModule `lib `Base
private def chain (i : Nat) := key (.num `Chain i)
private def longestPath := 32
private def empty := ModulePriorities.collecting []

#guard empty.priority base == Task.Priority.default
#guard (empty.record base #[]).finish.priority base == Task.Priority.default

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
  return g

#guard graph.priority base == Task.Priority.default
#guard graph.finish.priority base == Task.Priority.max - 1
#guard graph.finish.priority (chain 0) > graph.finish.priority (key `Base)
#guard graph.finish.priority (key `Short) > graph.finish.priority (key `Root)
#guard graph.finish.priority (key `Root) == Task.Priority.default

#guard ModulePriorities.continuationPriority false == Task.Priority.default
#guard ModulePriorities.continuationPriority true == Task.Priority.max
#guard ModulePriorities.continuationPriority true (needsLeanIR := true) == Task.Priority.default

private def late := graph.finish.record (key `Late) #[key `Root]
#guard late.priority (key `Late) == Task.Priority.default
#guard late.priority (key `Root) == Task.Priority.default
#guard late.priority base == graph.finish.priority base
