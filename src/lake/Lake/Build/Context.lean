/-
Copyright (c) 2021 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module

prelude
public import Lake.Config.Cache
public import Lake.Config.Context
public import Lake.Build.Job.Basic
import Init.Data.Nat.Sqrt.Basic
import Std.Data.HashMap.AdditionalOperations

open System
namespace Lake

/-- Configuration options for a Lake build. -/
public structure BuildConfig extends LogConfig where
  /-- Whether to use modification times for trace checking. -/
  oldMode : Bool := false
  /-- Whether to trust `.hash` files. -/
  trustHash : Bool := true
  /-- Early exit if a target has to be rebuilt. -/
  noBuild : Bool := false
  /-- Stop scheduling new build jobs after the first required target failure. -/
  failFast : Bool := false
  /-- Verbosity level (`-q`, `-v`, or neither). -/
  verbosity : Verbosity := .normal
  /-- Whether to print a message when the build finishes successfully (if not quiet). -/
  showSuccess : Bool := false
  /-- File to save tracked input-to-output mappings from the build of a package. -/
  outputsFile? : Option FilePath := none
  /-- When tracking input-to-output mappings, the workspace index of the tracked package. -/
  outputsIdx : Nat := 0
  /--
  Per-package Lean option overrides, applied to every module whose owning
  package's `baseName` appears as a key. When `recFetchSetup` builds module
  `M`, the `LeanOptions` associated with `M.pkg.baseName` (if any) are appended
  to `M.leanOptions`, overriding clashing entries.

  Used by `lake lint` to inject `linter.extra`/`linter.all` into every module
  of a target package (so transitively-imported first-party modules capture
  linter-tagged warnings), without touching dependencies.
  -/
  leanOptOverrides : Lean.NameMap Lean.LeanOptions := {}
  /--
  The miniumum OS version to target on MacOS.

  If a minimum is not set, linkers default the minimum to the host major version and
  will emit warnings if any lineed libraries (including system libraries) exceed the minium.
  Thus, the linker will complain when building on a system with an unset minimum and system
  libraries which require a higher minor version.

  ```
  ld64.lld: warning: /usr/lib/system/libsystem_kernel.dylib has version 13.5.0, which is newer than target minimum of 13.0.0
  ```

  To silence such warnings, Lake sets this far into the future by default (e.g., `99.0`).
  However, that itself can be wrong if a consumer of Lean library uses the minimum OS version
  to determine compatibility (e.g., Python does this). The far-flung version would then
  imply zero compatibility.

  In such cases, the desired deployment target can be manually specified . Depending on
  the desired scope, it can be set per-target, for all targets within a buld (with this),
  or across all builds with the environment variable `MACOSX_DEPLOYMENT_TARGET`.
  -/
  macosxDeploymentTarget? : Option String := none
  /--
  When searching for a cached build on a package's `downloadCacheService`, Lake first tries
  the package's head revision and then walks backwards through its Git history up to `maxRevs`,
  trying to fetch mappings.
  -/
  maxRevs : Nat := defaultMaxRevs

/--
Whether the build should show progress information.

`Verbosity.quiet` hides progress and, for a `noBuild`,
`Verbosity.verbose` shows progress.
-/
public def BuildConfig.showProgress (cfg : BuildConfig) : Bool :=
  (cfg.noBuild ∧ cfg.verbosity == .verbose) ∨ cfg.verbosity != .quiet

/-- Mutable reference of registered build jobs. -/
@[expose] -- for codegen
public def JobQueue := IO.Ref (Array OpaqueJob)

/-- Returns a new empty job queue. -/
@[inline] public def mkJobQueue : BaseIO JobQueue :=
  IO.mkRef #[]

public inductive WorkerPriority
| normal
| background
deriving BEq

public def WorkerPriority.underLoad (priority : WorkerPriority)
    (hardwareThreads otherWorkers : Nat) : WorkerPriority :=
  if hardwareThreads > 0 && 2 * otherWorkers ≥ hardwareThreads then priority else .normal

public structure ModulePriority where
  task : Task.Priority := Task.Priority.default
  worker : WorkerPriority := .normal

/-- Shared builds collect direct imports until the initial target fetch returns. -/
public inductive ModulePriorities
| collecting (edges : List (BuildKey × Array BuildKey))
| ready (priorities : Std.HashMap BuildKey ModulePriority)

public def ModulePriorities.record (self : ModulePriorities) (key : BuildKey)
    (imports : Array BuildKey) : ModulePriorities :=
  match self with
  | .collecting edges => .collecting ((key, imports) :: edges)
  | .ready _ => self

/-- Keep workers within `budget` edges of the longest import path at normal priority. -/
public def ModulePriorities.finish (self : ModulePriorities) (budget : Nat) : ModulePriorities := Id.run do
  let .collecting edges := self | return self
  let mut depths : Std.HashMap BuildKey Nat := {}
  let mut longest := 0
  -- Lake fetches imports first. Prepending each importer puts it before all its imports.
  for (key, imports) in edges do
    let depth := depths.getD key 0 + 1
    for dep in imports do
      depths := depths.insert dep (max depth (depths.getD dep 0))
      longest := max longest depth
  -- The reverse pass visits imports first. The two distances add up to the
  -- length of the longest path through each module.
  let mut heights : Std.HashMap BuildKey Nat := {}
  for (key, imports) in edges.reverse do
    let height := imports.foldl (init := 0) fun n dep => max n (heights.getD dep 0 + 1)
    heights := heights.insert key height
  -- Square roots give short chains finer priority differences. Dividing by
  -- longest + 1 reserves the highest pool priority for module continuations.
  let bands := Task.Priority.max - Task.Priority.default
  return .ready <| heights.map fun key height =>
    let depth := depths.getD key 0
    let task := Task.Priority.default + Nat.sqrt (depth * bands * bands / (longest + 1))
    let worker : WorkerPriority := if height + depth + budget < longest then .background else .normal
    {task, worker}

def ModulePriorities.get (self : ModulePriorities) (key : BuildKey) : ModulePriority :=
  match self with
  | .collecting _ => {}
  | .ready priorities => priorities.getD key {}

public def ModulePriorities.priority (self : ModulePriorities) (key : BuildKey) : Task.Priority :=
  (self.get key).task

public def ModulePriorities.workerPriority (self : ModulePriorities) (key : BuildKey) : WorkerPriority :=
  (self.get key).worker

/-- Start the selected module and publish its results before scheduling more setup work. -/
@[inline] public def ModulePriorities.continuationPriority (shared : Bool)
    (needsLeanIR := false) : Task.Priority :=
  if shared && !needsLeanIR then Task.Priority.max else Task.Priority.default

public structure SharedBuildSchedule where
  private mk ::
    private priorities : IO.Ref ModulePriorities
    private hardwareThreads : Nat
    private active : IO.Ref Nat

public def SharedBuildSchedule.create (hardwareThreads : Nat) : BaseIO SharedBuildSchedule := do
  return ⟨← IO.mkRef (ModulePriorities.collecting []), hardwareThreads, ← IO.mkRef 0⟩

public def SharedBuildSchedule.record (self : SharedBuildSchedule) (key : BuildKey)
    (imports : Array BuildKey) : BaseIO Unit :=
  self.priorities.modify (·.record key imports)

public def SharedBuildSchedule.finish (self : SharedBuildSchedule) : BaseIO Unit := do
  -- Ready jobs can still use the default priority while we compute the ranks.
  self.priorities.set ((← self.priorities.get).finish self.hardwareThreads)

public def SharedBuildSchedule.priority (self : SharedBuildSchedule) (key : BuildKey) : BaseIO Task.Priority :=
  (·.priority key) <$> self.priorities.get

public def withModuleWorker (schedule? : Option SharedBuildSchedule) (key : BuildKey)
    (leanArgs : Array String) (compile : Array String → LogIO α) : LogIO α := do
  let some schedule := schedule? | return ← compile leanArgs
  -- Count workers that start during discovery, even before any ranks are available.
  let others ← schedule.active.modifyGet fun n => (n, n + 1)
  try
    let priority := (← schedule.priorities.get).workerPriority key
    match priority.underLoad schedule.hardwareThreads others with
    | .normal => compile leanArgs
    | .background => compile (#["-j1"] ++ leanArgs)
  finally
    schedule.active.modify (· - 1)

/-- A Lake context with a build configuration and additional build data. -/
public structure BuildContext extends BuildConfig, Context where
  leanTrace : BuildTrace
  leanIncludeDirs : Array (Option (FilePath × BuildTrace))
  registeredJobs : JobQueue
  sharedSchedule? : Option SharedBuildSchedule := none
  /--
  Input-to-output(s) map for hashes of the tracked package's artifacts.
  If `none`, tracking outputs is disabled for this build.
  -/
  outputsRef? : Option CacheRef := none
  /--
  Cancellation token for the build. Once the token is set, job continuations
  (e.g., `Job.mapM` / `Job.bindM`) error instead of scheduling new work;
  already-running tasks complete normally. If `none`, cancellation is disabled.
   Only the build monitor should set this token: reporting assumes that a counted failure exists when the token is set.
  -/
  cancelTk? : Option IO.CancelToken := none

/-- A transformer to equip a monad with a `BuildContext`. -/
public abbrev BuildT := ReaderT BuildContext

/-- A monad equipped with a Lake build context. -/
public abbrev MonadBuild (m : Type → Type u) :=
  MonadReaderOf BuildContext m

public instance [Pure m] : MonadLift LakeM (BuildT m) where
  monadLift x := fun ctx => pure <| x.run ctx.toContext

@[inline] public def getBuildContext [MonadBuild m] : m BuildContext :=
  readThe BuildContext

@[inline] public def getLeanTrace [Functor m] [MonadBuild m] : m BuildTrace :=
  (·.leanTrace) <$> getBuildContext

@[inline] public def getBuildConfig [Functor m] [MonadBuild m] : m BuildConfig :=
  (·.toBuildConfig) <$> getBuildContext

@[inline, inherit_doc BuildConfig.oldMode]
public def getIsOldMode [Functor m] [MonadBuild m] : m Bool :=
  (·.oldMode) <$> getBuildConfig

@[inline, inherit_doc BuildConfig.trustHash]
public def getTrustHash [Functor m] [MonadBuild m] : m Bool :=
  (·.trustHash) <$> getBuildConfig

@[inline, inherit_doc BuildConfig.noBuild]
public def getNoBuild [Functor m] [MonadBuild m] : m Bool :=
  (·.noBuild) <$> getBuildConfig

@[inline, inherit_doc BuildConfig.verbosity]
public def getVerbosity [Functor m] [MonadBuild m] : m Verbosity :=
  (·.verbosity) <$> getBuildConfig

@[inline] public def getIsVerbose [Functor m] [MonadBuild m] : m Bool :=
  (· == .verbose) <$> getVerbosity

@[inline] public def getIsQuiet [Functor m] [MonadBuild m] : m Bool :=
  (· == .quiet) <$> getVerbosity

@[inline, inherit_doc BuildConfig.leanOptOverrides]
public def getLeanOptOverrides [Functor m] [MonadBuild m]
    : m (Lean.NameMap Lean.LeanOptions) :=
  (·.leanOptOverrides) <$> getBuildConfig

@[inline, inherit_doc BuildConfig.macosxDeploymentTarget?]
public def getMacOSXDeploymentTarget? [Functor m] [MonadBuild m] : m (Option String) :=
  (·.macosxDeploymentTarget?) <$> getBuildConfig

@[inline, inherit_doc BuildConfig.maxRevs]
public def getMaxRevs [Functor m] [MonadBuild m] : m Nat :=
  (·.maxRevs) <$> getBuildConfig
