import Lake
/-! Build modules with the same plugin and diagnostic options as PCG CI. -/

open Lake DSL

require lint from "plugin"

package sharedBuild where
  plugins := if (get_config? ci).isSome then #[`@lint/CheckVariables:shared] else #[]
  moreLeanArgs := #["-Elinter.unusedSimpArgs", "-Elinter.unnecessarySimpa"]

lean_lib Shared
