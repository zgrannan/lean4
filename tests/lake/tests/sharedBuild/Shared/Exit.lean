module
/-! The worker exits before Lean can report a diagnostic. -/

#eval (IO.Process.exit 3 : IO Unit)
