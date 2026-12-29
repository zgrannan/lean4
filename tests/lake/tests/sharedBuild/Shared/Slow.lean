module
/-! Keep two compiler processes alive until the test interrupts the build. -/

#eval show IO Unit from do
  IO.FS.writeFile s!"{← IO.Process.getPID}.worker" "ready"
  IO.sleep 60000
