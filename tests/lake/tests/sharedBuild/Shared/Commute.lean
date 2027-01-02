module

import Shared.Proof

/-! This intermediate module becomes ready when the first local proof finishes. -/

public theorem swappedSum : 22 + 20 = 42 := (Nat.add_comm 22 20).trans sum
