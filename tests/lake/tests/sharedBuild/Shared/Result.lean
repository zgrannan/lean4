module

import Shared.Proof
import Shared.Commute

/-! Check both the direct and indirect paths to the first local proof. -/

public theorem sumsAgree : 20 + 22 = 22 + 20 := sum.trans swappedSum.symm
