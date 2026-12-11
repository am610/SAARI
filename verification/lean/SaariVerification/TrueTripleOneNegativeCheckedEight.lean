import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTripleOneNegativeRows03
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open OneNegative

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem oneNegativeEight_checked : inertia ![1, 1, -1] 8 = rational (6 / 7) * p * q - rational (2 / 105) * root * x := by
  change initial.replayInertia rational (3 + 5) = _
  have hp := replay_next_positions_of_rows (initial.scalars rational) (initial.resonance rational)
    (initial.row rational) 3 #[row0, row1, row2, row3] row4 verifies3 verifies4
  rw [replayInertia_eq_short initial rational 3 row4 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 3) row4 3 = _
  rw [verifies3]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
