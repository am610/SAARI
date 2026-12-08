import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTripleOneNegativeRows06
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open OneNegative

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem oneNegativeTen_checked : inertia ![1, 1, -1] 10 = oneNegative10 := by
  change initial.replayInertia rational (5 + 5) = _
  have hp := replay_next_positions_of_rows (initial.scalars rational) (initial.resonance rational)
    (initial.row rational) 5 #[row0, row1, row2, row3, row4, row5] row6 verifies5 verifies6
  rw [replayInertia_eq_short initial rational 5 row6 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 5) row6 5 = _
  rw [verifies5]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
