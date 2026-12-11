import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTripleOneNegativeRows07
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open OneNegative

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem oneNegativeEleven_checked : inertia ![1, 1, -1] 11 = rational (8 / 825) * root * spin * y := by
  change initial.replayInertia rational (6 + 5) = _
  have hp := replay_next_positions_of_rows (initial.scalars rational) (initial.resonance rational)
    (initial.row rational) 6 #[row0, row1, row2, row3, row4, row5, row6] row7 verifies6 verifies7
  rw [replayInertia_eq_short initial rational 6 row7 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 6) row7 6 = _
  rw [verifies6]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
