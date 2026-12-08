import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTriplePositiveZeroPRows11
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open PositiveZeroP

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem positiveZeroP15_checked :
    (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 15 = positiveZeroP15 := by
  have hp := replay_next_positions_of_rows (initial.scalars rational) (initial.resonance rational)
    (initial.row rational) 10 _ row11 verifies10 verifies11
  change initial.replayInertia rational (10 + 5) = _
  rw [replayInertia_eq_short initial rational 10 row11 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 10) row11 10 = _
  rw [verifies10]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
