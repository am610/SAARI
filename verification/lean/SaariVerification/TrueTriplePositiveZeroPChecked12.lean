import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTriplePositiveZeroPRows08
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open PositiveZeroP

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem positiveZeroP12_checked :
    (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 12 = positiveZeroP12 := by
  have hp := replay_next_positions_of_rows (initial.scalars rational) (initial.resonance rational)
    (initial.row rational) 7 _ row8 verifies7 verifies8
  change initial.replayInertia rational (7 + 5) = _
  rw [replayInertia_eq_short initial rational 7 row8 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 7) row8 7 = _
  rw [verifies7]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
