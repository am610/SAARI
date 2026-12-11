import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTriplePositiveZeroQRows11
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open PositiveZeroQ

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem positiveZeroQ15_checked :
    (zeroSecondSeed ![1, 1, 1]).replayInertia rational 15 = positiveZeroQ15 := by
  have hp := verifiesPositions11
  change initial.replayInertia rational (10 + 5) = _
  rw [replayInertia_eq_short initial rational 10 row11 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 10) row11 10 = _
  rw [verifies10]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
