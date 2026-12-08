import SaariVerification.TrueTriplePositiveZeroPInertia18

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open PositiveZeroP

theorem positiveZeroP18_checked :
    (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 18 = positiveZeroP18 := by
  change initial.replayInertia rational (13 + 5) = _
  rw [replayInertia_eq_short initial rational 13 row14 verifiesPositions14]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 13) row14 13 = _
  rw [verifies13]
  exact shortInertia18_checked

end SaariVerification.TrueTripleCoefficientTable.Symbolic
