import SaariVerification.TrueTriplePositiveZeroQRows11Check00
import SaariVerification.TrueTriplePositiveZeroQRows11Check01
import SaariVerification.TrueTriplePositiveZeroQRows11Check02
import SaariVerification.TrueTriplePositiveZeroQRows11Check03
import SaariVerification.TrueTriplePositiveZeroQRows11Check04
import SaariVerification.TrueTriplePositiveZeroQRows11Check05
import SaariVerification.TrueTriplePositiveZeroQRows11Check06
import SaariVerification.TrueTriplePositiveZeroQRows11Check07

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifiesPositions11 :
    ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows (calculation 10)) 10).rowAt 11).positions = row11.positions := by
  rw [verifies10]
  exact
    Prod.ext (Prod.ext position11x0 (Prod.ext position11x1 position11x2))
      (Prod.ext (Prod.ext position11y0 (Prod.ext position11y1 position11y2))
        (Prod.ext position11p position11q))


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
