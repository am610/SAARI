import SaariVerification.TrueTriplePositiveZeroPRows14Check00
import SaariVerification.TrueTriplePositiveZeroPRows14Check01
import SaariVerification.TrueTriplePositiveZeroPRows14Check02
import SaariVerification.TrueTriplePositiveZeroPRows14Check03
import SaariVerification.TrueTriplePositiveZeroPRows14Check04
import SaariVerification.TrueTriplePositiveZeroPRows14Check05
import SaariVerification.TrueTriplePositiveZeroPRows14Check06
import SaariVerification.TrueTriplePositiveZeroPRows14Check07

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifiesPositions14 :
    ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows (calculation 13)) 13).rowAt 14).positions = row14.positions := by
  rw [verifies13]
  exact
    Prod.ext (Prod.ext position14x0 (Prod.ext position14x1 position14x2))
      (Prod.ext (Prod.ext position14y0 (Prod.ext position14y1 position14y2))
        (Prod.ext position14p position14q))


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
