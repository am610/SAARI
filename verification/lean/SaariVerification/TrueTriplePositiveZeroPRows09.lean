import SaariVerification.TrueTriplePositiveZeroPRows09Check00
import SaariVerification.TrueTriplePositiveZeroPRows09Check01
import SaariVerification.TrueTriplePositiveZeroPRows09Check02
import SaariVerification.TrueTriplePositiveZeroPRows09Check03
import SaariVerification.TrueTriplePositiveZeroPRows09Check04
import SaariVerification.TrueTriplePositiveZeroPRows09Check05
import SaariVerification.TrueTriplePositiveZeroPRows09Check06
import SaariVerification.TrueTriplePositiveZeroPRows09Check07
import SaariVerification.TrueTriplePositiveZeroPRows09Check08
import SaariVerification.TrueTriplePositiveZeroPRows09Check09
import SaariVerification.TrueTriplePositiveZeroPRows09Check10
import SaariVerification.TrueTriplePositiveZeroPRows09Check11
import SaariVerification.TrueTriplePositiveZeroPRows09Check12
import SaariVerification.TrueTriplePositiveZeroPRows09Check13
import SaariVerification.TrueTriplePositiveZeroPRows09Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies9 : calculation 9 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9] := by
  rw [calculation, replay, ← calculation, verifies8]
  have hPos : (position9).positions = row9.positions :=
    Prod.ext (Prod.ext position9x0 (Prod.ext position9x1 position9x2))
      (Prod.ext (Prod.ext position9y0 (Prod.ext position9y1 position9y2))
        (Prod.ext position9p position9q))
  have hRow : completed9 = row9 := Row.eq_of_positions_and_cubes _ _ completed9positions
    (Prod.ext completed9innerCube0 (Prod.ext completed9innerCube1 completed9innerCube2))
    (Prod.ext completed9outerCube0 (Prod.ext completed9outerCube1 completed9outerCube2))
  change prior9.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior9) 8).rowAt (8 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row9) _ _ prior9 _ (by decide) hPos]
  change (prior9).push completed9 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
