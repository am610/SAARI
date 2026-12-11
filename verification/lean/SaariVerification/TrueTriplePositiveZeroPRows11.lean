import SaariVerification.TrueTriplePositiveZeroPRows11Check00
import SaariVerification.TrueTriplePositiveZeroPRows11Check01
import SaariVerification.TrueTriplePositiveZeroPRows11Check02
import SaariVerification.TrueTriplePositiveZeroPRows11Check03
import SaariVerification.TrueTriplePositiveZeroPRows11Check04
import SaariVerification.TrueTriplePositiveZeroPRows11Check05
import SaariVerification.TrueTriplePositiveZeroPRows11Check06
import SaariVerification.TrueTriplePositiveZeroPRows11Check07
import SaariVerification.TrueTriplePositiveZeroPRows11Check08
import SaariVerification.TrueTriplePositiveZeroPRows11Check09
import SaariVerification.TrueTriplePositiveZeroPRows11Check10
import SaariVerification.TrueTriplePositiveZeroPRows11Check11
import SaariVerification.TrueTriplePositiveZeroPRows11Check12
import SaariVerification.TrueTriplePositiveZeroPRows11Check13
import SaariVerification.TrueTriplePositiveZeroPRows11Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies11 : calculation 11 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11] := by
  rw [calculation, replay, ← calculation, verifies10]
  have hPos : (position11).positions = row11.positions :=
    Prod.ext (Prod.ext position11x0 (Prod.ext position11x1 position11x2))
      (Prod.ext (Prod.ext position11y0 (Prod.ext position11y1 position11y2))
        (Prod.ext position11p position11q))
  have hRow : completed11 = row11 := Row.eq_of_positions_and_cubes _ _ completed11positions
    (Prod.ext completed11innerCube0 (Prod.ext completed11innerCube1 completed11innerCube2))
    (Prod.ext completed11outerCube0 (Prod.ext completed11outerCube1 completed11outerCube2))
  change prior11.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior11) 10).rowAt (10 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row11) _ _ prior11 _ (by decide) hPos]
  change (prior11).push completed11 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
