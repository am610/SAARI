import SaariVerification.TrueTriplePositiveZeroPRows12Check00
import SaariVerification.TrueTriplePositiveZeroPRows12Check01
import SaariVerification.TrueTriplePositiveZeroPRows12Check02
import SaariVerification.TrueTriplePositiveZeroPRows12Check03
import SaariVerification.TrueTriplePositiveZeroPRows12Check04
import SaariVerification.TrueTriplePositiveZeroPRows12Check05
import SaariVerification.TrueTriplePositiveZeroPRows12Check06
import SaariVerification.TrueTriplePositiveZeroPRows12Check07
import SaariVerification.TrueTriplePositiveZeroPRows12Check08
import SaariVerification.TrueTriplePositiveZeroPRows12Check09
import SaariVerification.TrueTriplePositiveZeroPRows12Check10
import SaariVerification.TrueTriplePositiveZeroPRows12Check11
import SaariVerification.TrueTriplePositiveZeroPRows12Check12
import SaariVerification.TrueTriplePositiveZeroPRows12Check13
import SaariVerification.TrueTriplePositiveZeroPRows12Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies12 : calculation 12 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12] := by
  rw [calculation, replay, ← calculation, verifies11]
  have hPos : (position12).positions = row12.positions :=
    Prod.ext (Prod.ext position12x0 (Prod.ext position12x1 position12x2))
      (Prod.ext (Prod.ext position12y0 (Prod.ext position12y1 position12y2))
        (Prod.ext position12p position12q))
  have hRow : completed12 = row12 := Row.eq_of_positions_and_cubes _ _ completed12positions
    (Prod.ext completed12innerCube0 (Prod.ext completed12innerCube1 completed12innerCube2))
    (Prod.ext completed12outerCube0 (Prod.ext completed12outerCube1 completed12outerCube2))
  change prior12.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior12) 11).rowAt (11 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row12) _ _ prior12 _ (by decide) hPos]
  change (prior12).push completed12 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
