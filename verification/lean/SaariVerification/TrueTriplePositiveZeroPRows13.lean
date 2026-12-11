import SaariVerification.TrueTriplePositiveZeroPRows13Check00
import SaariVerification.TrueTriplePositiveZeroPRows13Check01
import SaariVerification.TrueTriplePositiveZeroPRows13Check02
import SaariVerification.TrueTriplePositiveZeroPRows13Check03
import SaariVerification.TrueTriplePositiveZeroPRows13Check04
import SaariVerification.TrueTriplePositiveZeroPRows13Check05
import SaariVerification.TrueTriplePositiveZeroPRows13Check06
import SaariVerification.TrueTriplePositiveZeroPRows13Check07
import SaariVerification.TrueTriplePositiveZeroPRows13Check08
import SaariVerification.TrueTriplePositiveZeroPRows13Check09
import SaariVerification.TrueTriplePositiveZeroPRows13Check10
import SaariVerification.TrueTriplePositiveZeroPRows13Check11
import SaariVerification.TrueTriplePositiveZeroPRows13Check12
import SaariVerification.TrueTriplePositiveZeroPRows13Check13
import SaariVerification.TrueTriplePositiveZeroPRows13Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies13 : calculation 13 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13] := by
  rw [calculation, replay, ← calculation, verifies12]
  have hPos : (position13).positions = row13.positions :=
    Prod.ext (Prod.ext position13x0 (Prod.ext position13x1 position13x2))
      (Prod.ext (Prod.ext position13y0 (Prod.ext position13y1 position13y2))
        (Prod.ext position13p position13q))
  have hRow : completed13 = row13 := Row.eq_of_positions_and_cubes _ _ completed13positions
    (Prod.ext completed13innerCube0 (Prod.ext completed13innerCube1 completed13innerCube2))
    (Prod.ext completed13outerCube0 (Prod.ext completed13outerCube1 completed13outerCube2))
  change prior13.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior13) 12).rowAt (12 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row13) _ _ prior13 _ (by decide) hPos]
  change (prior13).push completed13 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
