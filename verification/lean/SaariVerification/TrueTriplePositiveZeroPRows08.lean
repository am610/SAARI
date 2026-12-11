import SaariVerification.TrueTriplePositiveZeroPRows08Check00
import SaariVerification.TrueTriplePositiveZeroPRows08Check01
import SaariVerification.TrueTriplePositiveZeroPRows08Check02
import SaariVerification.TrueTriplePositiveZeroPRows08Check03
import SaariVerification.TrueTriplePositiveZeroPRows08Check04
import SaariVerification.TrueTriplePositiveZeroPRows08Check05
import SaariVerification.TrueTriplePositiveZeroPRows08Check06
import SaariVerification.TrueTriplePositiveZeroPRows08Check07
import SaariVerification.TrueTriplePositiveZeroPRows08Check08
import SaariVerification.TrueTriplePositiveZeroPRows08Check09
import SaariVerification.TrueTriplePositiveZeroPRows08Check10
import SaariVerification.TrueTriplePositiveZeroPRows08Check11
import SaariVerification.TrueTriplePositiveZeroPRows08Check12
import SaariVerification.TrueTriplePositiveZeroPRows08Check13
import SaariVerification.TrueTriplePositiveZeroPRows08Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies8 : calculation 8 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8] := by
  rw [calculation, replay, ← calculation, verifies7]
  have hPos : (position8).positions = row8.positions :=
    Prod.ext (Prod.ext position8x0 (Prod.ext position8x1 position8x2))
      (Prod.ext (Prod.ext position8y0 (Prod.ext position8y1 position8y2))
        (Prod.ext position8p position8q))
  have hRow : completed8 = row8 := Row.eq_of_positions_and_cubes _ _ completed8positions
    (Prod.ext completed8innerCube0 (Prod.ext completed8innerCube1 completed8innerCube2))
    (Prod.ext completed8outerCube0 (Prod.ext completed8outerCube1 completed8outerCube2))
  change prior8.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior8) 7).rowAt (7 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row8) _ _ prior8 _ (by decide) hPos]
  change (prior8).push completed8 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
