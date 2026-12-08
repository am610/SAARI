import SaariVerification.TrueTriplePositiveZeroQRows10Check00
import SaariVerification.TrueTriplePositiveZeroQRows10Check01
import SaariVerification.TrueTriplePositiveZeroQRows10Check02
import SaariVerification.TrueTriplePositiveZeroQRows10Check03
import SaariVerification.TrueTriplePositiveZeroQRows10Check04
import SaariVerification.TrueTriplePositiveZeroQRows10Check05
import SaariVerification.TrueTriplePositiveZeroQRows10Check06
import SaariVerification.TrueTriplePositiveZeroQRows10Check07
import SaariVerification.TrueTriplePositiveZeroQRows10Check08
import SaariVerification.TrueTriplePositiveZeroQRows10Check09
import SaariVerification.TrueTriplePositiveZeroQRows10Check10
import SaariVerification.TrueTriplePositiveZeroQRows10Check11
import SaariVerification.TrueTriplePositiveZeroQRows10Check12
import SaariVerification.TrueTriplePositiveZeroQRows10Check13
import SaariVerification.TrueTriplePositiveZeroQRows10Check14

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem verifies10 : calculation 10 = #[row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10] := by
  rw [calculation, replay, ← calculation, verifies9]
  have hPos : (position10).positions = row10.positions :=
    Prod.ext (Prod.ext position10x0 (Prod.ext position10x1 position10x2))
      (Prod.ext (Prod.ext position10y0 (Prod.ext position10y1 position10y2))
        (Prod.ext position10p position10q))
  have hRow : completed10 = row10 := Row.eq_of_positions_and_cubes _ _ completed10positions
    (Prod.ext completed10innerCube0 (Prod.ext completed10innerCube1 completed10innerCube2))
    (Prod.ext completed10outerCube0 (Prod.ext completed10outerCube1 completed10outerCube2))
  change prior10.push ((stepWith (initial.scalars rational) (initial.resonance rational)
    (ofRows prior10) 9).rowAt (9 + 1)) = _
  rw [rowAt_stepWith_of_positions (r := row10) _ _ prior10 _ (by decide) hPos]
  change (prior10).push completed10 = _
  rw [hRow]
  rfl


end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroQ
