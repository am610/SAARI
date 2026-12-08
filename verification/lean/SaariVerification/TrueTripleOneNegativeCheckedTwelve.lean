import SaariVerification.TrueTripleShortInertia
import SaariVerification.TrueTripleOneNegativeRows08Check05
import SaariVerification.TrueTripleOneNegativeRows08Check12
import SaariVerification.TrueTripleOneNegativeRows08Check13
import SaariVerification.TrueTripleSymbolicRowsData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

open OneNegative

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem oneNegativeTwelve_checked : inertia ![1, 1, -1] 12 = oneNegative12 := by
  have hPos : position8.positions = row8.positions :=
    Prod.ext (Prod.ext position8x0 (Prod.ext position8x1 position8x2))
      (Prod.ext (Prod.ext position8y0 (Prod.ext position8y1 position8y2)) (Prod.ext position8p position8q))
  have hp : ((stepPositionsWith (initial.scalars rational) (initial.resonance rational)
      (ofRows (calculation 7)) 7).rowAt 8).positions = row8.positions := by
    rw [verifies7]
    exact hPos
  change initial.replayInertia rational (7 + 5) = _
  rw [replayInertia_eq_short initial rational 7 row8 hp]
  change shortInertia (initial.scalars rational) (initial.resonance rational) (calculation 7) row8 7 = _
  rw [verifies7]
  decide +kernel

end SaariVerification.TrueTripleCoefficientTable.Symbolic
