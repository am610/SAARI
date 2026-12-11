import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Rows

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4.FourthRelation

open BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem row5 : (leftRow 5).reduce 89 = (rightRow 5).reduce 89 := by
  exact reduce_eq_of_packed 89 (leftRow 5) (rightRow 5) (constantRow carry 5) 1 1000000000000
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenScaleReplay4.FourthRelation
