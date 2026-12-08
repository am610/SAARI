import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3Rows

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4.FourthRelation

open BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem row0 : (leftRow 0).reduce 89 = (rightRow 0).reduce 89 := by
  exact reduce_eq_of_packed 89 (leftRow 0) (rightRow 0) (constantRow carry 0) 1 1000000000000
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenScaleReplay4.FourthRelation
