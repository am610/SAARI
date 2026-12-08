import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6Rows

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4.Relation6Rows

open BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem row3 : (leftRow 3).reduce 89 = (rightRow 3).reduce 89 := by
  exact reduce_eq_of_packed 89 (leftRow 3) (rightRow 3) (constantRow carry 3) 1 1000000000000
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end SaariVerification.FiniteTriangleGoldenScaleReplay4.Relation6Rows
