import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply4

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply4Power : scalar content0 ^ 4 = scalar factors0Multiply4Values := by
  calc
    _ = scalar content0 ^ 2 * scalar content0 ^ 2 := pow_add _ 2 2
    _ = scalar factors0Multiply3Values * scalar factors0Multiply3Values := congrArg₂ (· * ·) (factors0Multiply3Power) (factors0Multiply3Power)
    _ = _ := factors0Multiply4

end SaariVerification.FiniteTriangleGoldenScaleReplay4
