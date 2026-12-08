import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply2

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply2Power : scalar scale0 ^ 8 = scalar factors0Multiply2Values := by
  calc
    _ = scalar scale0 ^ 4 * scalar scale0 ^ 4 := pow_add _ 4 4
    _ = scalar factors0Multiply1Values * scalar factors0Multiply1Values := congrArg₂ (· * ·) (factors0Multiply1Power) (factors0Multiply1Power)
    _ = _ := factors0Multiply2

end SaariVerification.FiniteTriangleGoldenScaleReplay4
