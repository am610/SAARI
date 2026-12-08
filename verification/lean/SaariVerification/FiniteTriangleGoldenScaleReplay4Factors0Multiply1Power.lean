import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply1

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply1Power : scalar scale0 ^ 4 = scalar factors0Multiply1Values := by
  calc
    _ = scalar scale0 ^ 2 * scalar scale0 ^ 2 := pow_add _ 2 2
    _ = scalar factors0Multiply0Values * scalar factors0Multiply0Values := congrArg₂ (· * ·) (factors0Multiply0Power) (factors0Multiply0Power)
    _ = _ := factors0Multiply1

end SaariVerification.FiniteTriangleGoldenScaleReplay4
