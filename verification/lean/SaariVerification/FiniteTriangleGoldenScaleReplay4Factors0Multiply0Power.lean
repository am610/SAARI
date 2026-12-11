import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply0

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply0Power : scalar scale0 ^ 2 = scalar factors0Multiply0Values := by
  calc
    _ = scalar scale0 ^ 1 * scalar scale0 ^ 1 := pow_add _ 1 1
    _ = scalar scale0 * scalar scale0 := congrArg₂ (· * ·) (pow_one (scalar scale0)) (pow_one (scalar scale0))
    _ = _ := factors0Multiply0

end SaariVerification.FiniteTriangleGoldenScaleReplay4
