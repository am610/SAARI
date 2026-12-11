import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply3

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply3Power : scalar content0 ^ 2 = scalar factors0Multiply3Values := by
  calc
    _ = scalar content0 ^ 1 * scalar content0 ^ 1 := pow_add _ 1 1
    _ = scalar content0 * scalar content0 := congrArg₂ (· * ·) (pow_one (scalar content0)) (pow_one (scalar content0))
    _ = _ := factors0Multiply3

end SaariVerification.FiniteTriangleGoldenScaleReplay4
