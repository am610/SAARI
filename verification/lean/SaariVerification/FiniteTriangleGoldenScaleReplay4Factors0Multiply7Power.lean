import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply7

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply7Power : scalar leading0 ^ 3 = scalar factors0Multiply7Values := by
  calc
    _ = scalar leading0 ^ 1 * scalar leading0 ^ 2 := pow_add _ 1 2
    _ = scalar leading0 * scalar factors0Multiply6Values := congrArg₂ (· * ·) (pow_one (scalar leading0)) (factors0Multiply6Power)
    _ = _ := factors0Multiply7

end SaariVerification.FiniteTriangleGoldenScaleReplay4
