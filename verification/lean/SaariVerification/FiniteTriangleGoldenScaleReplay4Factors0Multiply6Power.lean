import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply6

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply6Power : scalar leading0 ^ 2 = scalar factors0Multiply6Values := by
  calc
    _ = scalar leading0 ^ 1 * scalar leading0 ^ 1 := pow_add _ 1 1
    _ = scalar leading0 * scalar leading0 := congrArg₂ (· * ·) (pow_one (scalar leading0)) (pow_one (scalar leading0))
    _ = _ := factors0Multiply6

end SaariVerification.FiniteTriangleGoldenScaleReplay4
