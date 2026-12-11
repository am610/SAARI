import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply8

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply8Power : scalar leading0 ^ 4 = scalar factors0Multiply8Values := by
  calc
    _ = scalar leading0 ^ 2 * scalar leading0 ^ 2 := pow_add _ 2 2
    _ = scalar factors0Multiply6Values * scalar factors0Multiply6Values := congrArg₂ (· * ·) (factors0Multiply6Power) (factors0Multiply6Power)
    _ = _ := factors0Multiply8

end SaariVerification.FiniteTriangleGoldenScaleReplay4
