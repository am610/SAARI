import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply9

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply9Power : scalar leading0 ^ 7 = scalar factors0Multiply9Values := by
  calc
    _ = scalar leading0 ^ 3 * scalar leading0 ^ 4 := pow_add _ 3 4
    _ = scalar factors0Multiply7Values * scalar factors0Multiply8Values := congrArg₂ (· * ·) (factors0Multiply7Power) (factors0Multiply8Power)
    _ = _ := factors0Multiply9

end SaariVerification.FiniteTriangleGoldenScaleReplay4
