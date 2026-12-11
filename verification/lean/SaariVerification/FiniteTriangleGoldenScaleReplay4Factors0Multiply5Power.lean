import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply5

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0Multiply5Power : scalar content0 ^ 8 = scalar factors0Multiply5Values := by
  calc
    _ = scalar content0 ^ 4 * scalar content0 ^ 4 := pow_add _ 4 4
    _ = scalar factors0Multiply4Values * scalar factors0Multiply4Values := congrArg₂ (· * ·) (factors0Multiply4Power) (factors0Multiply4Power)
    _ = _ := factors0Multiply5

end SaariVerification.FiniteTriangleGoldenScaleReplay4
