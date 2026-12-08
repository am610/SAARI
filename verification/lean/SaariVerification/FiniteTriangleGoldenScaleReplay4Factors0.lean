import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0Multiply12

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem factors0 :
    scalar scale0 ^ 8 * scalar determinant0 =
      scalar content0 ^ 8 *
        ((-1 : Residue[X]) ^ 98 * scalar determinant1) * scalar leading0 ^ 7 := by
  have hSign : (-1 : Residue[X]) ^ 98 = 1 := by norm_num
  rw [hSign, one_mul, factors0Multiply2Power, factors0Multiply5Power, factors0Multiply9Power, factors0Multiply10, factors0Multiply11, factors0Multiply12]

end SaariVerification.FiniteTriangleGoldenScaleReplay4
