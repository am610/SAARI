import SaariVerification.FiniteTriangleIndependentScaleReplay4Data7

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det8 :
    (polynomialSylvesterMatrix (pair8.reduce 113) (pair9.reduce 113) 1 0).det =
      scalar determinant8 := by
  have hDegree : (pair9.reduce 113).natDegree = 0 := by
    exact Nat.eq_zero_of_le_zero ((reduce_natDegree_le 113 pair9).trans (by decide))
  rw [polynomialSylvester_det_constant_right _ _ _ hDegree, pair9, reduce_blocks, reduce_rows_coeff]
  simp [scalar, determinant8, polynomialOfCoefficients]

end SaariVerification.FiniteTriangleIndependentScaleReplay4
