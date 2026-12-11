import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det1

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det0 :
    (polynomialSylvesterMatrix (pair0.reduce 89) (pair1.reduce 89) 14 8).det =
      scalar determinant0 := by
  have hLead : (pair1.reduce 89).coeff 8 = scalar leading0 := by
    rw [pair1, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale0 ≠ 0 := by
    have h : (scalar scale0).coeff 840 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair2.reduce 89)
    (quotient0.reduce 89) (scalar scale0) (scalar content0) (scalar determinant1)
    _ 14 7 8 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient0) 8).trans (by decide)
  · exact (reduce_natDegree_le 89 pair2).trans (by decide)
  · exact (reduce_natDegree_le 89 pair1).trans (by decide)
  · exact ha
  · exact relation0
  · exact det1
  · rw [hLead]
    exact factors0

end SaariVerification.FiniteTriangleGoldenScaleReplay4
