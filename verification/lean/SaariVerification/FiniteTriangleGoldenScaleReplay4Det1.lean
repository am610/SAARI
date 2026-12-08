import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det2

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det1 :
    (polynomialSylvesterMatrix (pair1.reduce 89) (pair2.reduce 89) 8 7).det =
      scalar determinant1 := by
  have hLead : (pair2.reduce 89).coeff 7 = scalar leading1 := by
    rw [pair2, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale1 ≠ 0 := by
    have h : (scalar scale1).coeff 802 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair3.reduce 89)
    (quotient1.reduce 89) (scalar scale1) (scalar content1) (scalar determinant2)
    _ 8 6 7 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient1) 7).trans (by decide)
  · exact (reduce_natDegree_le 89 pair3).trans (by decide)
  · exact (reduce_natDegree_le 89 pair2).trans (by decide)
  · exact ha
  · exact relation1
  · exact det2
  · rw [hLead]
    exact factors1

end SaariVerification.FiniteTriangleGoldenScaleReplay4
