import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det3

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det2 :
    (polynomialSylvesterMatrix (pair2.reduce 89) (pair3.reduce 89) 7 6).det =
      scalar determinant2 := by
  have hLead : (pair3.reduce 89).coeff 6 = scalar leading2 := by
    rw [pair3, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale2 ≠ 0 := by
    have h : (scalar scale2).coeff 1540 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair4.reduce 89)
    (quotient2.reduce 89) (scalar scale2) (scalar content2) (scalar determinant3)
    _ 7 5 6 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient2) 6).trans (by decide)
  · exact (reduce_natDegree_le 89 pair4).trans (by decide)
  · exact (reduce_natDegree_le 89 pair3).trans (by decide)
  · exact ha
  · exact relation2
  · exact det3
  · rw [hLead]
    exact factors2

end SaariVerification.FiniteTriangleGoldenScaleReplay4
