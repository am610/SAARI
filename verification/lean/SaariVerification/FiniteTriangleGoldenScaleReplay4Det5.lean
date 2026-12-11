import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors5
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det6

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det5 :
    (polynomialSylvesterMatrix (pair5.reduce 89) (pair6.reduce 89) 4 3).det =
      scalar determinant5 := by
  have hLead : (pair6.reduce 89).coeff 3 = scalar leading5 := by
    rw [pair6, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale5 ≠ 0 := by
    have h : (scalar scale5).coeff 3402 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair7.reduce 89)
    (quotient5.reduce 89) (scalar scale5) (scalar content5) (scalar determinant6)
    _ 4 2 3 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient5) 3).trans (by decide)
  · exact (reduce_natDegree_le 89 pair7).trans (by decide)
  · exact (reduce_natDegree_le 89 pair6).trans (by decide)
  · exact ha
  · exact relation5
  · exact det6
  · rw [hLead]
    exact factors5

end SaariVerification.FiniteTriangleGoldenScaleReplay4
