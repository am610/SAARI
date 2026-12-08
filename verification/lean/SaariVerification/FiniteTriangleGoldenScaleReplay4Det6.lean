import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors6
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det7

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det6 :
    (polynomialSylvesterMatrix (pair6.reduce 89) (pair7.reduce 89) 3 2).det =
      scalar determinant6 := by
  have hLead : (pair7.reduce 89).coeff 2 = scalar leading6 := by
    rw [pair7, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale6 ≠ 0 := by
    have h : (scalar scale6).coeff 3920 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair8.reduce 89)
    (quotient6.reduce 89) (scalar scale6) (scalar content6) (scalar determinant7)
    _ 3 1 2 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient6) 2).trans (by decide)
  · exact (reduce_natDegree_le 89 pair8).trans (by decide)
  · exact (reduce_natDegree_le 89 pair7).trans (by decide)
  · exact ha
  · exact relation6
  · exact det7
  · rw [hLead]
    exact factors6

end SaariVerification.FiniteTriangleGoldenScaleReplay4
