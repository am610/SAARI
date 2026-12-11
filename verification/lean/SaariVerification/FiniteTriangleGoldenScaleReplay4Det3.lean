import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det4

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det3 :
    (polynomialSylvesterMatrix (pair3.reduce 89) (pair4.reduce 89) 6 5).det =
      scalar determinant3 := by
  have hLead : (pair4.reduce 89).coeff 5 = scalar leading3 := by
    rw [pair4, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale3 ≠ 0 := by
    have h : (scalar scale3).coeff 2164 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair5.reduce 89)
    (quotient3.reduce 89) (scalar scale3) (scalar content3) (scalar determinant4)
    _ 6 4 5 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient3) 5).trans (by decide)
  · exact (reduce_natDegree_le 89 pair5).trans (by decide)
  · exact (reduce_natDegree_le 89 pair4).trans (by decide)
  · exact ha
  · exact relation3
  · exact det4
  · rw [hLead]
    exact factors3

end SaariVerification.FiniteTriangleGoldenScaleReplay4
