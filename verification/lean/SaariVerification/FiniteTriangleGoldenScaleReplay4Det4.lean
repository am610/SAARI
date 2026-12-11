import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors4
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det5

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det4 :
    (polynomialSylvesterMatrix (pair4.reduce 89) (pair5.reduce 89) 5 4).det =
      scalar determinant4 := by
  have hLead : (pair5.reduce 89).coeff 4 = scalar leading4 := by
    rw [pair5, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale4 ≠ 0 := by
    have h : (scalar scale4).coeff 2856 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair6.reduce 89)
    (quotient4.reduce 89) (scalar scale4) (scalar content4) (scalar determinant5)
    _ 5 3 4 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient4) 4).trans (by decide)
  · exact (reduce_natDegree_le 89 pair6).trans (by decide)
  · exact (reduce_natDegree_le 89 pair5).trans (by decide)
  · exact ha
  · exact relation4
  · exact det5
  · rw [hLead]
    exact factors4

end SaariVerification.FiniteTriangleGoldenScaleReplay4
