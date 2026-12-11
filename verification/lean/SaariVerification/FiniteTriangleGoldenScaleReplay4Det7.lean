import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation7
import SaariVerification.FiniteTriangleGoldenScaleReplay4Factors7
import SaariVerification.FiniteTriangleGoldenScaleReplay4Det8

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem det7 :
    (polynomialSylvesterMatrix (pair7.reduce 89) (pair8.reduce 89) 2 1).det =
      scalar determinant7 := by
  have hLead : (pair8.reduce 89).coeff 1 = scalar leading7 := by
    rw [pair8, reduce_blocks, reduce_rows_coeff]
    rfl
  have ha : scalar scale7 ≠ 0 := by
    have h : (scalar scale7).coeff 4314 ≠ 0 := by
      rw [scalar, coeff_map, coeff_polynomialOfCoefficients]
      decide +kernel
    exact fun he => h (by rw [he, coeff_zero])
  apply polynomialSylvester_det_of_pseudo_remainder_step _ _ (pair9.reduce 89)
    (quotient7.reduce 89) (scalar scale7) (scalar content7) (scalar determinant8)
    _ 2 0 1 (by decide) (by decide)
  · exact (Nat.add_le_add_right (reduce_natDegree_le 89 quotient7) 1).trans (by decide)
  · exact (reduce_natDegree_le 89 pair9).trans (by decide)
  · exact (reduce_natDegree_le 89 pair8).trans (by decide)
  · exact ha
  · exact relation7
  · exact det8
  · rw [hLead]
    exact factors7

end SaariVerification.FiniteTriangleGoldenScaleReplay4
