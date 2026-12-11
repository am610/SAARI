import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation0Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation1Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation2Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation3Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation4Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation5Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation6Evaluated
import SaariVerification.FiniteTriangleIndependentScaleReplay4Relation7Evaluated

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem scaled_step0 :
    scalar scale0 ^ 8 *
        (polynomialSylvesterMatrix (pair0.reduce 113) (pair1.reduce 113) 14 8).det =
      scalar content0 ^ 8 *
        (polynomialSylvesterMatrix (pair1.reduce 113) (pair2.reduce 113) 8 7).det *
        scalar leading0 ^ 7 := by
  have hLeading : (pair1.reduce 113).coeff 8 = scalar leading0 := by
    rw [pair1, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair0.reduce 113) (pair1.reduce 113)
    (pair2.reduce 113) (quotient0.reduce 113) (scalar scale0) (scalar content0)
    14 7 8 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient0) 8).trans (by decide))
    ((reduce_natDegree_le 113 pair2).trans (by decide))
    ((reduce_natDegree_le 113 pair1).trans (by decide)) relation0_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step1 :
    scalar scale1 ^ 7 *
        (polynomialSylvesterMatrix (pair1.reduce 113) (pair2.reduce 113) 8 7).det =
      scalar content1 ^ 7 *
        (polynomialSylvesterMatrix (pair2.reduce 113) (pair3.reduce 113) 7 6).det *
        scalar leading1 ^ 2 := by
  have hLeading : (pair2.reduce 113).coeff 7 = scalar leading1 := by
    rw [pair2, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair1.reduce 113) (pair2.reduce 113)
    (pair3.reduce 113) (quotient1.reduce 113) (scalar scale1) (scalar content1)
    8 6 7 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient1) 7).trans (by decide))
    ((reduce_natDegree_le 113 pair3).trans (by decide))
    ((reduce_natDegree_le 113 pair2).trans (by decide)) relation1_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step2 :
    scalar scale2 ^ 6 *
        (polynomialSylvesterMatrix (pair2.reduce 113) (pair3.reduce 113) 7 6).det =
      scalar content2 ^ 6 *
        (polynomialSylvesterMatrix (pair3.reduce 113) (pair4.reduce 113) 6 5).det *
        scalar leading2 ^ 2 := by
  have hLeading : (pair3.reduce 113).coeff 6 = scalar leading2 := by
    rw [pair3, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair2.reduce 113) (pair3.reduce 113)
    (pair4.reduce 113) (quotient2.reduce 113) (scalar scale2) (scalar content2)
    7 5 6 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient2) 6).trans (by decide))
    ((reduce_natDegree_le 113 pair4).trans (by decide))
    ((reduce_natDegree_le 113 pair3).trans (by decide)) relation2_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step3 :
    scalar scale3 ^ 5 *
        (polynomialSylvesterMatrix (pair3.reduce 113) (pair4.reduce 113) 6 5).det =
      scalar content3 ^ 5 *
        (polynomialSylvesterMatrix (pair4.reduce 113) (pair5.reduce 113) 5 4).det *
        scalar leading3 ^ 2 := by
  have hLeading : (pair4.reduce 113).coeff 5 = scalar leading3 := by
    rw [pair4, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair3.reduce 113) (pair4.reduce 113)
    (pair5.reduce 113) (quotient3.reduce 113) (scalar scale3) (scalar content3)
    6 4 5 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient3) 5).trans (by decide))
    ((reduce_natDegree_le 113 pair5).trans (by decide))
    ((reduce_natDegree_le 113 pair4).trans (by decide)) relation3_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step4 :
    scalar scale4 ^ 4 *
        (polynomialSylvesterMatrix (pair4.reduce 113) (pair5.reduce 113) 5 4).det =
      scalar content4 ^ 4 *
        (polynomialSylvesterMatrix (pair5.reduce 113) (pair6.reduce 113) 4 3).det *
        scalar leading4 ^ 2 := by
  have hLeading : (pair5.reduce 113).coeff 4 = scalar leading4 := by
    rw [pair5, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair4.reduce 113) (pair5.reduce 113)
    (pair6.reduce 113) (quotient4.reduce 113) (scalar scale4) (scalar content4)
    5 3 4 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient4) 4).trans (by decide))
    ((reduce_natDegree_le 113 pair6).trans (by decide))
    ((reduce_natDegree_le 113 pair5).trans (by decide)) relation4_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step5 :
    scalar scale5 ^ 3 *
        (polynomialSylvesterMatrix (pair5.reduce 113) (pair6.reduce 113) 4 3).det =
      scalar content5 ^ 3 *
        (polynomialSylvesterMatrix (pair6.reduce 113) (pair7.reduce 113) 3 2).det *
        scalar leading5 ^ 2 := by
  have hLeading : (pair6.reduce 113).coeff 3 = scalar leading5 := by
    rw [pair6, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair5.reduce 113) (pair6.reduce 113)
    (pair7.reduce 113) (quotient5.reduce 113) (scalar scale5) (scalar content5)
    4 2 3 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient5) 3).trans (by decide))
    ((reduce_natDegree_le 113 pair7).trans (by decide))
    ((reduce_natDegree_le 113 pair6).trans (by decide)) relation5_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step6 :
    scalar scale6 ^ 2 *
        (polynomialSylvesterMatrix (pair6.reduce 113) (pair7.reduce 113) 3 2).det =
      scalar content6 ^ 2 *
        (polynomialSylvesterMatrix (pair7.reduce 113) (pair8.reduce 113) 2 1).det *
        scalar leading6 ^ 2 := by
  have hLeading : (pair7.reduce 113).coeff 2 = scalar leading6 := by
    rw [pair7, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair6.reduce 113) (pair7.reduce 113)
    (pair8.reduce 113) (quotient6.reduce 113) (scalar scale6) (scalar content6)
    3 1 2 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient6) 2).trans (by decide))
    ((reduce_natDegree_le 113 pair8).trans (by decide))
    ((reduce_natDegree_le 113 pair7).trans (by decide)) relation6_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h


theorem scaled_step7 :
    scalar scale7 ^ 1 *
        (polynomialSylvesterMatrix (pair7.reduce 113) (pair8.reduce 113) 2 1).det =
      scalar content7 ^ 1 *
        (polynomialSylvesterMatrix (pair8.reduce 113) (pair9.reduce 113) 1 0).det *
        scalar leading7 ^ 2 := by
  have hLeading : (pair8.reduce 113).coeff 1 = scalar leading7 := by
    rw [pair8, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair7.reduce 113) (pair8.reduce 113)
    (pair9.reduce 113) (quotient7.reduce 113) (scalar scale7) (scalar content7)
    2 0 1 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 113 quotient7) 1).trans (by decide))
    ((reduce_natDegree_le 113 pair9).trans (by decide))
    ((reduce_natDegree_le 113 pair8).trans (by decide)) relation7_evaluated
  rw [hLeading] at h
  norm_num at h ⊢
  exact h

end SaariVerification.FiniteTriangleIndependentScaleReplay4
