import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation0
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation1
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation2
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation3
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation4
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation5
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation6
import SaariVerification.FiniteTriangleGoldenScaleReplay4Relation7

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step0 :
    scalar scale0 ^ 8 *
        (polynomialSylvesterMatrix (pair0.reduce 89) (pair1.reduce 89) 14 8).det =
      scalar content0 ^ 8 *
        (polynomialSylvesterMatrix (pair1.reduce 89) (pair2.reduce 89) 8 7).det *
        scalar leading0 ^ 7 := by
  have hLead : (pair1.reduce 89).coeff 8 = scalar leading0 := by
    rw [pair1, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair0.reduce 89) (pair1.reduce 89)
    (pair2.reduce 89) (quotient0.reduce 89) (scalar scale0) (scalar content0)
    14 7 8 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient0) 8).trans (by decide))
    ((reduce_natDegree_le 89 pair2).trans (by decide))
    ((reduce_natDegree_le 89 pair1).trans (by decide)) relation0
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step1 :
    scalar scale1 ^ 7 *
        (polynomialSylvesterMatrix (pair1.reduce 89) (pair2.reduce 89) 8 7).det =
      scalar content1 ^ 7 *
        (polynomialSylvesterMatrix (pair2.reduce 89) (pair3.reduce 89) 7 6).det *
        scalar leading1 ^ 2 := by
  have hLead : (pair2.reduce 89).coeff 7 = scalar leading1 := by
    rw [pair2, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair1.reduce 89) (pair2.reduce 89)
    (pair3.reduce 89) (quotient1.reduce 89) (scalar scale1) (scalar content1)
    8 6 7 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient1) 7).trans (by decide))
    ((reduce_natDegree_le 89 pair3).trans (by decide))
    ((reduce_natDegree_le 89 pair2).trans (by decide)) relation1
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step2 :
    scalar scale2 ^ 6 *
        (polynomialSylvesterMatrix (pair2.reduce 89) (pair3.reduce 89) 7 6).det =
      scalar content2 ^ 6 *
        (polynomialSylvesterMatrix (pair3.reduce 89) (pair4.reduce 89) 6 5).det *
        scalar leading2 ^ 2 := by
  have hLead : (pair3.reduce 89).coeff 6 = scalar leading2 := by
    rw [pair3, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair2.reduce 89) (pair3.reduce 89)
    (pair4.reduce 89) (quotient2.reduce 89) (scalar scale2) (scalar content2)
    7 5 6 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient2) 6).trans (by decide))
    ((reduce_natDegree_le 89 pair4).trans (by decide))
    ((reduce_natDegree_le 89 pair3).trans (by decide)) relation2
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step3 :
    scalar scale3 ^ 5 *
        (polynomialSylvesterMatrix (pair3.reduce 89) (pair4.reduce 89) 6 5).det =
      scalar content3 ^ 5 *
        (polynomialSylvesterMatrix (pair4.reduce 89) (pair5.reduce 89) 5 4).det *
        scalar leading3 ^ 2 := by
  have hLead : (pair4.reduce 89).coeff 5 = scalar leading3 := by
    rw [pair4, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair3.reduce 89) (pair4.reduce 89)
    (pair5.reduce 89) (quotient3.reduce 89) (scalar scale3) (scalar content3)
    6 4 5 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient3) 5).trans (by decide))
    ((reduce_natDegree_le 89 pair5).trans (by decide))
    ((reduce_natDegree_le 89 pair4).trans (by decide)) relation3
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step4 :
    scalar scale4 ^ 4 *
        (polynomialSylvesterMatrix (pair4.reduce 89) (pair5.reduce 89) 5 4).det =
      scalar content4 ^ 4 *
        (polynomialSylvesterMatrix (pair5.reduce 89) (pair6.reduce 89) 4 3).det *
        scalar leading4 ^ 2 := by
  have hLead : (pair5.reduce 89).coeff 4 = scalar leading4 := by
    rw [pair5, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair4.reduce 89) (pair5.reduce 89)
    (pair6.reduce 89) (quotient4.reduce 89) (scalar scale4) (scalar content4)
    5 3 4 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient4) 4).trans (by decide))
    ((reduce_natDegree_le 89 pair6).trans (by decide))
    ((reduce_natDegree_le 89 pair5).trans (by decide)) relation4
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step5 :
    scalar scale5 ^ 3 *
        (polynomialSylvesterMatrix (pair5.reduce 89) (pair6.reduce 89) 4 3).det =
      scalar content5 ^ 3 *
        (polynomialSylvesterMatrix (pair6.reduce 89) (pair7.reduce 89) 3 2).det *
        scalar leading5 ^ 2 := by
  have hLead : (pair6.reduce 89).coeff 3 = scalar leading5 := by
    rw [pair6, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair5.reduce 89) (pair6.reduce 89)
    (pair7.reduce 89) (quotient5.reduce 89) (scalar scale5) (scalar content5)
    4 2 3 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient5) 3).trans (by decide))
    ((reduce_natDegree_le 89 pair7).trans (by decide))
    ((reduce_natDegree_le 89 pair6).trans (by decide)) relation5
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step6 :
    scalar scale6 ^ 2 *
        (polynomialSylvesterMatrix (pair6.reduce 89) (pair7.reduce 89) 3 2).det =
      scalar content6 ^ 2 *
        (polynomialSylvesterMatrix (pair7.reduce 89) (pair8.reduce 89) 2 1).det *
        scalar leading6 ^ 2 := by
  have hLead : (pair7.reduce 89).coeff 2 = scalar leading6 := by
    rw [pair7, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair6.reduce 89) (pair7.reduce 89)
    (pair8.reduce 89) (quotient6.reduce 89) (scalar scale6) (scalar content6)
    3 1 2 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient6) 2).trans (by decide))
    ((reduce_natDegree_le 89 pair8).trans (by decide))
    ((reduce_natDegree_le 89 pair7).trans (by decide)) relation6
  rw [hLead] at h
  norm_num at h
  exact h

/-- The checked pseudo-remainder equation gives the corresponding
Sylvester determinant identity. -/
theorem scaled_step7 :
    scalar scale7 ^ 1 *
        (polynomialSylvesterMatrix (pair7.reduce 89) (pair8.reduce 89) 2 1).det =
      scalar content7 ^ 1 *
        (polynomialSylvesterMatrix (pair8.reduce 89) (pair9.reduce 89) 1 0).det *
        scalar leading7 ^ 2 := by
  have hLead : (pair8.reduce 89).coeff 1 = scalar leading7 := by
    rw [pair8, reduce_blocks, reduce_rows_coeff]
    rfl
  have h := polynomialSylvester_det_scaled_step (pair7.reduce 89) (pair8.reduce 89)
    (pair9.reduce 89) (quotient7.reduce 89) (scalar scale7) (scalar content7)
    2 0 1 (by decide) (by decide)
    ((Nat.add_le_add_right (reduce_natDegree_le 89 quotient7) 1).trans (by decide))
    ((reduce_natDegree_le 89 pair9).trans (by decide))
    ((reduce_natDegree_le 89 pair8).trans (by decide)) relation7
  rw [hLead] at h
  norm_num at h
  simpa only [pow_one] using h

end SaariVerification.FiniteTriangleGoldenScaleReplay4
