import SaariVerification.PolynomialSylvesterWeightedDegree

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- Expected slope coefficient degree bounds for the first angular quotient. -/
def angularThreeDegrees : ℕ → ℕ :=
  fun i => #[120, 121, 122, 119, 120, 121, 118, 119, 120][i]?.getD 0

/-- Expected slope coefficient degree bounds for the second angular quotient. -/
def angularFourDegrees : ℕ → ℕ :=
  fun i => #[188, 190, 192, 192, 192, 191, 191, 189, 190, 190, 188, 189, 186, 187, 188][i]?.getD 0

private def leftRowWeight (i : Fin 22) : ℕ :=
  #[124, 123, 122, 122, 122, 123, 123, 123, 124, 124, 124, 125, 125, 125,
    193, 193, 192, 193, 193, 193, 193, 194][i]

private def leftColumnWeight (j : Fin 22) : ℕ :=
  #[4, 3, 1, 1, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5][j]

set_option maxRecDepth 5500 in
private theorem leftWeight_bound : ∀ i j : Fin 22,
    (i.val < 14 → i.val ≤ j.val → angularThreeDegrees (j.val - i.val) + leftColumnWeight j ≤ leftRowWeight i) ∧
    (14 ≤ i.val → i.val - 14 ≤ j.val →
      angularFourDegrees (j.val - (i.val - 14)) + leftColumnWeight j ≤ leftRowWeight i) := by
  decide +kernel

set_option maxRecDepth 5500 in
private theorem leftWeight_total :
    (∑ i, leftRowWeight i) ≤ 3220 + ∑ j, leftColumnWeight j := by
  decide +kernel

/-- The left scale resultant has degree at most 3220 from the
coefficientwise degree bounds on the first two angular quotients.
This is the bound for both noncubic profiles. -/
theorem finite_triangle_left_scale_natDegree_le {R : Type*} [CommRing R]
    (g₃ g₄ : R[X][X])
    (h₃ : ∀ i, (g₃.coeff i).natDegree ≤ angularThreeDegrees i)
    (h₄ : ∀ i, (g₄.coeff i).natDegree ≤ angularFourDegrees i) :
    (polynomialSylvesterMatrix g₃ g₄ 8 14).det.natDegree ≤ 3220 := by
  apply polynomialMatrix_det_natDegree_le_of_weights _ leftRowWeight leftColumnWeight 3220 _ leftWeight_total
  intro i j hEntry
  change (if i.val < 14 then (X ^ i.val * g₃).coeff j
    else (X ^ (i.val - 14) * g₄).coeff j) ≠ 0 at hEntry
  change (if i.val < 14 then (X ^ i.val * g₃).coeff j
    else (X ^ (i.val - 14) * g₄).coeff j).natDegree + leftColumnWeight j ≤ leftRowWeight i
  by_cases hi : i.val < 14
  · rw [if_pos hi, coeff_X_pow_mul'] at hEntry ⊢
    split_ifs at hEntry ⊢ with h
    · exact (Nat.add_le_add_right (h₃ _) _).trans ((leftWeight_bound i j).1 hi h)
    · exact (hEntry rfl).elim
  · rw [if_neg hi, coeff_X_pow_mul'] at hEntry ⊢
    split_ifs at hEntry ⊢ with h
    · exact (Nat.add_le_add_right (h₄ _) _).trans ((leftWeight_bound i j).2 (by omega) h)
    · exact (hEntry rfl).elim

/-- Once the boundary factor is divided out, the left degree bound
matches the degree attained by the modular certificate. -/
theorem finite_triangle_left_quotient_natDegree_le {R : Type*} [CommRing R] [IsDomain R]
    (g₃ g₄ : R[X][X]) (d q : R[X])
    (h₃ : ∀ i, (g₃.coeff i).natDegree ≤ angularThreeDegrees i)
    (h₄ : ∀ i, (g₄.coeff i).natDegree ≤ angularFourDegrees i)
    (hDegree : d.natDegree = 916)
    (hFactor : (polynomialSylvesterMatrix g₃ g₄ 8 14).det = d * q) : q.natDegree ≤ 2304 := by
  by_cases hq : q = 0
  · simp [hq]
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hDegree
    contradiction
  have h := finite_triangle_left_scale_natDegree_le g₃ g₄ h₃ h₄
  rw [hFactor, natDegree_mul hd hq, hDegree] at h
  omega

end SaariVerification
