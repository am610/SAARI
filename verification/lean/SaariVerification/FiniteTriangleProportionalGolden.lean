import SaariVerification.FiniteTriangleProfileParameters
import Mathlib.Tactic

namespace SaariVerification

/-- The proportional profile's sextic is the product of three
quadratics, corresponding to choices of the first signed length. -/
theorem triangle_proportional_profile_factorization {K : Type*} [CommRing K] (r : K) :
    (1 + r + r ^ 2) ^ 3 - 8 * (r * (1 + r)) ^ 2 =
      (r ^ 2 - r - 1) * (r ^ 2 + r - 1) * (r ^ 2 + 3 * r + 1) := by ring

/-- The golden reciprocal profile can be obtained by keeping the edge
labels or by one of the two indicated edge swaps. -/
theorem triangle_proportional_profile_golden_labels {K : Type*} [Field K]
    (r : K) (hr : r ≠ 0) (h : (1 + r + r ^ 2) ^ 3 - 8 * (r * (1 + r)) ^ 2 = 0) :
    ∃ (φ b : K) (π : Equiv.Perm (Fin 3)), φ ^ 2 - φ - 1 = 0 ∧ b ≠ 0 ∧
      (π = Equiv.refl _ ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2) ∧
      ∀ i, triangleNormalizedReciprocals r (π i) = b * (![1, 1 - φ, φ - 2] : Fin 3 → K) i := by
  rw [triangle_proportional_profile_factorization] at h
  rcases mul_eq_zero.mp h with h | h₃
  · rcases mul_eq_zero.mp h with h₁ | h₂
    · refine ⟨1 - r, 1, Equiv.refl _, by linear_combination h₁, one_ne_zero, Or.inl rfl, fun i => ?_⟩
      fin_cases i
      · exact (one_mul (1 : K)).symm
      · change r = 1 * (1 - (1 - r)); ring
      · change -1 - r = 1 * ((1 - r) - 2); ring
    · refine ⟨-r, r, Equiv.swap 0 1, by linear_combination h₂, hr, Or.inr (Or.inl rfl), fun i => ?_⟩
      fin_cases i
      · change r = r * 1; ring
      · change 1 = r * (1 - -r); linear_combination -h₂
      · change -1 - r = r * (-r - 2); linear_combination h₂
  · refine ⟨2 + r, 1, Equiv.swap 1 2, by linear_combination h₃, one_ne_zero, Or.inr (Or.inr rfl), fun i => ?_⟩
    fin_cases i
    · exact (one_mul (1 : K)).symm
    · change -1 - r = 1 * (1 - (2 + r)); ring
    · change r = 1 * ((2 + r) - 2); ring

/-- Every proportional reciprocal profile becomes the golden-ratio
profile after an edge permutation and a common normalization. -/
theorem triangle_proportional_profile_to_golden {K : Type*} [Field K]
    (r : K) (hr : r ≠ 0) (h : (1 + r + r ^ 2) ^ 3 - 8 * (r * (1 + r)) ^ 2 = 0) :
    ∃ (φ b : K) (π : Equiv.Perm (Fin 3)), φ ^ 2 - φ - 1 = 0 ∧ b ≠ 0 ∧
      ∀ i, triangleNormalizedReciprocals r (π i) = b * (![1, 1 - φ, φ - 2] : Fin 3 → K) i := by
  obtain ⟨φ, b, π, hφ, hb, _, hz⟩ := triangle_proportional_profile_golden_labels r hr h
  exact ⟨φ, b, π, hφ, hb, hz⟩

/-- The canonical golden reciprocal ratio cannot satisfy the independent
profile equation. -/
theorem triangle_golden_independent_profile_ne_zero {K : Type*} [Field K] [CharZero K]
    (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    let r := 1 - φ
    ((1 + r + r ^ 2) ^ 3 - 4 * (r * (1 + r)) ^ 2) ^ 2 - 7 * (r * (1 + r)) ^ 4 ≠ 0 := by
  intro r
  have hR : r ^ 2 - r - 1 = 0 := by
    change (1 - φ) ^ 2 - (1 - φ) - 1 = 0
    linear_combination hφ
  have hA : (1 + r + r ^ 2) ^ 3 = 8 * (r * (1 + r)) ^ 2 := by
    apply sub_eq_zero.mp
    rw [triangle_proportional_profile_factorization, hR, zero_mul, zero_mul]
  have hNZ : r * (1 + r) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with hr | hr
    · rw [hr] at hR
      norm_num at hR
    · have hNeg : r = -1 := by linear_combination hr
      rw [hNeg] at hR
      norm_num at hR
  rw [hA, show (8 : K) * (r * (1 + r)) ^ 2 - 4 * (r * (1 + r)) ^ 2 =
    4 * (r * (1 + r)) ^ 2 by ring, show (4 * (r * (1 + r)) ^ 2) ^ 2 -
      7 * (r * (1 + r)) ^ 4 = 9 * (r * (1 + r)) ^ 4 by ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hNZ)

/-- Realize the three golden edge orders by vertex permutations that
preserve the exterior body. -/
theorem triangle_golden_vertex_relabel {A : Type*} (l : Fin 4 → Fin 4 → A)
    (hs : ∀ i j, l i j = l j i) (π : Equiv.Perm (Fin 3))
    (hπ : π = Equiv.refl _ ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = 0 ∧ ∀ i : Fin 3,
      (![l (p 1) (p 2), l (p 2) (p 3), l (p 3) (p 1)] : Fin 3 → A) i =
        (![l 1 2, l 2 3, l 3 1] : Fin 3 → A) (π i) := by
  rcases hπ with rfl | rfl | rfl
  · exact ⟨Equiv.refl _, rfl, fun _ => rfl⟩
  · refine ⟨Equiv.swap 1 3, rfl, fun i => ?_⟩
    fin_cases i <;> exact hs _ _
  · refine ⟨Equiv.swap 1 2, rfl, fun i => ?_⟩
    fin_cases i <;> exact hs _ _

/-- The canonical golden reciprocal profile has the same centered
column used in the exterior conic calculation. -/
theorem triangle_golden_column {K : Type*} [Field K] [CharZero K] (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    triangleProportionalColumn (1 - φ) = triangleColumnFromDifferences 1 φ := by
  have h₁ : (1 - φ)⁻¹ = -φ := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hφ
  have h₂ : (φ - 2)⁻¹ = -φ ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -φ * hφ + hφ
  have he : ((-1 - (1 - φ))⁻¹ ^ 2 - (1 - φ)⁻¹ ^ 2 - 1) / 2 = φ := by
    rw [show -1 - (1 - φ) = φ - 2 by ring, h₂, h₁]
    linear_combination ((φ ^ 2 + φ + 1) / 2) * hφ
  change triangleColumnFromDifferences 1 (((-1 - (1 - φ))⁻¹ ^ 2 - (1 - φ)⁻¹ ^ 2 - 1) / 2) = _
  rw [he]

end SaariVerification
