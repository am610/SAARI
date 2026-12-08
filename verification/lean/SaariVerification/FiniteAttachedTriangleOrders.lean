import SaariVerification.FiniteTriangleOrders
import SaariVerification.FiniteTrueTriangleOrders

/-!
The small circular differences around the triangle have a repeated
minimum order. The regular four-term potential has a repeated maximum.
Together these give the two possible triangle order patterns.
-/

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4300000 in
/-- In an attached triangle, either the three triangle lengths are
all maximal, or only one triangle length is maximal and the other
two have the same smaller order. In the latter case the attached
length is also maximal. The first three indices are the triangle. -/
theorem finite_attached_triangle_length_orders {A F : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (hzR : IsLocalRing.residue A z = 0) (n : Fin 4 → ℕ) (s : ℕ) (hs : 0 < s)
    (hMax : ∀ i, n i ≤ s) (hAttained : ∃ i, n i = s)
    (u : Fin 4 → Aˣ) (v : Fin 3 → Aˣ)
    (hSmall : (∑ i : Fin 3, z ^ (2 * n i.castSucc) * (v i : A)) = 0)
    (hPotential : (∑ i, (f (z ^ n i * (u i : A)))⁻¹) ∈ f.range) :
    (∀ i : Fin 3, n i.castSucc = s) ∨
      (n 3 = s ∧ ∃ i : Fin 3, n i.castSucc = s ∧
        ∃ t < s, ∀ j : Fin 3, j ≠ i → n j.castSucc = t) := by
  let ρ := IsLocalRing.residue A
  let lead (i : Fin 4) := if n i = s then (ρ (u i : A))⁻¹ else 0
  have hSum : (∑ i, lead i) = 0 :=
    residue_reciprocal_sum_at_max_order f hf hz hzR n u s hs hMax hPotential
  have hNoLone (i : Fin 4) (hi : n i = s) (hOthers : ∀ j, j ≠ i → n j ≠ s) : False := by
    rw [Finset.sum_eq_single i] at hSum
    · simp only [lead, hi, if_pos] at hSum
      exact (inv_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit)) hSum
    · intro j _ hji
      exact if_neg (hOthers j hji)
    · simp
  have hMin (i : Fin 3) : ¬ ∀ j, j ≠ i → n i.castSucc < n j.castSucc :=
    finite_nontrue_triangle_no_unique_minimum hz hzR (fun i => n i.castSucc) v hSmall i
  have hMin₀ : ¬ (n 0 < n 1 ∧ n 0 < n 2) := by
    rintro ⟨h₁, h₂⟩
    apply hMin 0
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h₁
    · exact h₂
  have hMin₁ : ¬ (n 1 < n 0 ∧ n 1 < n 2) := by
    rintro ⟨h₀, h₂⟩
    apply hMin 1
    intro j hj
    fin_cases j
    · exact h₀
    · exact (hj rfl).elim
    · exact h₂
  have hMin₂ : ¬ (n 2 < n 0 ∧ n 2 < n 1) := by
    rintro ⟨h₀, h₁⟩
    apply hMin 2
    intro j hj
    fin_cases j
    · exact h₀
    · exact h₁
    · exact (hj rfl).elim
  have hAll (h₀ : n 0 = s) (h₁ : n 1 = s) (h₂ : n 2 = s) : ∀ i : Fin 3, n i.castSucc = s := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  have hAttached (i : Fin 3) (hi : n i.castSucc = s)
      (hTwo : ∀ j : Fin 3, j ≠ i → n j.castSucc ≠ s) : n 3 = s := by
    by_contra he
    apply hNoLone i.castSucc hi
    intro j hj
    refine Fin.lastCases (fun _ => he) (fun j h => hTwo j (fun hj' => h (congrArg Fin.castSucc hj'))) j hj
  have h0Le := hMax 0
  have h1Le := hMax 1
  have h2Le := hMax 2
  by_cases h₀ : n 0 = s <;> by_cases h₁ : n 1 = s <;> by_cases h₂ : n 2 = s
  · exact Or.inl (hAll h₀ h₁ h₂)
  · exact (hMin₂ (by omega)).elim
  · exact (hMin₁ (by omega)).elim
  · have hOther (j : Fin 3) (hj : j ≠ 0) : n j.castSucc ≠ s := by
      fin_cases j
      · exact (hj rfl).elim
      · exact h₁
      · exact h₂
    refine Or.inr ⟨hAttached 0 h₀ hOther, 0, h₀, n 1, by omega, ?_⟩
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
    · change n 2 = n 1
      omega
  · exact (hMin₀ (by omega)).elim
  · have hOther (j : Fin 3) (hj : j ≠ 1) : n j.castSucc ≠ s := by
      fin_cases j
      · exact h₀
      · exact (hj rfl).elim
      · exact h₂
    refine Or.inr ⟨hAttached 1 h₁ hOther, 1, h₁, n 0, by omega, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exact (hj rfl).elim
    · change n 2 = n 0
      omega
  · have hOther (j : Fin 3) (hj : j ≠ 2) : n j.castSucc ≠ s := by
      fin_cases j
      · exact h₀
      · exact h₁
      · exact (hj rfl).elim
    refine Or.inr ⟨hAttached 2 h₂ hOther, 2, h₂, n 0, by omega, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · change n 1 = n 0
      omega
    · exact (hj rfl).elim
  · obtain ⟨i, hi⟩ := hAttained
    have h₃ : n 3 = s := by
      fin_cases i
      · exact (h₀ hi).elim
      · exact (h₁ hi).elim
      · exact (h₂ hi).elim
      · exact hi
    apply (hNoLone 3 h₃ ?_).elim
    intro j hj
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
    · exact (hj rfl).elim

end SaariVerification
