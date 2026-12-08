import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
The critical triangle conic has a regular point above at least one of
three distinct nonzero targets for the large circular column.
-/
namespace SaariVerification

private theorem exists_three_targets_avoiding_two {K : Type*}
    (t : Fin 3 → K) (ht : Function.Injective t) (a b : K) :
    ∃ i, t i ≠ a ∧ t i ≠ b := by
  classical
  by_contra! h
  have hSub : Finset.univ.image t ⊆ ({a, b} : Finset K) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases ha : t i = a
    · simp [ha]
    · simp [h i ha]
  have hCard : 3 ≤ ({a, b} : Finset K).card := by
    simpa only [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hSub
  have hBound : ({a, b} : Finset K).card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le a ({b} : Finset K)
  omega

private theorem exists_quadratic_zero {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (a b d : K) (hNonconstant : a ≠ 0 ∨ b ≠ 0) : ∃ u, a * u ^ 2 + b * u + d = 0 := by
  by_cases ha : a = 0
  · have hb := hNonconstant.resolve_left (not_not_intro ha)
    refine ⟨-d / b, ?_⟩
    field_simp [hb, ha]
    ring
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * d) (by decide : 0 < 2)
    refine ⟨(-b + s) / (2 * a), ?_⟩
    field_simp [ha]
    linear_combination (2 * a ^ 2) * hs

/-- With zero wedge, the target is the signed scale up to constant
    multiplication. At most one nonzero scale gives zero velocity. -/
theorem critical_triangle_zero_wedge_target {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c C : K) (hc : c ≠ 0) (t : Fin 3 → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    ∃ (i : Fin 3) (v : K), v ≠ 0 ∧ v ^ 2 = 4 * C * (t i) ^ 2 - 8 * c * t i := by
  obtain ⟨i, hi, -⟩ := exists_three_targets_avoiding_two t ht (2 * c / C) 0
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq
    (4 * C * (t i) ^ 2 - 8 * c * t i) (by decide : 0 < 2)
  refine ⟨i, v, ?_, hv⟩
  intro hv₀
  rw [hv₀, zero_pow (by decide : 2 ≠ 0)] at hv
  have he : C * t i = 2 * c := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (ht₀ i))
    linear_combination -hv
  have hC : C ≠ 0 := fun h => (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hc) (by
    rw [h, zero_mul] at he
    exact he.symm)
  exact hi ((eq_div_iff hC).2 (by rwa [mul_comm]))

/-- The target for the nonzero first conic factor can be attained with
    nonzero signed scale and nonzero logarithmic derivative. If the conic
    splits, the point lies on the component where the first factor varies. -/
theorem critical_triangle_first_factor_target {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c C ω : K) (hc : c ≠ 0) (hω : ω ≠ 0)
    (t : Fin 3 → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    let b := 4 * c / ω
    ∃ (i : Fin 3) (u v : K), u ≠ 0 ∧ v ≠ ω ∧
      v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 ∧ v + ω - b * u = t i ∧
      (4 * C = b ^ 2 → v - ω + b * u = 0) := by
  let b := 4 * c / ω
  change ∃ (i : Fin 3) (u v : K), u ≠ 0 ∧ v ≠ ω ∧
    v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 ∧ v + ω - b * u = t i ∧
    (4 * C = b ^ 2 → v - ω + b * u = 0)
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) hω
  have hbw : b * ω = 4 * c := div_mul_cancel₀ _ hω
  obtain ⟨i, hFirst, hSecond⟩ := exists_three_targets_avoiding_two t ht (2 * ω) (2 * ω - b * (2 * c / C))
  obtain ⟨u, hRoot⟩ := exists_quadratic_zero (b ^ 2 - 4 * C) (2 * b * t i) (t i * (t i - 2 * ω))
    (Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) hb) (ht₀ i)))
  have hu : u ≠ 0 := by
    intro he
    simp only [he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hRoot
    exact (mul_ne_zero (ht₀ i) (sub_ne_zero.mpr hFirst)) hRoot
  let v := t i - ω + b * u
  have hTarget : v + ω - b * u = t i := by dsimp only [v]; ring
  have hConic : v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 := by
    dsimp only [v]
    linear_combination hRoot - 2 * u * hbw
  have hv : v ≠ ω := by
    intro he
    rw [he] at hConic hTarget
    have hCu : C * u = 2 * c := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hu)
      linear_combination -hConic
    have hC : C ≠ 0 := fun hz => (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hc) (by
      rw [hz, zero_mul] at hCu
      exact hCu.symm)
    have hValue : u = 2 * c / C := (eq_div_iff hC).2 (by rwa [mul_comm])
    rw [hValue] at hTarget
    apply hSecond
    linear_combination -hTarget
  refine ⟨i, u, v, hu, hv, hConic, hTarget, ?_⟩
  intro hSplit
  have hPair : (v + ω - b * u) * (v - ω + b * u) = 0 := by
    linear_combination hConic + 2 * u * hbw + u ^ 2 * hSplit
  exact (mul_eq_zero.mp hPair).resolve_left (hTarget ▸ ht₀ i)

/-- On the other line component the target is the squared scale divided
    by the second conic factor. A nonzero target is attained with both
    scale and denominator nonzero and with nonzero logarithmic derivative. -/
theorem critical_triangle_second_factor_target {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (c C ω : K) (hc : c ≠ 0) (hω : ω ≠ 0)
    (hLine : 4 * C = (4 * c / ω) ^ 2)
    (t : Fin 3 → K) (ht : Function.Injective t) (ht₀ : ∀ i, t i ≠ 0) :
    let b := 4 * c / ω
    ∃ (i : Fin 3) (u v : K), u ≠ 0 ∧ v ≠ ω ∧ v ≠ 0 ∧
      v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 ∧ v + ω - b * u = 0 ∧
      u ^ 2 / (v - ω + b * u) = t i := by
  let b := 4 * c / ω
  change 4 * C = b ^ 2 at hLine
  change ∃ (i : Fin 3) (u v : K), u ≠ 0 ∧ v ≠ ω ∧ v ≠ 0 ∧
    v ^ 2 = 4 * C * u ^ 2 - 8 * c * u + ω ^ 2 ∧ v + ω - b * u = 0 ∧
    u ^ 2 / (v - ω + b * u) = t i
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc) hω
  have hbw : b * ω = 4 * c := div_mul_cancel₀ _ hω
  obtain ⟨i, hi, -⟩ := exists_three_targets_avoiding_two t ht ((2 * ω / b) ^ 2 / (2 * ω)) 0
  obtain ⟨u, hRoot⟩ := exists_quadratic_zero 1 (-(2 * b * t i)) (2 * ω * t i) (Or.inl one_ne_zero)
  let v := b * u - ω
  have hTarget : u ^ 2 = (2 * v) * t i := by
    dsimp only [v]
    linear_combination hRoot
  have hu : u ≠ 0 := by
    intro he
    simp only [v, he, mul_zero, zero_sub, zero_pow (by decide : 2 ≠ 0)] at hTarget
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) (neg_ne_zero.mpr hω)) (ht₀ i)) hTarget.symm
  have hv₀ : v ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul] at hTarget
    exact pow_ne_zero 2 hu hTarget
  have hv : v ≠ ω := by
    intro he
    have hValue : u = 2 * ω / b := by
      apply (eq_div_iff hb).2
      dsimp only [v] at he
      linear_combination he
    rw [he, hValue] at hTarget
    apply hi
    exact (eq_div_iff (mul_ne_zero (by norm_num) hω)).2 (by
      rw [mul_comm (t i) (2 * ω)]
      exact hTarget.symm)
  refine ⟨i, u, v, hu, hv, hv₀, ?_, ?_, ?_⟩
  · dsimp only [v]
    linear_combination -u ^ 2 * hLine - 2 * u * hbw
  · dsimp only [v]
    ring
  · have hFactor : v - ω + b * u = 2 * v := by dsimp only [v]; ring
    rw [hFactor, div_eq_iff (mul_ne_zero (by norm_num) hv₀)]
    rwa [mul_comm]

end SaariVerification
