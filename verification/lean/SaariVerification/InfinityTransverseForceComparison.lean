import SaariVerification.InfinityAngularOrder
import SaariVerification.TransverseAngularLaurent

namespace SaariVerification

open scoped LaurentSeries

/-- At negative position order and nonpositive time order, the two
opposite angular acceleration multipliers cannot both vanish. -/
theorem opposite_angular_roots_inconsistent {K : Type*} [Field K] [CharZero K]
    (p j : ℤ) (hp : p < 0) (hj : j ≤ 0) (c ω : K) (hc : c ≠ 0)
    (hP : (((p + j : ℤ) : K) * c + ω) * ((p : K) * c + ω) = 0)
    (hM : (((p + j : ℤ) : K) * c - ω) * ((p : K) * c - ω) = 0) : False := by
  have hInconsistent (a b : ℤ) (ha : a < 0) (hb : b < 0)
      (hA : (a : K) * c + ω = 0) (hB : (b : K) * c - ω = 0) : False := by
    have h : ((a + b : ℤ) : K) * c = 0 := by
      rw [Int.cast_add]
      linear_combination hA + hB
    exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hc h
  have hShift : p + j < 0 := by omega
  rcases mul_eq_zero.mp hP with hP | hP <;> rcases mul_eq_zero.mp hM with hM | hM
  · exact hInconsistent (p + j) (p + j) hShift hShift hP hM
  · exact hInconsistent (p + j) p hShift hp hP hM
  · exact hInconsistent p (p + j) hp hShift hP hM
  · exact hInconsistent p p hp hp hP hM

set_option maxHeartbeats 7000000 in
/-- A force at the largest possible collision order fixes the time order
when there is a weakly forced circular coordinate. -/
theorem infinity_transverse_force_comparison_of_weak_coordinate {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {ι : Type*} (X Y : ι → K⸨X⸩)
    (hX : ∀ i l, l < p → (X i).coeff l = 0) (hY : ∀ i l, l < p → (Y i).coeff l = 0)
    (i₀ k₀ : ι) (hX₀ : (X i₀).coeff p ≠ 0) (hY₀ : (Y k₀).coeff p ≠ 0)
    (weak : K⸨X⸩) (q : ℤ) (hWeakPos : ∀ l < q, weak.coeff l = 0) (hWeak₀ : weak.coeff q ≠ 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (a : K⸨X⸩) := D a + ω * a
    let M (a : K⸨X⸩) := D a + (-ω) * a
    (∀ i l, l < p - s → (P (P (X i))).coeff l = 0) →
    (∀ i l, l < p - s → (M (M (Y i))).coeff l = 0) →
    (∃ i, (P (P (X i))).coeff (p - s) ≠ 0 ∨ (M (M (Y i))).coeff (p - s) ≠ 0) →
    (∀ l ≤ q - s, (M (M weak)).coeff l = 0) →
    (∀ l < j, ω.coeff l = 0) ∧ 2 * j = -s := by
  intro D P M hPX hMY hStrong hWeak
  have hD (w : K⸨X⸩) (q : ℤ) (h : ∀ l < q, w.coeff l = 0) :
      ∀ l < q + j, (D w).coeff l = 0 := by
    have h' := (transverse_laurent_velocity_coeff (k := k) (c := c) (s := -j)
      (by simpa only [neg_neg] using hc) h).1
    simpa only [D, sub_neg_eq_add] using h'
  obtain ⟨i, hi⟩ := hStrong
  have hω : ∀ l < j, ω.coeff l = 0 := by
    by_cases h : ω = 0
    · simp [h]
    by_cases hb : ω.order < j
    · exfalso
      let b := ω.order
      have hPos (l : ℤ) (hl : l < b) : ω.coeff l = 0 := HahnSeries.coeff_eq_zero_of_lt_order hl
      have hNeg (l : ℤ) (hl : l < b) : (-ω).coeff l = 0 := by
        rw [HahnSeries.coeff_neg, hPos l hl, neg_zero]
      have hP := singular_angular_acceleration_coeff D j b hb hD ω hPos (X i) p (hX i)
      have hM := singular_angular_acceleration_coeff D j b hb hD (-ω) hNeg (Y i) p (hY i)
      have hB : p + 2 * b ≤ p - s := by
        by_contra! hB
        exact hi.elim (fun h => h (hP.1 _ hB)) (fun h => h (hM.1 _ hB))
      have hLead := (singular_angular_acceleration_coeff D j b hb hD (-ω) hNeg weak q hWeakPos).2
      change (M (M weak)).coeff (q + 2 * b) = _ at hLead
      have hZero : (M (M weak)).coeff (q + 2 * b) = 0 := hWeak _ (by omega)
      rw [hZero, HahnSeries.coeff_neg, neg_sq] at hLead
      exact mul_ne_zero (pow_ne_zero 2 (HahnSeries.coeff_order_ne_zero h)) hWeak₀ hLead.symm
    · exact fun l hl => HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_le (le_of_not_gt hb))
  have hω' (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by
    rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hP (i : ι) := transverse_angular_acceleration_coeff (k := k) hc hω (hX i)
  have hM (i : ι) := transverse_angular_acceleration_coeff (k := k) hc hω' (hY i)
  have hj : p + 2 * j ≤ p - s := by
    by_contra! hj
    exact hi.elim (fun h => h ((hP i).1 _ hj)) (fun h => h ((hM i).1 _ hj))
  refine ⟨hω, ?_⟩
  by_contra h
  have hLt : p + 2 * j < p - s := by omega
  have hPlus := (hP i₀).2
  have hMinus := (hM k₀).2
  change (P (P (X i₀))).coeff (p + 2 * j) = _ at hPlus
  change (M (M (Y k₀))).coeff (p + 2 * j) = _ at hMinus
  rw [hPX i₀ _ hLt] at hPlus
  rw [hMY k₀ _ hLt, HahnSeries.coeff_neg] at hMinus
  exact opposite_angular_roots_inconsistent p j hp (by omega) (c.coeff j) (ω.coeff j) hc₀
    ((mul_eq_zero.mp hPlus.symm).resolve_right hX₀)
    (by simpa only [sub_eq_add_neg] using (mul_eq_zero.mp hMinus.symm).resolve_right hY₀)

/-- The comparison specializes to a weak body coordinate in the leading minus column. -/
theorem infinity_transverse_force_comparison {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {ι : Type*} (X Y : ι → K⸨X⸩)
    (hX : ∀ i l, l < p → (X i).coeff l = 0) (hY : ∀ i l, l < p → (Y i).coeff l = 0)
    (i₀ k₀ : ι) (hX₀ : (X i₀).coeff p ≠ 0) (hY₀ : (Y k₀).coeff p ≠ 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (a : K⸨X⸩) := D a + ω * a
    let M (a : K⸨X⸩) := D a + (-ω) * a
    (∀ i l, l < p - s → (P (P (X i))).coeff l = 0) →
    (∀ i l, l < p - s → (M (M (Y i))).coeff l = 0) →
    (∃ i, (P (P (X i))).coeff (p - s) ≠ 0 ∨ (M (M (Y i))).coeff (p - s) ≠ 0) →
    (M (M (Y k₀))).coeff (p - s) = 0 →
    (∀ l < j, ω.coeff l = 0) ∧ 2 * j = -s := by
  intro D P M hPX hMY hStrong hWeak
  exact infinity_transverse_force_comparison_of_weak_coordinate (k := k) c ω p j s hp hs hc hc₀
    X Y hX hY i₀ k₀ hX₀ hY₀ (Y k₀) p (hY k₀) hY₀ hPX hMY hStrong
    (fun l hl => (lt_or_eq_of_le hl).elim (hMY k₀ l) (fun he => he.symm ▸ hWeak))

end SaariVerification
