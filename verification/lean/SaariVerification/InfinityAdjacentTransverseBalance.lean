import SaariVerification.InfinityAngularOrder
import SaariVerification.TransverseAngularLaurent

namespace SaariVerification

open scoped LaurentSeries

set_option maxHeartbeats 5400000 in
/-- A transverse rotating frame cannot have a strong polar relative force
and weak forces on a body whose two leading circular coordinates are nonzero.
The leading circular exponents sum to twice the negative position order. -/
theorem infinity_transverse_strong_weak_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω x y v : K⸨X⸩) (j p s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ i < j, c.coeff i = 0) (hc₀ : c.coeff j ≠ 0)
    (hx : ∀ i < p, x.coeff i = 0) (hx₀ : x.coeff p ≠ 0)
    (hy : ∀ i < p, y.coeff i = 0) (hy₀ : y.coeff p ≠ 0)
    (hv : ∀ i < p, v.coeff i = 0) (hv₀ : v.coeff p ≠ 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (a : K⸨X⸩) := D a + ω * a
    let M (a : K⸨X⸩) := D a + (-ω) * a
    (∀ i < p - s, (P (P x)).coeff i = 0) → (P (P x)).coeff (p - s) ≠ 0 →
    (∀ i < p, (P (P y)).coeff i = 0) → (∀ i < p, (M (M v)).coeff i = 0) → False := by
  intro D P M hStrong hStrong₀ hWeakPlus hWeakMinus
  have hD (w : K⸨X⸩) (q : ℤ) (h : ∀ i < q, w.coeff i = 0) :
      ∀ i < q + j, (D w).coeff i = 0 := by
    have hResult := (transverse_laurent_velocity_coeff (k := k) (c := c) (s := -j)
      (by simpa only [neg_neg] using hc) h).1
    simpa only [D, sub_neg_eq_add] using hResult
  have hω : ∀ i < j, ω.coeff i = 0 := by
    by_cases h : ω = 0
    · simp [h]
    by_cases hb : ω.order < j
    · exfalso
      exact singular_angular_order_false_of_force_bounds D j ω.order hb hD ω
        (fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi) (HahnSeries.coeff_order_ne_zero h)
        x y (P (P x)) (P (P y)) p p s hs hx hx₀ hy hy₀ hStrong hStrong₀ hWeakPlus rfl rfl
    · exact fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le (le_of_not_gt hb))
  have hnω (i : ℤ) (hi : i < j) : (-ω).coeff i = 0 := by
    rw [HahnSeries.coeff_neg, hω i hi, neg_zero]
  have hxAcceleration := (transverse_angular_acceleration_coeff (k := k) hc hω hx).1
  have hTime : 2 * j ≤ -s := by
    by_contra! h
    exact hStrong₀ (hxAcceleration _ (by omega))
  have hj : j ≤ 0 := by omega
  have hPlus := (transverse_angular_acceleration_coeff (k := k) hc hω hy).2
  have hMinus := (transverse_angular_acceleration_coeff (k := k) hc hnω hv).2
  change (P (P y)).coeff (p + 2 * j) = _ at hPlus
  change (M (M v)).coeff (p + 2 * j) = _ at hMinus
  rw [hWeakPlus _ (by omega)] at hPlus
  rw [hWeakMinus _ (by omega), HahnSeries.coeff_neg] at hMinus
  let α := c.coeff j
  let β := ω.coeff j
  have hRoot (b a : K) (ha : a ≠ 0)
      (h : 0 = (((p + j : ℤ) : K) * α + b) * ((p : K) * α + b) * a) :
      ∃ r : ℤ, 0 ≤ r ∧ (p : K) * α + b = (r : K) * α := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right ha) with he | he
    · refine ⟨-j, by omega, ?_⟩
      push_cast at he ⊢
      linear_combination he
    · exact ⟨0, by omega, by simpa only [Int.cast_zero, zero_mul] using he⟩
  obtain ⟨a, ha, hA⟩ := hRoot β (y.coeff p) hy₀ hPlus
  obtain ⟨b, hb, hB⟩ := hRoot (-β) (v.coeff p) hv₀ hMinus
  have hSum : ((2 * p : ℤ) : K) * α = ((a + b : ℤ) : K) * α := by
    push_cast
    linear_combination hA + hB
  have hInteger : 2 * p = a + b := Int.cast_injective (mul_right_cancel₀ hc₀ hSum)
  omega

end SaariVerification
