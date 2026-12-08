import SaariVerification.InfinityComplementaryFourPoleOrders
import SaariVerification.InfinityStarTransverseCoefficients

namespace SaariVerification

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 6500000 in
/-- A transverse star with three zero lengths gives incompatible circular
acceleration multipliers in the original rotating frame. -/
theorem infinity_star_raw_laurent_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω Cx Cy : K⸨X⸩) (p j s : ℤ) (hp : p < 0) (hs : 0 < s)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    (A B : K) (hA : A ≠ 0) (hB : B ≠ 0)
    (hCx : LaurentTermAt Cx (-p) A) (hCy : LaurentTermAt Cy p B)
    (X Y : Fin 3 → K⸨X⸩) (x y β : Fin 3 → K) (hβ : ∀ i, β i ≠ 0)
    (hX : ∀ i, LaurentTermAt (X i) p (x i)) (hY : ∀ i, LaurentTermAt (Y i) (2 * s - p) (y i))
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hPot : ∑ i, (β i)⁻¹ = 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (u : K⸨X⸩) := D u + ω * u
    let M (u : K⸨X⸩) := D u + (-ω) * u
    (∀ l < -2 * p, (P (P Cx)).coeff l = 0) →
    (∀ l < -2 * p, (M (M Cy)).coeff l = 0) →
    (∀ i, LaurentTermAt (P (P (X i))) (p - 3 * s) (triangleNewtonForce β x i)) →
    (∀ i, LaurentTermAt (M (M (Y i))) (2 * s - p - 3 * s) (triangleNewtonForce β y i)) → False := by
  intro D P M hCFx hCFy hFx hFy
  have hStrong : ∃ i, triangleNewtonForce β x i ≠ 0 ∨ triangleNewtonForce β y i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact triangle_newton_force_kernel_false β x y hβ hSq (fun i => (h i).1) (fun i => (h i).2)
  obtain ⟨i, hStrong⟩ := hStrong
  have hLower {u : K⸨X⸩} {n : ℤ} {v : K} (h : LaurentTermAt u n v) (l : ℤ) (hl : l < n) :
      u.coeff l = 0 := (h.earlier hl).coeff
  have hω : ∀ l < j, ω.coeff l = 0 := by
    by_cases hZero : ω = 0
    · simp [hZero]
    by_cases hDom : ω.order < j
    · exfalso
      let b := ω.order
      have hPos (l : ℤ) (hl : l < b) : ω.coeff l = 0 := HahnSeries.coeff_eq_zero_of_lt_order hl
      have hNeg (l : ℤ) (hl : l < b) : (-ω).coeff l = 0 := by rw [HahnSeries.coeff_neg, hPos l hl, neg_zero]
      have hD (u : K⸨X⸩) (r : ℤ) (h : ∀ l < r, u.coeff l = 0) : ∀ l < r + j, (D u).coeff l = 0 := by
        simpa only [D, sub_neg_eq_add] using (transverse_laurent_velocity_coeff (k := k) (c := c) (s := -j)
          (by simpa only [neg_neg] using hc) h).1
      have hBx := (singular_angular_acceleration_coeff D j b hDom hD ω hPos (X i) p (hLower (hX i))).1
      have hBy := (singular_angular_acceleration_coeff D j b hDom hD (-ω) hNeg (Y i) (2 * s - p)
        (hLower (hY i))).1
      have hOrder : 2 * b ≤ -3 * s := by
        apply le_of_not_gt
        intro h
        exact hStrong.elim (fun hNZ => hNZ ((hFx i).coeff.symm.trans (hBx _ (by omega))))
          (fun hNZ => hNZ ((hFy i).coeff.symm.trans (hBy _ (by omega))))
      have he := (singular_angular_acceleration_coeff D j b hDom hD ω hPos Cx (-p) (hLower hCx)).2
      change (P (P Cx)).coeff (-p + 2 * b) = _ at he
      rw [hCFx _ (by omega), hCx.coeff] at he
      exact mul_ne_zero (pow_ne_zero 2 (HahnSeries.coeff_order_ne_zero hZero)) hA he.symm
    · exact fun l hl => HahnSeries.coeff_eq_zero_of_lt_order (hl.trans_le (le_of_not_gt hDom))
  have hNeg (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
  have hLeadX (i : Fin 3) := transverse_angular_acceleration_coeff (k := k) hc hω (hLower (hX i))
  have hLeadY (i : Fin 3) := transverse_angular_acceleration_coeff (k := k) hc hNeg (hLower (hY i))
  have hj : 2 * j ≤ -(3 * s) := by
    apply le_of_not_gt
    intro h
    exact hStrong.elim (fun he => he ((hFx i).coeff.symm.trans ((hLeadX i).1 _ (by omega))))
      (fun he => he ((hFy i).coeff.symm.trans ((hLeadY i).1 _ (by omega))))
  have hθ := angular_coefficient_of_weak_center (k := k) c ω Cx Cy j (-p) (by omega) hc hc₀ hω hA hB hCx
    (by simpa only [neg_neg] using hCy) (hCFx _ (by omega)) (hCFy _ (by omega))
  have hθ' : ω.coeff j = (p : K) * c.coeff j := by simpa only [Int.cast_neg, neg_mul, neg_neg] using hθ
  let r := 2 * p
  let t := 2 * (s - p)
  let a := (((r + j : ℤ) : K) * (r : K)) * c.coeff j ^ 2
  let b := (((t + j : ℤ) : K) * (t : K)) * c.coeff j ^ 2
  have hAX (i : Fin 3) : (P (P (X i))).coeff (p + 2 * j) = a * x i := by
    have h := (hLeadX i).2
    change (P (P (X i))).coeff (p + 2 * j) = _ at h
    rw [h, hθ', (hX i).coeff]
    dsimp only [a, r]
    push_cast
    ring
  have hBY (i : Fin 3) : (M (M (Y i))).coeff (2 * s - p + 2 * j) = b * y i := by
    have h := (hLeadY i).2
    change (M (M (Y i))).coeff (2 * s - p + 2 * j) = _ at h
    rw [h, HahnSeries.coeff_neg, hθ', (hY i).coeff]
    dsimp only [b, t]
    push_cast
    ring
  have hTime : 2 * j = -(3 * s) := by
    apply le_antisymm hj
    apply le_of_not_gt
    intro hStrict
    have hNX : ∃ i, x i ≠ 0 := by
      apply Classical.byContradiction
      intro hz
      push_neg at hz
      have he := hSq 0
      rw [triangleEdgeProduct_zero, hz 1, hz 0, sub_self, zero_mul] at he
      exact pow_ne_zero 2 (hβ 0) he
    obtain ⟨i, hi⟩ := hNX
    have he := hAX i
    rw [hLower (hFx i) _ (by omega)] at he
    have hr : r ≠ 0 := by dsimp only [r]; omega
    have hrj : r + j ≠ 0 := by dsimp only [r]; omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hrj) (Int.cast_ne_zero.mpr hr))
      (pow_ne_zero 2 hc₀)) hi he.symm
  have hxForce (i : Fin 3) : triangleNewtonForce β x i = a * x i := by
    rw [← (hFx i).coeff, show p - 3 * s = p + 2 * j by omega, hAX]
  have hyForce (i : Fin 3) : triangleNewtonForce β y i = b * y i := by
    rw [← (hFy i).coeff, show 2 * s - p - 3 * s = 2 * s - p + 2 * j by omega, hBY]
  have hEq := infinity_star_circular_force_multipliers_eq β x y hβ hSq hPot hx hy a b hxForce hyForce
  have hProduct : ((r - t : ℤ) : K) * ((r + t + j : ℤ) : K) * c.coeff j ^ 2 = 0 := by
    dsimp only [a, b] at hEq
    push_cast at hEq ⊢
    linear_combination hEq
  have hRT : r - t ≠ 0 := by dsimp only [r, t]; omega
  have hSum : r + t + j ≠ 0 := by dsimp only [r, t]; omega
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hRT) (Int.cast_ne_zero.mpr hSum)) (pow_ne_zero 2 hc₀) hProduct

end SaariVerification
