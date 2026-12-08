import SaariVerification.InfinityAngularOrder
import SaariVerification.TransverseAngularLaurent
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

open scoped LaurentSeries BigOperators

set_option maxHeartbeats 4600000 in
/-- Weak forces on two nonzero center components of order zero remove
the leading angular term of a transverse star with a strong inner force. -/
theorem infinity_star_transverse_angular_bound {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω x y v : K⸨X⸩) (j p s : ℤ) (hs : 0 < s)
    (hc : ∀ i < j, c.coeff i = 0) (hc₀ : c.coeff j ≠ 0)
    (hx : ∀ i < p, x.coeff i = 0) (hx₀ : x.coeff p ≠ 0)
    (hy : ∀ i < 0, y.coeff i = 0) (hy₀ : y.coeff 0 ≠ 0)
    (hv : ∀ i < 0, v.coeff i = 0) (hv₀ : v.coeff 0 ≠ 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (a : K⸨X⸩) := D a + ω * a
    let M (a : K⸨X⸩) := D a + (-ω) * a
    (∀ i < p - s, (P (P x)).coeff i = 0) → (P (P x)).coeff (p - s) ≠ 0 →
    (∀ i < 0, (P (P y)).coeff i = 0) → (∀ i < 0, (M (M v)).coeff i = 0) →
    (∀ i < j, ω.coeff i = 0) ∧ ω.coeff j = 0 ∧ 2 * j ≤ -s := by
  intro D P M hStrong hStrong₀ hWeakP hWeakM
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
        x y (P (P x)) (P (P y)) p 0 s hs hx hx₀ hy hy₀ hStrong hStrong₀ hWeakP rfl rfl
    · exact fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (hi.trans_le (le_of_not_gt hb))
  have hnω (i : ℤ) (hi : i < j) : (-ω).coeff i = 0 := by
    rw [HahnSeries.coeff_neg, hω i hi, neg_zero]
  have hxAccel := (transverse_angular_acceleration_coeff (k := k) hc hω hx).1
  have hTime : 2 * j ≤ -s := by
    by_contra! h
    exact hStrong₀ (hxAccel _ (by omega))
  have hPlus := (transverse_angular_acceleration_coeff (k := k) hc hω hy).2
  have hMinus := (transverse_angular_acceleration_coeff (k := k) hc hnω hv).2
  change (P (P y)).coeff (0 + 2 * j) = _ at hPlus
  change (M (M v)).coeff (0 + 2 * j) = _ at hMinus
  rw [hWeakP _ (by omega)] at hPlus
  rw [hWeakM _ (by omega), HahnSeries.coeff_neg] at hMinus
  simp only [zero_add, Int.cast_zero, zero_mul] at hPlus hMinus
  refine ⟨hω, ?_, hTime⟩
  by_contra hθ
  have hP := ((mul_eq_zero.mp hPlus.symm).resolve_right hy₀)
  have hM := ((mul_eq_zero.mp hMinus.symm).resolve_right hv₀)
  have hp := (mul_eq_zero.mp hP).resolve_right hθ
  have hm := (mul_eq_zero.mp hM).resolve_right (neg_ne_zero.mpr hθ)
  have he : 2 * ω.coeff j = 0 := by linear_combination hp - hm
  exact hθ ((mul_eq_zero.mp he).resolve_left (by norm_num))

set_option maxHeartbeats 3750000 in
/-- At a zero-potential centered triangle, two circular force
multipliers coincide if both circular edge products are nonzero. -/
theorem infinity_star_circular_force_multipliers_eq {K : Type*} [Field K] [CharZero K]
    (β x y : Fin 3 → K) (hβ : ∀ i, β i ≠ 0) (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hU : ∑ i, (β i)⁻¹ = 0) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (a b : K) (hX : ∀ i, triangleNewtonForce β x i = a * x i)
    (hY : ∀ i, triangleNewtonForce β y i = b * y i) : a = b := by
  classical
  have hSquared := critical_triangle_squared_lengths_sum_eq_zero β x y hβ hSq hU hx a b hX hY
  have hC := triangle_signed_lengths_cubes_eq β hβ hU hSquared
  have hCube (i : Fin 3) : β i ^ 3 = β 0 ^ 3 := (hC i).trans (hC 0).symm
  have hL (v : Fin 3 → K) (hv : ∑ i, v i = 0) (d : K)
      (hV : ∀ i, triangleNewtonForce β v i = d * v i) (hNZ : ∃ i, v i ≠ 0) : d = -(3 / β 0 ^ 3) := by
    obtain ⟨i, hi⟩ := hNZ
    have he := triangle_force_of_equal_signed_cubes β v hCube hv i
    exact mul_right_cancel₀ hi ((hV i).symm.trans he)
  have hx₀ : ∃ i, x i ≠ 0 := by
    by_contra! h
    have he := hSq 0
    rw [triangleEdgeProduct_zero, h 1, h 0, sub_self, zero_mul] at he
    exact pow_ne_zero 2 (hβ 0) he
  have hy₀ : ∃ i, y i ≠ 0 := by
    by_contra! h
    have he := hSq 0
    rw [triangleEdgeProduct_zero, h 1, h 0, sub_self, mul_zero] at he
    exact pow_ne_zero 2 (hβ 0) he
  exact (hL x hx a hX hx₀).trans (hL y hy b hY hy₀).symm

set_option maxHeartbeats 7600000 in
/-- On a transverse star the weak center removes the leading angular
term. Either strong internal force fixes the time order, and the two
circular exponents then give distinct multipliers for the same triangle. -/
theorem infinity_star_transverse_leading_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (c ω p q : K⸨X⸩) (j n s : ℤ) (hn : 0 < n) (hs : 0 < s)
    (hc : ∀ i < j, c.coeff i = 0) (hc₀ : c.coeff j ≠ 0)
    (hp : ∀ i < 0, p.coeff i = 0) (hp₀ : p.coeff 0 ≠ 0)
    (hq : ∀ i < 0, q.coeff i = 0) (hq₀ : q.coeff 0 ≠ 0)
    (x y : Fin 3 → K⸨X⸩) (β : Fin 3 → K) (hβ : ∀ i, β i ≠ 0) (hU : ∑ i, (β i)⁻¹ = 0) :
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    let P (a : K⸨X⸩) := D a + ω * a
    let M (a : K⸨X⸩) := D a + (-ω) * a
    let a : ℤ := -2 * n
    let b : ℤ := 2 * (n + s)
    let X (i : Fin 3) := (x i).coeff a
    let Y (i : Fin 3) := (y i).coeff b
    let Strong (T : K⸨X⸩ → K⸨X⸩) := ∃ (w : K⸨X⸩) (r : ℤ),
      (∀ i < r, w.coeff i = 0) ∧ w.coeff r ≠ 0 ∧
      (∀ i < r - 3 * s, (T (T w)).coeff i = 0) ∧ (T (T w)).coeff (r - 3 * s) ≠ 0
    (∀ i < 0, (P (P p)).coeff i = 0) → (∀ i < 0, (M (M q)).coeff i = 0) →
    Strong P ∨ Strong M →
    (∀ i, ∀ l < a, (x i).coeff l = 0) → (∀ i, ∀ l < b, (y i).coeff l = 0) →
    (∀ i, ∀ l < a - 3 * s, (P (P (x i))).coeff l = 0) →
    (∀ i, (P (P (x i))).coeff (a - 3 * s) = triangleNewtonForce β X i) →
    (∀ i, (M (M (y i))).coeff (b - 3 * s) = triangleNewtonForce β Y i) →
    (∀ i, β i ^ 2 = triangleEdgeProduct X Y i) → (∑ i, X i) = 0 → (∑ i, Y i) = 0 → False := by
  intro D P M a b X Y Strong hCenterP hCenterM hStrong hx hy hBound hForceX hForceY hSq hX hY
  classical
  have hAngular : (∀ i < j, ω.coeff i = 0) ∧ ω.coeff j = 0 ∧ 2 * j ≤ -(3 * s) := by
    rcases hStrong with ⟨w, r, hw, hw₀, hF, hF₀⟩ | ⟨w, r, hw, hw₀, hF, hF₀⟩
    · exact infinity_star_transverse_angular_bound (k := k) c ω w p q j r (3 * s) (by omega)
        hc hc₀ hw hw₀ hp hp₀ hq hq₀ hF hF₀ hCenterP hCenterM
    · have h := infinity_star_transverse_angular_bound (k := k) c (-ω) w q p j r (3 * s) (by omega)
        hc hc₀ hw hw₀ hq hq₀ hp hp₀ hF hF₀ hCenterM
        (by simpa only [neg_neg, D, P] using hCenterP)
      simpa only [HahnSeries.coeff_neg, neg_eq_zero] using h
  obtain ⟨hω, hω₀, hj⟩ := hAngular
  have hNeg (i : ℤ) (hi : i < j) : (-ω).coeff i = 0 := by rw [HahnSeries.coeff_neg, hω i hi, neg_zero]
  let σ := c.coeff j
  let A := (((a + j : ℤ) : K) * (a : K)) * σ ^ 2
  let B := (((b + j : ℤ) : K) * (b : K)) * σ ^ 2
  have hLeadX (i : Fin 3) : (P (P (x i))).coeff (a + 2 * j) = A * X i := by
    have h := (transverse_angular_acceleration_coeff (k := k) hc hω (hx i)).2
    change (P (P (x i))).coeff (a + 2 * j) = _ at h
    rw [h, hω₀, add_zero, add_zero]
    dsimp only [A, X, σ]
    ring
  have hLeadY (i : Fin 3) : (M (M (y i))).coeff (b + 2 * j) = B * Y i := by
    have h := (transverse_angular_acceleration_coeff (k := k) hc hNeg (hy i)).2
    change (M (M (y i))).coeff (b + 2 * j) = _ at h
    rw [h, HahnSeries.coeff_neg, hω₀, neg_zero, add_zero, add_zero]
    dsimp only [B, Y, σ]
    ring
  have hTime : 2 * j = -(3 * s) := by
    have ha : a < 0 := by dsimp [a]; omega
    have ha₀ : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha.ne
    have haj : (((a + j : ℤ) : K)) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero haj ha₀) (pow_ne_zero 2 hc₀)
    have hX₀ : ∃ i, X i ≠ 0 := by
      by_contra! h
      have he := hSq 0
      rw [triangleEdgeProduct_zero, h 1, h 0, sub_self, zero_mul] at he
      exact pow_ne_zero 2 (hβ 0) he
    obtain ⟨i, hi⟩ := hX₀
    by_contra h
    have he := hLeadX i
    rw [hBound i _ (by omega)] at he
    exact mul_ne_zero hA hi he.symm
  have hFx (i : Fin 3) : triangleNewtonForce β X i = A * X i := by
    rw [← hForceX, show a - 3 * s = a + 2 * j by omega, hLeadX]
  have hFy (i : Fin 3) : triangleNewtonForce β Y i = B * Y i := by
    rw [← hForceY, show b - 3 * s = b + 2 * j by omega, hLeadY]
  have hEq := infinity_star_circular_force_multipliers_eq β X Y hβ hSq hU hX hY A B hFx hFy
  have hProduct : ((a - b : ℤ) : K) * ((a + b + j : ℤ) : K) * σ ^ 2 = 0 := by
    dsimp only [A, B] at hEq
    push_cast at hEq ⊢
    linear_combination hEq
  have hAB : (a - b : ℤ) ≠ 0 := by dsimp [a, b]; omega
  have hSum : (a + b + j : ℤ) ≠ 0 := by dsimp [a, b]; omega
  exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hAB) (Int.cast_ne_zero.mpr hSum))
    (pow_ne_zero 2 hc₀) hProduct

end SaariVerification
