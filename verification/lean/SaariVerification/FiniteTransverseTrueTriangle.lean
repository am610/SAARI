import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

private theorem first_nonzero_coeff_index_unique {K : Type*} [CommRing K] {f : K⸨X⸩} {a b : ℤ}
    (ha : ∀ i < a, f.coeff i = 0) (ha₀ : f.coeff a ≠ 0)
    (hb : ∀ i < b, f.coeff i = 0) (hb₀ : f.coeff b ≠ 0) : a = b :=
  le_antisymm (le_of_not_gt (fun h => hb₀ (ha _ h))) (le_of_not_gt (fun h => ha₀ (hb _ h)))

private theorem transverse_acceleration_at_nonresonant_order_ne_zero {K : Type*}
    [Field K] [CharZero K] {p N : ℤ} (hp : p ≠ 0) (hN : p ≠ N)
    {c x : K} (hc : c ≠ 0) (hx : x ≠ 0) :
    c ^ 2 * (p : K) * ((p : K) - (N : K)) * x ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Int.cast_ne_zero.mpr hp))
    (sub_ne_zero.mpr (fun h => hN (Int.cast_injective h)))) hx

set_option maxHeartbeats 2100000 in
/-- The leading finite-time Newtonian forces at a triangle with one
true edge contradict the equality of the two maximal squared-length coefficients. -/
theorem finite_transverse_true_triangle_leading_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s t : ℤ) (hN : 0 < N) (ht : 0 < t) (hst : t < s)
    (c X Y Z : K⸨X⸩) (κ B : K) (hκ : κ ≠ 0) (hB : B ≠ 0)
    (hc : ∀ i < -N, c.coeff i = 0) (hc₀ : c.coeff (-N) ≠ 0) :
    let p := 2 * (s - t)
    let q := 2 * t
    let r := 2 * s
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∀ i < p, X.coeff i = 0) → X.coeff p ≠ 0 →
    (∀ i < q, Y.coeff i = 0) → Y.coeff q ≠ 0 →
    (∀ i < r, Z.coeff i = 0) → Z.coeff r ≠ 0 →
    X.coeff p * Y.coeff q = B * Z.coeff r →
    (∀ i < q - 3 * s, (D (D Y)).coeff i = 0) →
    (D (D Y)).coeff (q - 3 * s) = -(2 * Y.coeff q * κ) →
    (∀ i < q - 3 * s, (D (D Z)).coeff i = 0) →
    (D (D Z)).coeff (q - 3 * s) = -(Y.coeff q * κ) →
    (D (D X)).coeff (-3 * s) = B * κ → False := by
  intro p q r D hX hX₀ hY hY₀ hZ hZ₀ hSq hYForce hYLead hZForce hZLead hXLead
  obtain ⟨hYBelow, hYAcc⟩ := transverse_laurent_acceleration_coeff (k := k) hc hY
  obtain ⟨hZBelow, hZAcc⟩ := transverse_laurent_acceleration_coeff (k := k) hc hZ
  obtain ⟨_, hXAcc⟩ := transverse_laurent_acceleration_coeff (k := k) hc hX
  have hYForce₀ : (D (D Y)).coeff (q - 3 * s) ≠ 0 := by
    rw [hYLead, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hY₀) hκ
  have hZForce₀ : (D (D Z)).coeff (q - 3 * s) ≠ 0 := by
    rw [hZLead, neg_ne_zero]
    exact mul_ne_zero hY₀ hκ
  have hqN : q = N := by
    by_contra hq
    have hAcc : (D (D Y)).coeff (q - 2 * N) ≠ 0 := by
      rw [hYAcc]
      exact transverse_acceleration_at_nonresonant_order_ne_zero (by dsimp only [q]; omega) hq hc₀ hY₀
    have hEqual := first_nonzero_coeff_index_unique hYBelow hAcc hYForce hYForce₀
    have hGe : r - 2 * N ≤ q - 3 * s := le_of_not_gt (fun h => hZForce₀ (hZBelow _ h))
    dsimp only [r, q] at hEqual hGe
    omega
  have hrN : r ≠ N := by dsimp only [r, q] at hqN ⊢; omega
  have hZAcc₀ : (D (D Z)).coeff (r - 2 * N) ≠ 0 := by
    rw [hZAcc]
    exact transverse_acceleration_at_nonresonant_order_ne_zero (by dsimp only [r]; omega) hrN hc₀ hZ₀
  have hZIndex := first_nonzero_coeff_index_unique hZBelow hZAcc₀ hZForce hZForce₀
  have hXIndex : p - 2 * N = -3 * s := by dsimp only [p, q, r] at hqN hZIndex ⊢; omega
  rw [hZIndex, hZLead] at hZAcc
  rw [hXIndex, hXLead] at hXAcc
  let U := (p : K) * ((p : K) - (N : K))
  let V := (r : K) * ((r : K) - (N : K))
  have hZero : c.coeff (-N) ^ 2 * (X.coeff p * Y.coeff q) * (U + V) = 0 := by
    dsimp only [U, V]
    linear_combination -Y.coeff q * hXAcc - B * hZAcc +
      c.coeff (-N) ^ 2 * ((r : K) * ((r : K) - (N : K))) * hSq
  have hUV : U + V = 0 := (mul_eq_zero.mp hZero).resolve_left
    (mul_ne_zero (pow_ne_zero _ hc₀) (mul_ne_zero hX₀ hY₀))
  have hpN₀ : 5 * p = N := by dsimp only [p, q, r] at hqN hZIndex ⊢; omega
  have hrN₀ : 5 * r = 6 * N := by dsimp only [q, r] at hqN hZIndex ⊢; omega
  have hpK : (5 : K) * (p : K) = (N : K) := by exact_mod_cast hpN₀
  have hrK : (5 : K) * (r : K) = 6 * (N : K) := by exact_mod_cast hrN₀
  have hFinal : (25 : K) * (U + V) = 2 * (N : K) ^ 2 := by
    calc
      _ = (5 * (p : K)) * (5 * (p : K) - 5 * (N : K)) +
          (5 * (r : K)) * (5 * (r : K) - 5 * (N : K)) := by dsimp only [U, V]; ring
      _ = _ := by rw [hpK, hrK]; ring
  rw [hUV, mul_zero] at hFinal
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hN.ne'))) hFinal.symm

end

end SaariVerification
