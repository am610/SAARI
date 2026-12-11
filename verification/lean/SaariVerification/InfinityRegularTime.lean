import SaariVerification.InfinityLaurentSystem
import SaariVerification.InfinityTransverseForceComparison

namespace SaariVerification

open scoped LaurentSeries BigOperators

set_option maxHeartbeats 4000000 in
/-- A place at infinity with bounded reciprocals has a regular Euler
time factor and regular frame angular rate, provided both circular
columns have a coordinate of maximal pole order. -/
theorem LaurentCircularNewtonianSystem.regular_time_and_angular_of_bounded_reciprocals
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (x y : Fin 4 → K) (hX : ∀ i, LaurentTermAt (S.x i) p (x i)) (hY : ∀ i, LaurentTermAt (S.y i) p (y i))
    (a b : Fin 4) (ha : x a ≠ 0) (hb : y b ≠ 0)
    (hW : ∀ i l, LaurentTermAt (S.w i l) 0 ((S.w i l).coeff 0)) :
    0 ≤ j ∧ ∀ l < 0, S.angularRate.coeff l = 0 := by
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  let ω := S.angularRate
  let P (u : K⸨X⸩) := D u + ω * u
  let M (u : K⸨X⸩) := D u + (-ω) * u
  have hFx (l : ℤ) (hl : l < p) : (P (P (S.x a))).coeff l = 0 := by
    have h : P (P (S.x a)) = _ := S.acceleration_x a
    rw [h]
    have hTerm := laurent_newton_force_term S.x S.w p 0 x (fun i l => (S.w i l).coeff 0) hX hW a
    simp only [mul_zero, add_zero] at hTerm
    exact (hTerm.earlier hl).coeff
  have hFy (l : ℤ) (hl : l < p) : (M (M (S.y b))).coeff l = 0 := by
    have h : M (M (S.y b)) = _ := S.acceleration_y b
    rw [h]
    have hTerm := laurent_newton_force_term S.y S.w p 0 y (fun i l => (S.w i l).coeff 0) hY hW b
    simp only [mul_zero, add_zero] at hTerm
    exact (hTerm.earlier hl).coeff
  have hBound (l : ℤ) (hl : l < min 0 j) : ω.coeff l = 0 := by
    by_cases hz : ω = 0
    · rw [hz, HahnSeries.coeff_zero]
    by_contra hNZ
    let d := ω.order
    have hd : d ≤ l := le_of_not_gt (fun h => hNZ (HahnSeries.coeff_eq_zero_of_lt_order h))
    have hD (u : K⸨X⸩) (q : ℤ) (h : ∀ m < q, u.coeff m = 0) :
        ∀ m < q + j, (D u).coeff m = 0 := by
      simpa only [D, sub_neg_eq_add] using (transverse_laurent_velocity_coeff (k := k) (c := c) (s := -j)
        (by simpa only [neg_neg] using hc) h).1
    have he := (singular_angular_acceleration_coeff D j d (by omega) hD ω
      (fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h) (S.x a) p
      (fun _ h => ((hX a).earlier h).coeff)).2
    change (P (P (S.x a))).coeff (p + 2 * d) = _ at he
    rw [hFx _ (by omega), (hX a).coeff] at he
    exact mul_ne_zero (pow_ne_zero 2 (HahnSeries.coeff_order_ne_zero hz)) ha he.symm
  have hj : 0 ≤ j := by
    by_contra! hn
    have hω (l : ℤ) (hl : l < j) : ω.coeff l = 0 := hBound l (by omega)
    have hNeg (l : ℤ) (hl : l < j) : (-ω).coeff l = 0 := by rw [HahnSeries.coeff_neg, hω l hl, neg_zero]
    have hx := (transverse_angular_acceleration_coeff (k := k) hc hω (fun _ h => ((hX a).earlier h).coeff)).2
    have hy := (transverse_angular_acceleration_coeff (k := k) hc hNeg (fun _ h => ((hY b).earlier h).coeff)).2
    change (P (P (S.x a))).coeff (p + 2 * j) = _ at hx
    change (M (M (S.y b))).coeff (p + 2 * j) = _ at hy
    rw [hFx _ (by omega), (hX a).coeff] at hx
    rw [hFy _ (by omega), (hY b).coeff, HahnSeries.coeff_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hy
    exact opposite_angular_roots_inconsistent p j hp hn.le (c.coeff j) (ω.coeff j) hc₀
      ((mul_eq_zero.mp hx.symm).resolve_right ha) ((mul_eq_zero.mp hy.symm).resolve_right hb)
  exact ⟨hj, fun l hl => hBound l (by omega)⟩

set_option maxHeartbeats 5600000 in
/-- With bounded reciprocals and adjacent maximal poles, the third edge
from the common endpoint also has a pole. -/
theorem LaurentCircularNewtonianSystem.third_pole_of_adjacent_leading_columns
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (c : K⸨X⸩) (p j : ℤ) (hp : p < 0)
    (hc : ∀ l < j, c.coeff l = 0) (hc₀ : c.coeff j ≠ 0)
    {I J U : K} (S : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (v w : K) (hv : v ≠ 0) (hw : w ≠ 0)
    (hX : ∀ i, LaurentTermAt (S.x i) p (![0, v, -v, 0] i))
    (hY : ∀ i, LaurentTermAt (S.y i) p (![-3 * w, w, w, w] i))
    (hW : ∀ i l, LaurentTermAt (S.w i l) 0 ((S.w i l).coeff 0))
    (h₁ : (S.w 0 1).coeff 0 = 0) (h₂ : (S.w 0 2).coeff 0 = 0) :
    (S.edge 2).order < 0 := by
  obtain ⟨hj, hAngular⟩ := S.regular_time_and_angular_of_bounded_reciprocals (k := k) c p j hp hc hc₀
    _ _ hX hY 1 1 hv hw hW
  let ω := S.angularRate
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  let M (u : K⸨X⸩) := D u + (-ω) * u
  let y : Fin 4 → K := ![-3 * w, w, w, w]
  let W (a b : Fin 4) := (S.w a b).coeff 0
  have hc' (l : ℤ) (hl : l < 0) : c.coeff l = 0 := hc l (hl.trans_le hj)
  have hω' (l : ℤ) (hl : l < 0) : (-ω).coeff l = 0 := by rw [HahnSeries.coeff_neg, hAngular l hl, neg_zero]
  have hGain (i : Fin 4) :
      ((p : K) * c.coeff 0 - ω.coeff 0) ^ 2 * y i =
        ∑ l, (y l - y i) * W i l ^ 3 := by
    have hL := (transverse_angular_acceleration_coeff (k := k) hc' hω'
      (fun _ hl => ((hY i).earlier hl).coeff)).2
    have hR := laurent_newton_force_term S.y S.w p 0 y W hY hW i
    simp only [mul_zero, add_zero, Int.cast_zero, HahnSeries.coeff_neg, ← sub_eq_add_neg, ← pow_two] at hL hR
    change (M (M (S.y i))).coeff p = _ at hL
    have hAccel : M (M (S.y i)) = _ := S.acceleration_y i
    rw [hAccel, hR.coeff, (hY i).coeff] at hL
    exact hL.symm
  have hSym : W 1 0 = 0 := by
    change (S.w 1 0).coeff 0 = 0
    rw [S.symmetric 1 0, h₁]
  have hOne := hGain 1
  simp [Fin.sum_univ_four, y, hSym] at hOne
  have hGainZero := hOne.resolve_right hw
  have hZero := hGain 0
  rw [hGainZero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hZero
  have h₀₃ : W 0 3 = 0 := by
    have hForce : (w + 3 * w) * W 0 3 ^ 3 = 0 := by
      simpa [Fin.sum_univ_four, y, W, h₁, h₂] using hZero.symm
    have hDiff : w + 3 * w ≠ 0 := by
      have h : w + 3 * w = 4 * w := by ring
      rw [h]
      exact mul_ne_zero (by norm_num) hw
    exact pow_eq_zero ((mul_eq_zero.mp hForce).resolve_left hDiff)
  have hW₀ : S.w 0 3 ≠ 0 := S.reciprocal_nonzero 0 3 (by decide)
  have hpos : 0 < (S.w 0 3).order := by
    have hBound := (hW 0 3).lower
    rw [← HahnSeries.order_eq_orderTop_of_ne hW₀, WithTop.coe_le_coe] at hBound
    exact lt_of_le_of_ne hBound (fun h => HahnSeries.coeff_order_ne_zero hW₀ (h ▸ h₀₃))
  have hLead := LaurentTermAt.of_series (S.w 0 3)
  have hCoeff := HahnSeries.leadingCoeff_ne_iff.mpr hW₀
  change ((S.w 0 3)⁻¹).order < 0
  rw [(hLead.inv hCoeff).order_eq (inv_ne_zero hCoeff)]
  exact neg_lt_zero.mpr hpos

end SaariVerification
