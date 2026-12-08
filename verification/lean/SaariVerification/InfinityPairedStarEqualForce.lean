import SaariVerification.InfinityPairedStarForce

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

set_option maxHeartbeats 6200000 in
/-- At equal limiting inner weights, the deviation from a scalar
triangle force starts above the polar orders of the exterior lengths. -/
theorem paired_star_equal_force_defect
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] {I J U : K}
    (c : K⸨X⸩) (c₀ C : K) (hc : LaurentTermAt c 0 c₀) (p : ℤ) (hp : p < 0)
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x : Fin 3 → K) (hX : ∀ i : Fin 3, LaurentTermAt (T.x i.succ) (2 * p) (x i))
    (hX₀ : LaurentTermAt (T.x 0) 0 ((T.x 0).coeff 0))
    (hω : LaurentTermAt T.angularRate (-3 * p) (T.angularRate.coeff (-3 * p)))
    (hOut : ∀ i : Fin 3, LaurentTermAt (T.w 0 i.succ) (-p) ((T.w 0 i.succ).coeff (-p)))
    (hInner : ∀ i j : Fin 3, LaurentTermAt (T.w i.succ j.succ) 0 ((T.w i.succ j.succ).coeff 0))
    (hCorrection : ∀ i j : Fin 3, i ≠ j →
      LaurentTermAt (T.w i.succ j.succ - HahnSeries.C C) (-p)
        ((T.w i.succ j.succ - HahnSeries.C C).coeff (-p))) :
    let D := scaledLaurentEuler c (0 : Derivation ℂ K K)
    let E (i : Fin 3) := D (D (T.x i.succ)) - HahnSeries.C (-3 * C ^ 3) * T.x i.succ
    ∀ i, LaurentTermAt (E i) p ((E i).coeff p) := by
  intro D E i
  let θ := T.angularRate
  let P (u : K⸨X⸩) := D u + θ * u
  let C₀ := (HahnSeries.C C : K⸨X⸩)
  have hConst : LaurentTermAt C₀ 0 C := LaurentTermAt.const C
  have hP : LaurentTermAt (P (P (T.x i.succ)) - D (D (T.x i.succ))) p 0 := by
    have h := covariant_acceleration_correction_order (k := ℂ) c (T.x i.succ) θ c₀ (x i)
      (θ.coeff (-3 * p)) (2 * p) (-3 * p) (by omega) hc (hX i) hω
    exact h.earlier (by omega)
  have hOuter : LaurentTermAt ((T.x 0 - T.x i.succ) * T.w i.succ 0 ^ 3) p 0 := by
    have h := ((hX₀.earlier (show 2 * p < 0 by omega)).sub (hX i)).mul (hOut i).cube
    rw [← T.symmetric i.succ 0] at h
    exact h.earlier (by omega)
  have hQuad (j : Fin 3) :
      LaurentTermAt ((T.x j.succ - T.x i.succ) * (T.w i.succ j.succ ^ 3 - C₀ ^ 3)) p
        (((T.x j.succ - T.x i.succ) * (T.w i.succ j.succ ^ 3 - C₀ ^ 3)).coeff p) := by
    by_cases h : i = j
    · subst j
      rw [sub_self, zero_mul]
      exact LaurentTermAt.of_coeffs (fun _ _ => HahnSeries.coeff_zero)
    let W := T.w i.succ j.succ
    have hW := hInner i j
    have hSum := (hW.sq.add (hW.mul hConst)).add hConst.sq
    simp only [mul_zero, add_zero] at hSum
    have he : W ^ 3 - C₀ ^ 3 = (W - C₀) * (W ^ 2 + W * C₀ + C₀ ^ 2) := by ring
    have he' := (hCorrection i j h).mul hSum
    change LaurentTermAt ((W - C₀) * (W ^ 2 + W * C₀ + C₀ ^ 2)) (-p + 0) _ at he'
    rw [← he, add_zero] at he'
    have ht := ((hX j).sub (hX i)).mul he'
    rw [show 2 * p + -p = p by omega] at ht
    exact ⟨ht.lower, rfl⟩
  have hSum := LaurentTermAt.finset_sum Finset.univ (fun j _ => hQuad j)
  have hCenter : (∑ j : Fin 3, T.x j.succ) = -T.x 0 := by
    have h := T.centered_x
    rw [Fin.sum_univ_succ] at h
    exact eq_neg_of_add_eq_zero_right h
  have hInnerEq : (∑ j : Fin 3, (T.x j.succ - T.x i.succ) * T.w i.succ j.succ ^ 3) =
      (∑ j : Fin 3, (T.x j.succ - T.x i.succ) * (T.w i.succ j.succ ^ 3 - C₀ ^ 3)) +
        C₀ ^ 3 * (-T.x 0 - 3 * T.x i.succ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hCenter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hE : E i = (T.x 0 - T.x i.succ) * T.w i.succ 0 ^ 3 +
        (∑ j : Fin 3, (T.x j.succ - T.x i.succ) * (T.w i.succ j.succ ^ 3 - C₀ ^ 3)) -
        C₀ ^ 3 * T.x 0 - (P (P (T.x i.succ)) - D (D (T.x i.succ))) := by
    have he : P (P (T.x i.succ)) = _ := T.acceleration_x i.succ
    rw [Fin.sum_univ_succ, hInnerEq] at he
    dsimp only [E, C₀]
    rw [map_mul, map_neg, map_ofNat, map_pow]
    linear_combination he
  have hPlus₀ := (hConst.cube.mul hX₀).earlier (show p < 3 * 0 + 0 by omega)
  have ht := ((hOuter.add hSum).sub hPlus₀).sub hP
  rw [hE]
  exact ⟨ht.lower, rfl⟩

end SaariVerification.LaurentCircularNewtonianSystem
