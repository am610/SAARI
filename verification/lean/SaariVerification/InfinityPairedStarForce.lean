import SaariVerification.InfinityPairedStarCoefficients
import SaariVerification.InfinityPairedStarCentered

namespace SaariVerification.LaurentCircularNewtonianSystem

open scoped BigOperators LaurentSeries

variable {K : Type*} [Field K] [CharZero K] {I J U : K}

set_option maxHeartbeats 2200000 in
private theorem triangle_inner_force_coeff
    {D : K⸨X⸩ → K⸨X⸩} (T : LaurentCircularNewtonianSystem K D I J U)
    (X : Fin 3 → K⸨X⸩) (x C : Fin 3 → K) (p : ℤ)
    (hX : ∀ i, LaurentTermAt (X i) p (x i))
    (hW : ∀ a b, LaurentTermAt (T.w a b) 0 ((T.w a b).coeff 0))
    (h0 : (T.w 1 2).coeff 0 = C 0) (h1 : (T.w 2 3).coeff 0 = C 1) (h2 : (T.w 1 3).coeff 0 = C 2)
    (i : Fin 3) :
    LaurentTermAt (∑ j, (X j - X i) * T.w i.succ j.succ ^ 3) p
      (triangleWeightedForce (fun j => C j ^ 3) x i) := by
  have h := LaurentTermAt.finset_sum Finset.univ (fun j _ =>
    ((hX j).sub (hX i)).mul ((hW i.succ j.succ).cube))
  simp only [mul_zero, add_zero] at h
  refine ⟨h.lower, h.coeff.trans ?_⟩
  simp only [Fin.sum_univ_three]
  have hIndex : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i
  rcases hIndex with rfl | rfl | rfl
  · change (x 0 - x 0) * _ + (x 1 - x 0) * (T.w 1 2).coeff 0 ^ 3 +
      (x 2 - x 0) * (T.w 1 3).coeff 0 ^ 3 = _
    simp only [sub_self, zero_mul, zero_add, h0, h2]
    rfl
  · change (x 0 - x 1) * (T.w 2 1).coeff 0 ^ 3 + (x 1 - x 1) * _ +
      (x 2 - x 1) * (T.w 2 3).coeff 0 ^ 3 = _
    simp only [sub_self, zero_mul, add_zero, T.symmetric 2 1, h0, h1]
    rfl
  · change (x 0 - x 2) * (T.w 3 1).coeff 0 ^ 3 + (x 1 - x 2) * (T.w 3 2).coeff 0 ^ 3 +
      (x 2 - x 2) * _ = _
    simp only [sub_self, zero_mul, add_zero, T.symmetric 3 1, T.symmetric 3 2, h1, h2]
    exact add_comm _ _

set_option maxHeartbeats 4200000 in
/-- The leading large column of a polar star is a centered triangle
eigenvector. The small column has the same multiplier when the outer
forces start above its leading order. -/
theorem paired_star_inner_force_multipliers
    (c : K⸨X⸩) (a : K) (hc : LaurentTermAt c 0 a) (p m : ℤ)
    (hp : p < 0) (hm : 0 < m) [Algebra ℂ K]
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation ℂ K K)) I J U)
    (x y C : Fin 3 → K)
    (hX : ∀ i : Fin 3, LaurentTermAt (T.x i.succ) p (x i))
    (hX₀ : LaurentTermAt (T.x 0) 0 ((T.x 0).coeff 0))
    (hY : ∀ i : Fin 3, LaurentTermAt (T.y i.succ + 1 / 3) (-p) (y i))
    (hYReg : ∀ i, LaurentTermAt (T.y i) 0 ((T.y i).coeff 0))
    (hω : LaurentTermAt T.angularRate (3 * m) (T.angularRate.coeff (3 * m)))
    (hOutside : ∀ i : Fin 3, LaurentTermAt (T.w 0 i.succ) m ((T.w 0 i.succ).coeff m))
    (hW : ∀ i j, LaurentTermAt (T.w i j) 0 ((T.w i j).coeff 0))
    (h0 : (T.w 1 2).coeff 0 = C 0) (h1 : (T.w 2 3).coeff 0 = C 1) (h2 : (T.w 1 3).coeff 0 = C 2) :
    (∀ i, triangleWeightedForce (fun j => C j ^ 3) x i = ((p : K) * a) ^ 2 * x i) ∧
    (-p < 3 * m → ∀ i, triangleWeightedForce (fun j => C j ^ 3) y i = ((p : K) * a) ^ 2 * y i) := by
  let D := scaledLaurentEuler c (0 : Derivation ℂ K K)
  let θ := T.angularRate
  let P (u : K⸨X⸩) := D u + θ * u
  let M (u : K⸨X⸩) := D u + (-θ) * u
  have hSym (i : Fin 3) : LaurentTermAt (T.w i.succ 0) m ((T.w 0 i.succ).coeff m) := by
    rw [T.symmetric i.succ 0]
    exact hOutside i
  have hInvThird : D (1 / 3 : K⸨X⸩) = 0 := by
    have h := LaurentTermAt.derivative_const c (1 / 3 : K)
    change D (HahnSeries.C (1 / 3 : K)) = 0 at h
    simpa only [map_div₀, map_one, map_ofNat] using h
  have hAdd (u : K⸨X⸩) : D (D (u + 1 / 3)) = D (D u) := by
    have he : D (u + 1 / 3) = D u := by
      letI : Module ℂ K⸨X⸩ := Algebra.toModule
      rw [map_add, hInvThird, add_zero]
    rw [he]
  constructor
  · intro i
    have hInner := triangle_inner_force_coeff T (T.x ∘ Fin.succ) x C p hX hW h0 h1 h2 i
    have hExt := (((hX₀.earlier hp).sub (hX i)).mul (hSym i).cube).earlier
      (show p < p + 3 * m by omega)
    have hF := hExt.add hInner
    have hEq : P (P (T.x i.succ)) = _ := T.acceleration_x i.succ
    rw [Fin.sum_univ_succ] at hEq
    simp only [Function.comp_apply] at hF
    rw [← hEq] at hF
    have hDiff := covariant_acceleration_correction_order (k := ℂ) c (T.x i.succ) θ a (x i)
      (θ.coeff (3 * m)) p (3 * m) (by omega) hc (hX i) hω
    have he := hF.sub (hDiff.earlier (show p < p + 3 * m by omega))
    have hL := ((hX i).derivative_over (k := ℂ) hc).derivative_over (k := ℂ) hc
    change LaurentTermAt (P (P (T.x i.succ)) - (P (P (T.x i.succ)) - D (D (T.x i.succ)))) p _ at he
    rw [sub_sub_cancel] at he
    simp only [add_zero, zero_add, sub_zero] at hL he
    have h := he.coeff.symm.trans hL.coeff
    linear_combination h
  · intro hThreshold i
    let Y (i : Fin 3) := T.y i.succ + 1 / 3
    have hInner := triangle_inner_force_coeff T Y y C (-p) hY hW h0 h1 h2 i
    have hExt := (((hYReg 0).sub (hYReg i.succ)).mul (hSym i).cube).earlier
      (show -p < 0 + 3 * m by omega)
    have hF := hExt.add hInner
    have hEq : M (M (T.y i.succ)) = _ := T.acceleration_y i.succ
    rw [Fin.sum_univ_succ] at hEq
    have hEq' : (∑ j, (Y j - Y i) * T.w i.succ j.succ ^ 3) =
        ∑ j : Fin 3, (T.y j.succ - T.y i.succ) * T.w i.succ j.succ ^ 3 := by
      simp only [Y, add_sub_add_right_eq_sub]
    rw [hEq', ← hEq] at hF
    have hDiff := covariant_acceleration_correction_order (k := ℂ) c (T.y i.succ) (-θ) a
      ((T.y i.succ).coeff 0) (-(θ.coeff (3 * m))) 0 (3 * m) (by omega) hc (hYReg i.succ) hω.neg
    have he := hF.sub (hDiff.earlier (show -p < 0 + 3 * m by omega))
    have hL := ((hY i).derivative_over (k := ℂ) hc).derivative_over (k := ℂ) hc
    change LaurentTermAt (M (M (T.y i.succ)) - (M (M (T.y i.succ)) - D (D (T.y i.succ)))) (-p) _ at he
    change LaurentTermAt (D (D (T.y i.succ + 1 / 3))) _ _ at hL
    rw [sub_sub_cancel] at he
    rw [hAdd] at hL
    simp only [add_zero, zero_add, sub_zero] at hL he
    have h := he.coeff.symm.trans hL.coeff
    push_cast at h
    linear_combination h

end SaariVerification.LaurentCircularNewtonianSystem
