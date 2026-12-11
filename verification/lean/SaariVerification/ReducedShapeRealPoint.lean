import SaariVerification.ReducedShapePointExtension

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6000000 in
/-- A real collision-free signed-distance point of the closure lifts to
its centered reference-edge coordinates up to one transverse reflection. -/
theorem signedDistance_realShape_point_extends {i j : ι} (hij : i ≠ j) (hc : q.IsCentered) {t₀ : ℝ}
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (x y : ι → ℝ) (hx : ∑ k, x k = 0) (hy : ∑ k, y k = 0)
    (hxij : x i - x j = newtonDistance x y i j) (hyij : y i = y j)
    (hMoment : inertia x y = q.moment t₀)
    (hDistinct : ∀ a b, a ≠ b → (x a, y a) ≠ (x b, y b))
    (ev : q.SignedDistanceCoordinateRing →ₐ[ℂ] ℂ)
    (hEv : ∀ e : ι × ι, ev (q.signedCoordinate e) = (newtonDistance x y e.1 e.2 : ℂ)) :
    ∃ ev' : q.reducedShapeRing i j →ₐ[ℂ] ℂ, ∃ σ : ℝ, σ ^ 2 = 1 ∧
      (∀ k, ev' (q.shapeX i j k) = (x k : ℂ)) ∧
      (∀ k, ev' (q.shapeY i j k) = ((σ * y k : ℝ) : ℂ)) ∧
      (∀ e : ι × ι, ev' (q.shapeReciprocal i j e) = (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ)) := by
  classical
  have hDistance (a b : ι) (hab : a ≠ b) : (newtonDistance x y a b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (newtonDistance_pos _ _ _ _ (hDistinct a b hab)).ne'
  obtain ⟨ev', he⟩ := q.signedDistance_point_extends_to_reducedShape hij hc hI ev
    (fun a b hab => by rw [hEv]; exact hDistance a b hab)
  have hBase (p : q.SignedDistanceCoordinateRing) : ev' (q.signedDistancesToReducedShape hij p) = ev p :=
    DFunLike.congr_fun he p
  have hW (e : ι × ι) : ev' (q.shapeReciprocal i j e) = (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ) := by
    obtain ⟨a, b⟩ := e
    by_cases hab : a = b
    · subst b
      simp [newtonDistance_self]
    · have h := congrArg ev' (q.shapeReciprocal_inverse hij a b hab)
      simp only [map_mul, map_one, ← q.signedDistancesToReducedShape_X hij, hBase, hEv] at h
      rw [Complex.ofReal_inv]
      exact eq_inv_of_mul_eq_one_right h
  have hCard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hX (k : ι) : ev' (q.shapeX i j k) = (x k : ℂ) := by
    have hDot := distance_dot_sum x y hx hy i j k
    conv_rhs at hDot => rw [hxij, hyij, sub_self, mul_zero, add_zero]
    have hDot' : ev (q.distanceDotSum i j k) =
        2 * (Fintype.card ι : ℂ) * ((x k : ℂ) * (newtonDistance x y i j : ℂ)) := by
      simp only [distanceDotSum, map_sum, map_add, map_sub, map_pow, hEv, ← Complex.ofReal_pow,
        newtonDistance_sq]
      simpa only [Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast] using congrArg (fun z : ℝ => (z : ℂ)) hDot
    have h := congrArg ev' (q.shapeX_times_card_eq hij hc k)
    simp only [map_mul, ev'.commutes, hBase, hW, hDot', Complex.ofReal_inv] at h
    let d := (newtonDistance x y i j : ℂ)
    have hCancel : (2 * (Fintype.card ι : ℂ) * ((x k : ℂ) * d)) * d⁻¹ =
        2 * (Fintype.card ι : ℂ) * (x k : ℂ) := by
      calc
        _ = 2 * (Fintype.card ι : ℂ) * (x k : ℂ) * (d * d⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (hDistance i j hij), mul_one]
    rw [hCancel] at h
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hCard) h
  have hYsq (k : ι) : ev' (q.shapeY i j k) ^ 2 = (y k : ℂ) ^ 2 := by
    have hNorm := distance_norm_sum x y hx hy k
    rw [hMoment] at hNorm
    have hNorm' : ev (q.distanceNormSum t₀ k) =
        (Fintype.card ι : ℂ) * ((x k : ℂ) ^ 2 + (y k : ℂ) ^ 2) := by
      simp only [distanceNormSum, map_sum, map_sub, map_pow, ev.commutes, hEv,
        ← Complex.ofReal_pow, newtonDistance_sq]
      simpa only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast] using congrArg (fun z : ℝ => (z : ℂ)) hNorm
    have h := congrArg ev' (q.shapeNorm_times_card_eq hij hc hI k)
    simp only [map_mul, map_add, map_pow, ev'.commutes, hBase, hNorm', hX] at h
    exact add_left_cancel (mul_left_cancel₀ hCard h)
  have hDiff (k l : ι) : (ev' (q.shapeY i j k) - ev' (q.shapeY i j l)) ^ 2 =
      ((y k : ℂ) - (y l : ℂ)) ^ 2 := by
    have h := congrArg ev' (q.squared_signedDistancesToReducedShape_X hij (k, l))
    rw [hBase, map_pow, hEv, ← Complex.ofReal_pow, newtonDistance_sq] at h
    simp only [shapeSquaredDistance, map_add, map_pow, map_sub, hX, squaredDistance,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub] at h
    exact add_left_cancel h.symm
  have hPair (k l : ι) : ev' (q.shapeY i j k) * ev' (q.shapeY i j l) = (y k : ℂ) * (y l : ℂ) := by
    linear_combination (1 / 2 : ℂ) * (hYsq k + hYsq l - hDiff k l)
  by_cases hNonzero : ∃ k, y k ≠ 0
  · obtain ⟨l, hl⟩ := hNonzero
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hYsq l) with h | h
    · refine ⟨ev', 1, by norm_num, hX, fun k => ?_, hW⟩
      have h' := hPair k l
      rw [h] at h'
      simpa only [one_mul] using mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hl) h'
    · refine ⟨ev', -1, by norm_num, hX, fun k => ?_, hW⟩
      have h' := hPair k l
      rw [h, mul_neg, ← neg_mul] at h'
      simpa only [neg_one_mul, Complex.ofReal_neg] using
        neg_eq_iff_eq_neg.mp (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hl) h')
  · push_neg at hNonzero
    refine ⟨ev', 1, by norm_num, hX, fun k => ?_, hW⟩
    have h := hYsq k
    rw [hNonzero k, Complex.ofReal_zero, zero_pow (by decide)] at h
    simpa only [one_mul, hNonzero k, Complex.ofReal_zero] using pow_eq_zero h

end

end SaariVerification.NewtonianTrajectory
