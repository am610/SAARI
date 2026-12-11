import SaariVerification.InfinityPairedStarTime
import SaariVerification.FiniteAlternatingPathInfinityTerms

namespace SaariVerification

open scoped LaurentSeries BigOperators

namespace LaurentTermAt

variable {K : Type*} [Field K] {f c : K⸨X⸩} {p q : ℤ} {a b : K}

theorem weaken (hf : LaurentTermAt f p a) (h : q ≤ p) : LaurentTermAt f q (f.coeff q) :=
  LaurentTermAt.of_coeffs fun _ hl => (hf.earlier (hl.trans_le h)).coeff

theorem derivative_over {k : Type*} [Field k] [Algebra k K]
    (hf : LaurentTermAt f p a) (hc : LaurentTermAt c q b) :
    LaurentTermAt (scaledLaurentEuler c (0 : Derivation k K K) f) (p + q)
      (b * ((p : K) * a)) := by
  have he : scaledLaurentEuler c (0 : Derivation k K K) f = pathLaurentDerivative c f := by
    simp only [scaledLaurentEuler_apply]
    rfl
  rw [he]
  exact hf.derivative hc

end LaurentTermAt

namespace LaurentCircularNewtonianSystem

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {I J U : K}

private theorem gauge_velocity (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule)
    (h θ u : K⸨X⸩) (hh : h ≠ 0) :
    D (h * u) + (θ - D h / h) * (h * u) = h * (D u + θ * u) := by
  letI : Module k K⸨X⸩ := Algebra.toModule
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, sub_mul, div_mul_eq_mul_div, mul_comm h u]
  field_simp
  ring

/-- Reciprocal rescaling of the two circular columns transports the
Newton equations, with the logarithmic derivative subtracted from
the angular rate. -/
noncomputable def gauge (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule)
    (S : LaurentCircularNewtonianSystem K D I J U) (h : K⸨X⸩) (hh : h ≠ 0) :
    LaurentCircularNewtonianSystem K D I J U := by
  letI : Module k K⸨X⸩ := Algebra.toModule
  let θ := S.angularRate - D h / h
  let X (i : Fin 4) := h * S.x i
  let Y (i : Fin 4) := h⁻¹ * S.y i
  have hVel (u : K⸨X⸩) : D (h * u) + θ * (h * u) = h * (D u + S.angularRate * u) :=
    gauge_velocity D h S.angularRate u hh
  have hInv : -S.angularRate - D h⁻¹ / h⁻¹ = -θ := by
    rw [D.leibniz_inv, smul_eq_mul]
    dsimp only [θ]
    field_simp
    ring
  have hVelInv (u : K⸨X⸩) :
      D (h⁻¹ * u) + (-θ) * (h⁻¹ * u) = h⁻¹ * (D u + (-S.angularRate) * u) := by
    rw [← hInv]
    exact gauge_velocity D h⁻¹ (-S.angularRate) u (inv_ne_zero hh)
  have hCancel (u v : K⸨X⸩) : (h * u) * (h⁻¹ * v) = u * v := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hh, one_mul]
  refine {
    x := X
    y := Y
    w := S.w
    angularRate := θ
    symmetric := S.symmetric
    diagonal := S.diagonal
    reciprocal_nonzero := S.reciprocal_nonzero
    square := ?_
    acceleration_x := ?_
    acceleration_y := ?_
    centered_x := ?_
    centered_y := ?_
    moment := ?_
    angular := ?_
    potential := S.potential }
  · intro a b hab
    change (h * S.x a - h * S.x b) * (h⁻¹ * S.y a - h⁻¹ * S.y b) = _
    rw [← mul_sub, ← mul_sub, hCancel, S.square a b hab]
  · intro a
    change D (D (h * S.x a) + θ * (h * S.x a)) + θ * (D (h * S.x a) + θ * (h * S.x a)) = _
    have ha : D (D (S.x a) + S.angularRate * S.x a) +
        S.angularRate * (D (S.x a) + S.angularRate * S.x a) = _ := S.acceleration_x a
    rw [hVel, hVel, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [X, ← mul_sub, mul_assoc]
  · intro a
    change D (D (h⁻¹ * S.y a) + (-θ) * (h⁻¹ * S.y a)) +
      (-θ) * (D (h⁻¹ * S.y a) + (-θ) * (h⁻¹ * S.y a)) = _
    have ha : D (D (S.y a) + (-S.angularRate) * S.y a) +
        (-S.angularRate) * (D (S.y a) + (-S.angularRate) * S.y a) = _ := S.acceleration_y a
    rw [hVelInv, hVelInv, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [Y, ← mul_sub, mul_assoc]
  · simp only [X, ← Finset.mul_sum, S.centered_x, mul_zero]
  · simp only [Y, ← Finset.mul_sum, S.centered_y, mul_zero]
  · simpa only [X, Y, hCancel] using S.moment
  · simpa only [X, Y, hVel, hVelInv, hCancel] using S.angular

theorem gauge_edge (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule)
    (S : LaurentCircularNewtonianSystem K D I J U) (h : K⸨X⸩) (hh : h ≠ 0) (e : Fin 6) :
    (S.gauge D h hh).edge e = S.edge e := rfl

set_option maxHeartbeats 2200000 in
/-- In a circular frame where the outer minus coordinate is fixed to
one, the angular rate vanishes to the order of the exterior forces. -/
theorem exterior_gauge_angular_order
    [CharZero K] (c : K⸨X⸩) (m : ℤ) (hm : 0 < m) (c₀ : K)
    (hc : LaurentTermAt c 0 c₀) (hc₀ : c₀ ≠ 0)
    (T : LaurentCircularNewtonianSystem K (scaledLaurentEuler c (0 : Derivation k K K)) I J U)
    (hOne : T.y 0 = 1) (hRate : LaurentTermAt T.angularRate 0 0)
    (hyTerm : ∀ a, LaurentTermAt (T.y a) 0 ((T.y a).coeff 0))
    (hOutside : ∀ a, LaurentTermAt (T.w 0 a) m ((T.w 0 a).coeff m)) :
    LaurentTermAt T.angularRate (3 * m) (T.angularRate.coeff (3 * m)) := by
  let D := scaledLaurentEuler c (0 : Derivation k K K)
  apply LaurentTermAt.of_coeffs
  intro l hl
  by_contra hl₀
  let θ := T.angularRate
  have hθ : θ ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hl₀
  let d := θ.order
  have hd : 0 < d := hRate.strict_of_zero hθ
  have hdl : d ≤ l := le_of_not_gt fun h => hl₀ (HahnSeries.coeff_eq_zero_of_lt_order h)
  have hL := (LaurentTermAt.of_series θ).neg.derivative_over (k := k) hc
  rw [add_zero] at hL
  have hQ : LaurentTermAt ((-θ) * (-θ)) d 0 := ((LaurentTermAt.of_series θ).neg.mul
    (LaurentTermAt.of_series θ).neg).earlier (by omega)
  have hLeft := hL.add hQ
  have hEq : D (-θ) + (-θ) * (-θ) = ∑ a, (T.y a - T.y 0) * T.w 0 a ^ 3 := by
    have h := T.acceleration_y 0
    change D (D (T.y 0) + (-θ) * T.y 0) + (-θ) * (D (T.y 0) + (-θ) * T.y 0) = _ at h
    have hDOne : D 1 = 0 := by
      simpa only [HahnSeries.single_zero_one] using (LaurentTermAt.derivative_const c (1 : K))
    simpa only [hOne, hDOne, mul_one, zero_add] using h
  have hForce := LaurentTermAt.finset_sum Finset.univ (fun a _ =>
    ((hyTerm a).sub (hyTerm 0)).mul ((hOutside a).cube))
  simp only [zero_add] at hForce
  change LaurentTermAt (∑ a, (T.y a - T.y 0) * T.w 0 a ^ 3) (3 * m) _ at hForce
  rw [← hEq] at hForce
  have he := hLeft.coeff.symm.trans (hForce.earlier (show d < 3 * m by omega)).coeff
  simp only [add_zero] at he
  exact mul_ne_zero hc₀ (mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hd))
    (neg_ne_zero.mpr (HahnSeries.leadingCoeff_ne_iff.mpr hθ))) he

end LaurentCircularNewtonianSystem

end SaariVerification
