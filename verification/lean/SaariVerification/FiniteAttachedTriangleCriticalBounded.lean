import SaariVerification.FiniteAttachedTriangleCriticalGrowth

/-!
For bounded divided end coordinates, the reciprocal sum first cancels
among the three triangle edges. Their force on the attachment has a
nonzero leading coefficient and fixes the remaining pole order.
-/

namespace SaariVerification.CriticalAttachedTriangleLaurentData

open LaurentTermAt
open scoped LaurentSeries

noncomputable section

private theorem inverse_cube_difference_ne_zero {K : Type*} [Field K] [CharZero K]
    (U V T : K) (hU : U ≠ 0) (hV : V ≠ 0) (hT : T ≠ 0)
    (hTriangle : T ^ 2 = 2 * (U ^ 2 + V ^ 2))
    (hPotential : U⁻¹ + V⁻¹ + T⁻¹ = 0) : U⁻¹ ^ 3 - V⁻¹ ^ 3 ≠ 0 := by
  intro hEqual
  have hCube : U ^ 3 = V ^ 3 := by
    apply inv_injective
    simpa only [inv_pow] using sub_eq_zero.mp hEqual
  have hProduct (a : K) (ha : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hPot : (U + V) * T = -(U * V) := by
    have he := congrArg (fun x : K => U * V * T * x) hPotential
    simp only [mul_zero] at he
    calc
      _ = (U * V * T * U⁻¹ + U * V * T * V⁻¹) := by
        linear_combination -(V * T) * hProduct U hU - U * T * hProduct V hV
      _ = _ := by linear_combination he - U * V * hProduct T hT
  have hIdentity : 2 * (U + V) ^ 2 * (U ^ 2 + V ^ 2) = U ^ 2 * V ^ 2 := by
    have h := congrArg (fun x : K => x ^ 2) hPot
    change ((U + V) * T) ^ 2 = (-(U * V)) ^ 2 at h
    rw [mul_pow, neg_sq, mul_pow, hTriangle] at h
    linear_combination h
  by_cases hUV : U = V
  · have h : (15 : K) * U ^ 4 = 0 := by rw [← hUV] at hIdentity; linear_combination hIdentity
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hU) h
  have hFactor : (U - V) * (U ^ 2 + U * V + V ^ 2) = 0 := by linear_combination hCube
  have hSum := (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hUV)
  have hSq : (U + V) ^ 2 = U * V := by linear_combination hSum
  have hOther : U ^ 2 + V ^ 2 = -(U * V) := by linear_combination hSum
  have h : (3 : K) * (U * V) ^ 2 = 0 := by
    rw [hSq, hOther] at hIdentity
    linear_combination -hIdentity
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hU hV)) h

variable {K : Type*} [Field K] [CharZero K] (S : CriticalAttachedTriangleLaurentData K)

set_option maxHeartbeats 5700000 in
/-- With bounded divided end coordinates, the attachment grows faster
than the three triangle lengths and has a fixed pole order. -/
theorem bounded_end_pole_order (ha : S.a.order = 0) (hDiff : (S.b - S.a).order = 0) :
    4 * S.τ.order = -3 * S.N ∧
      S.u.leadingCoeff⁻¹ + S.v.leadingCoeff⁻¹ + S.σ.leadingCoeff⁻¹ = 0 ∧
      S.u.leadingCoeff⁻¹ ^ 3 - S.v.leadingCoeff⁻¹ ^ 3 ≠ 0 := by
  let U := S.u.leadingCoeff
  let V := S.v.leadingCoeff
  let T := S.σ.leadingCoeff
  let k := S.u.order
  have hN := S.positive
  have hb : S.b.order = 0 := S.equal_end_orders.symm.trans ha
  have hu : 2 * k = -S.N := by have he := S.u_order; dsimp only [k]; omega
  have hv : S.v.order = k := by have he := S.v_order; omega
  have hσ : S.σ.order = k := by have he := S.diagonal_order; omega
  have hU : U ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV : V ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hT : T ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hτ := HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne
  have hA := (of_series S.a).derivative_twice S.factor_term
  have hτInv := (of_series S.τ).inv hτ
  have hAForce := ((const S.W).neg.mul hτInv.cube)
  rw [zero_add, ← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.force_a] at hAForce
  have hAForceNe := mul_ne_zero (neg_ne_zero.mpr S.attachment_ne) (pow_ne_zero 3 (inv_ne_zero hτ))
  have hLower := hA.index_le_of hAForce hAForceNe
  rw [ha, zero_add] at hLower
  have hFast : S.τ.order < k := by omega
  have hUInv : LaurentTermAt S.u⁻¹ (-k) U⁻¹ := (of_series S.u).inv hU
  have hVInv : LaurentTermAt S.v⁻¹ (-k) V⁻¹ := by rw [← hv]; exact (of_series S.v).inv hV
  have hDiagInv : LaurentTermAt S.σ⁻¹ (-k) T⁻¹ := by rw [← hσ]; exact (of_series S.σ).inv hT
  have hPot : U⁻¹ + V⁻¹ + T⁻¹ = 0 := by
    have he := ((hUInv.add hVInv).add hDiagInv).add (hτInv.earlier (by omega : -k < -S.τ.order))
    rw [S.potential, add_zero] at he
    simpa only [HahnSeries.coeff_zero] using he.coeff.symm
  have hDiffLead : (S.b - S.a).leadingCoeff = S.b.leadingCoeff - S.a.leadingCoeff := by
    have ha' : LaurentTermAt S.a 0 S.a.leadingCoeff := by rw [← ha]; exact of_series S.a
    have hb' : LaurentTermAt S.b 0 S.b.leadingCoeff := by rw [← hb]; exact of_series S.b
    apply (hb'.sub ha').leadingCoeff_eq
    intro hZero
    have he := hb'.sub ha'
    rw [hZero] at he
    have hLater := he.strict_of_zero S.difference_ne
    omega
  have leading_product (u p a : K⸨X⸩) (v : K) (hp : LaurentTermAt p (-S.N) v)
      (hu : u ≠ 0) (hV : v ≠ 0) (ha : a ≠ 0) (he : u ^ 2 = p * a) :
      u.leadingCoeff ^ 2 = v * a.leadingCoeff := by
    have ht := hp.mul (of_series a)
    rw [← he] at ht
    exact ((of_series u).sq.compare ht (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr hu))
      (mul_ne_zero hV (HahnSeries.leadingCoeff_ne_iff.mpr ha))).2
  have hX := leading_product S.u S.p S.a S.P S.p_term S.u_ne S.parameter_ne S.a_ne S.u_square
  have hY := leading_product S.v S.q S.b (-S.P) S.q_term S.v_ne (neg_ne_zero.mpr S.parameter_ne) S.b_ne S.v_square
  have hd := leading_product S.σ (S.q - S.p) (S.b - S.a) (-2 * S.P) S.gap_term S.diagonal_ne
    (mul_ne_zero (by norm_num) S.parameter_ne) S.difference_ne S.diagonal_square
  rw [hDiffLead] at hd
  have hTriangle : T ^ 2 = 2 * (U ^ 2 + V ^ 2) := by dsimp only [T, U, V]; linear_combination hd - 2 * hX - 2 * hY
  have hCube := inverse_cube_difference_ne_zero U V T hU hV hT hTriangle hPot
  have hForce := (S.p_term.neg.mul hUInv.cube).sub (S.q_term.mul hVInv.cube)
  rw [← S.force_z] at hForce
  have hForceNe : -S.P * U⁻¹ ^ 3 - (-S.P) * V⁻¹ ^ 3 ≠ 0 := by
    have he : -S.P * U⁻¹ ^ 3 - (-S.P) * V⁻¹ ^ 3 = -S.P * (U⁻¹ ^ 3 - V⁻¹ ^ 3) := by ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr S.parameter_ne) hCube
  have hz := S.attachment_order
  have hZ := (of_series S.z).derivative_twice S.factor_term
  have hZNe : S.factor.leadingCoeff ^ 2 * (S.z.order : K) * ((S.z.order + S.N : ℤ) : K) *
      S.z.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
      (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
      (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne)
  have hIndex := (hZ.compare hForce hZNe hForceNe).1
  exact ⟨by omega, hPot, hCube⟩

end

end SaariVerification.CriticalAttachedTriangleLaurentData
