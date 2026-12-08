import SaariVerification.FiniteAttachedTriangleCriticalLaurent

/-!
If the two divided triangle coordinates have different growth, the
slower one controls the attachment through the reciprocal sum. Its
acceleration equation conflicts with the attachment acceleration.
-/

namespace SaariVerification.CriticalAttachedTriangleLaurentData

open LaurentTermAt
open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K] (S : CriticalAttachedTriangleLaurentData K)

set_option maxHeartbeats 5200000 in
/-- A slower first divided triangle coordinate is incompatible with
the leading force equations for it and for the attached coordinate. -/
theorem slower_first_false (hSlower : S.b.order < S.a.order) : False := by
  let j := S.a.order
  let l := S.b.order
  let U := S.u.leadingCoeff
  let G := S.factor.leadingCoeff
  let A := S.a.leadingCoeff
  let P := S.P
  let W := S.W
  have hN := S.positive
  have hU : U ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hA : A ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hG : G ≠ 0 := S.factor_ne
  have hP : P ≠ 0 := S.parameter_ne
  have hW : W ≠ 0 := S.attachment_ne
  have hDifference := (of_series S.b).sub ((of_series S.a).earlier hSlower)
  rw [sub_zero] at hDifference
  have hOrderDifference : (S.b - S.a).order = l :=
    hDifference.order_eq (HahnSeries.leadingCoeff_ne_iff.mpr S.b_ne)
  have hL : l = 0 ∨ l = -S.N := hOrderDifference ▸ S.difference_order
  have hMin : -S.N < j := by
    change l < j at hSlower
    rcases hL with hL | hL <;> omega
  have huOrder := S.u_order
  have hvOrder := S.v_order
  have hσOrder := S.diagonal_order
  rw [hOrderDifference] at hσOrder
  have hvu : S.v.order < S.u.order := by dsimp only [j, l] at *; omega
  have hσu : S.σ.order < S.u.order := by dsimp only [j, l] at *; omega
  have hUInv : LaurentTermAt S.u⁻¹ (-S.u.order) U⁻¹ := (of_series S.u).inv hU
  have hVInv := (of_series S.v).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne)
  have hSigInv := (of_series S.σ).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne)
  have hTauInv : LaurentTermAt S.τ⁻¹ (-S.u.order) (-U⁻¹) := by
    have h := ((hUInv.add (hVInv.earlier (by omega))).add (hSigInv.earlier (by omega))).neg
    have he : S.τ⁻¹ = -(S.u⁻¹ + S.v⁻¹ + S.σ⁻¹) := by linear_combination S.potential
    rwa [add_zero, add_zero, ← he] at h
  have hTauLead : S.τ.leadingCoeff = -U := by
    have he := (hTauInv.inv (neg_ne_zero.mpr (inv_ne_zero hU))).leadingCoeff_eq
      (inv_ne_zero (neg_ne_zero.mpr (inv_ne_zero hU)))
    simpa only [inv_inv, inv_neg] using he
  have hTauOrder : S.τ.order = S.u.order := by
    have he := (hTauInv.inv (neg_ne_zero.mpr (inv_ne_zero hU))).order_eq
      (inv_ne_zero (neg_ne_zero.mpr (inv_ne_zero hU)))
    simpa only [inv_inv, neg_neg] using he
  have hFirstForce :=
    ((const W).neg.mul (hTauInv.cube))
  rw [zero_add, ← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.force_a] at hFirstForce
  have hFirstForceNe : -W * (-U⁻¹) ^ 3 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 3 (neg_ne_zero.mpr (inv_ne_zero hU)))
  have hFirst := (of_series S.a).derivative_twice S.factor_term
  have hMinOrder := hFirst.index_le_of hFirstForce hFirstForceNe
  have hj : j ≠ 0 := by
    intro he
    change j + 2 * S.N ≤ 3 * -S.u.order at hMinOrder
    change 2 * S.u.order = -S.N + j at huOrder
    omega
  have hjN : j + S.N ≠ 0 := by omega
  have hFirstNe : G ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
      (Int.cast_ne_zero.mpr hj)) (Int.cast_ne_zero.mpr hjN)) hA
  have hFirstLead := (hFirst.compare hFirstForce hFirstNe hFirstForceNe).2
  have hFirstEq : G ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * A = W * U⁻¹ ^ 3 := by
    rw [hFirstLead]
    ring
  have hzOrder : S.z.order = j - S.N := by
    have he := S.attachment_order
    change 2 * S.u.order = -S.N + j at huOrder
    omega
  have hZCoeff : W * S.z.leadingCoeff = P * A := by
    have h := (const W).mul (of_series S.z)
    rw [← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.attach_square, zero_add] at h
    have hp := S.p_term.mul (of_series S.a)
    rw [← S.u_square] at hp
    have ht := ((of_series S.τ).sq.compare h
      (pow_ne_zero 2 (HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne))
      (mul_ne_zero hW (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne))).2
    have hu := ((of_series S.u).sq.compare hp (pow_ne_zero 2 hU) (mul_ne_zero hP hA)).2
    rw [hTauLead, neg_sq] at ht
    exact ht.symm.trans hu
  have hzTerm : LaurentTermAt S.z (j - S.N) S.z.leadingCoeff := by
    rw [← hzOrder]
    exact of_series S.z
  have hZ := hzTerm.derivative_twice S.factor_term
  have hJlt : j < S.N := by
    have he := (hFirst.compare hFirstForce hFirstNe hFirstForceNe).1
    change j + 2 * S.N = 3 * -S.u.order at he
    change 2 * S.u.order = -S.N + j at huOrder
    omega
  have hZLead : G ^ 2 * ((j - S.N : ℤ) : K) * ((j - S.N + S.N : ℤ) : K) * S.z.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
      (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
      (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne)
  have hZForce := (S.p_term.neg.mul hUInv.cube).sub
    ((S.q_term.mul hVInv.cube).earlier (by omega))
  rw [sub_zero, ← S.force_z] at hZForce
  have hZForceNe : -P * U⁻¹ ^ 3 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hP) (pow_ne_zero 3 (inv_ne_zero hU))
  have hZEq := (hZ.compare hZForce hZLead hZForceNe).2
  have hZEq' : G ^ 2 * ((j - S.N : ℤ) : K) * (j : K) * (P * A) = -W * P * U⁻¹ ^ 3 := by
    rw [← hZCoeff]
    rw [sub_add_cancel] at hZEq
    linear_combination W * hZEq
  push_cast at hFirstEq hZEq'
  have hContr : (2 : K) * G ^ 2 * (j : K) ^ 2 * (P * A) = 0 := by
    linear_combination P * hFirstEq + hZEq'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hG))
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr hj))) (mul_ne_zero hP hA) hContr

end

end SaariVerification.CriticalAttachedTriangleLaurentData
