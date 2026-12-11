import SaariVerification.FiniteAlternatingPathInfinityEqual

/-!
At zero end order the first Euler term vanishes. The next end term
and the inverse potential then give incompatible coefficients.
-/

namespace SaariVerification

open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

namespace CriticalPathLaurentData

open LaurentTermAt

variable (S : CriticalPathLaurentData K)

theorem affine_order_zero_is_constant {f : K⸨X⸩} (hfo : f.order = 0)
    (hf : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor f) = 0) :
    f = HahnSeries.single (0 : ℤ) f.leadingCoeff := by
  have ht := of_series f
  rw [hfo] at ht
  have hrem := ht.sub (const f.leadingCoeff)
  rw [sub_self] at hrem
  by_contra! h
  let r := f - HahnSeries.single (0 : ℤ) f.leadingCoeff
  have hr : r ≠ 0 := sub_ne_zero.mpr h
  have hro : 0 < r.order := hrem.strict_of_zero hr
  have hd := (of_series r).derivative_twice S.factor_term
  have hdr : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor r) = 0 := by
    dsimp only [r]
    rw [map_sub, derivative_const, sub_zero, hf]
  rw [hdr] at hd
  have hN := S.positive
  exact hd.ne_zero (S.derivative_twice_coeff_ne hr (ne_of_gt hro) (by omega)) rfl

theorem zero_end_order_impossible (hao : S.a.order = 0) : False := by
  have hN := S.positive
  have hco : S.c.order = 0 := S.end_orders_eq.symm.trans hao
  have hU := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hW := HahnSeries.leadingCoeff_ne_iff.mpr S.w_ne
  have hu := (of_series S.u).inv hU
  have hv := (of_series S.v).inv hV
  have hw := (of_series S.w).inv hW
  have huOrder : 2 * S.u.order = -S.N := by simpa only [hao, zero_sub] using S.u_terms.1
  have hwOrder : 2 * S.w.order = -S.N := by simpa only [hco, zero_sub] using S.w_terms.1
  have huw : S.u.order = S.w.order := by omega
  rw [← huw] at hw
  have haForce := S.h_term.neg.mul hv.cube
  rw [zero_add, ← S.force_a] at haForce
  have haForceNe := mul_ne_zero (neg_ne_zero.mpr S.gap_ne) (pow_ne_zero 3 (inv_ne_zero hV))
  have haDiff := (of_series S.a).derivative_twice S.factor_term
  simp only [hao, zero_add, Int.cast_zero, mul_zero, zero_mul] at haDiff
  have haStrict := haDiff.strict_of_zero (haForce.ne_zero haForceNe)
  rw [haForce.order_eq haForceNe] at haStrict
  have hvo : S.v.order < S.u.order := by omega
  have hsumInv := (hu.add hw).neg
  rw [← S.inverse_v_eq] at hsumInv
  have hvEarlier := hv.earlier (show -S.u.order < -S.v.order by omega)
  have hWi : S.w.leadingCoeff⁻¹ = -(S.u.leadingCoeff⁻¹) := by
    linear_combination hsumInv.coeff - hvEarlier.coeff
  have hWhead : S.w.leadingCoeff = -S.u.leadingCoeff := by
    simpa only [← inv_neg, inv_inj] using hWi
  have hEndCoeff : S.c.leadingCoeff = S.a.leadingCoeff := by
    apply mul_left_cancel₀ S.pole_ne
    rw [← S.w_terms.2, ← S.u_terms.2, hWhead]
    ring
  have hdForce := (S.p_term.neg.mul hu.cube).add (S.q_term.mul hw.cube)
  rw [← S.force_d, hWi] at hdForce
  have hdForceCoef :
      -S.P * (S.u.leadingCoeff⁻¹) ^ 3 + S.P * (-S.u.leadingCoeff⁻¹) ^ 3 =
        -2 * S.P * (S.u.leadingCoeff⁻¹) ^ 3 := by ring
  rw [hdForceCoef] at hdForce
  have hdForceNe := mul_ne_zero (mul_ne_zero (show (-2 : K) ≠ 0 by norm_num) S.pole_ne)
    (pow_ne_zero 3 (inv_ne_zero hU))
  have hdDiff := (of_series S.d).derivative_twice S.factor_term
  have hd := S.v_terms.1
  have hdExact := hdDiff.compare hdForce (S.derivative_twice_coeff_ne S.d_ne (by omega) (by omega))
    hdForceNe
  have hdOrder : 2 * S.d.order = -3 * S.N := by have := hdExact.1; omega
  let A := S.a.leadingCoeff
  have hA : A ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hta : LaurentTermAt S.a 0 A := hao ▸ of_series S.a
  have htc : LaurentTermAt S.c 0 A := by simpa only [hco, hEndCoeff, A] using of_series S.c
  have hsum := hta.add htc
  have h2A : A + A ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hA
  have hsumConst : S.a + S.c = HahnSeries.single (0 : ℤ) (A + A) := by
    simpa only [hsum.leadingCoeff_eq h2A] using
      S.affine_order_zero_is_constant (hsum.order_eq h2A) S.end_sum_force
  let b := S.a - HahnSeries.single (0 : ℤ) A
  have hbDiff : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor b) =
      pathLaurentDerivative S.factor (pathLaurentDerivative S.factor S.a) := by
    simp only [b, map_sub, derivative_const, sub_zero]
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hbDiff
    exact haForce.ne_zero haForceNe hbDiff.symm
  let j := b.order
  let α := b.leadingCoeff
  have hα : α ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hb
  have hbt : LaurentTermAt b j α := of_series b
  have hj : 0 < j := by
    have hrem := hta.sub (const A)
    rw [sub_self] at hrem
    exact hrem.strict_of_zero hb
  have hbDer := hbt.derivative_twice S.factor_term
  rw [hbDiff] at hbDer
  have hbExact := hbDer.compare haForce
    (S.derivative_twice_coeff_ne hb (ne_of_gt hj) (by omega)) haForceNe
  have hNo : S.N = 4 * j := by have := hbExact.1; omega
  have hdo : S.d.order = -6 * j := by omega
  have hab : S.a - S.c = b + b := by
    have hc0 : HahnSeries.single (0 : ℤ) (A + A) =
        HahnSeries.single (0 : ℤ) A + HahnSeries.single (0 : ℤ) A := by
      simpa only [HahnSeries.C_apply] using (HahnSeries.C (Γ := ℤ)).map_add A A
    rw [hc0] at hsumConst
    dsimp only [b]
    linear_combination -hsumConst
  have huDiff : S.u ^ 2 - S.w ^ 2 = S.p * (S.a - S.c) - (S.q - S.p) * S.c := by
    rw [S.u_square, S.w_square]
    ring
  obtain ⟨B, hB⟩ := S.parameter_difference
  have hgap : LaurentTermAt ((S.q - S.p) * S.c) 0 (B * A) := by
    rw [hB]
    simpa only [zero_add] using (const B).mul htc
  have hsqDiff := (S.p_term.mul (hbt.add hbt)).sub (hgap.earlier (show -S.N + j < 0 by omega))
  rw [sub_zero, ← hab, ← huDiff] at hsqDiff
  have huu := of_series S.u
  have hww := of_series S.w
  rw [← huw, hWhead] at hww
  have huSub := huu.sub hww
  have huSubNe : S.u.leadingCoeff - -S.u.leadingCoeff ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (by norm_num) hU
  have huAdd := hsqDiff.mul (huSub.inv huSubNe)
  have hCancel :
      (S.u ^ 2 - S.w ^ 2) * (S.u - S.w)⁻¹ = S.u + S.w := by
    rw [sq_sub_sq, mul_assoc, mul_inv_cancel₀ (huSub.ne_zero huSubNe), mul_one]
  rw [hCancel] at huAdd
  have hvInv : S.v⁻¹ = -(S.u + S.w) * (S.u⁻¹ * S.w⁻¹) := by
    rw [S.inverse_v_eq]
    field_simp [S.u_ne, S.w_ne]
    <;> ring
  have hvTerm := huAdd.neg.mul (hu.mul hw)
  rw [← hvInv, hWi] at hvTerm
  have hcoord :
      -(S.P * (α + α) * (S.u.leadingCoeff - -S.u.leadingCoeff)⁻¹) *
        (S.u.leadingCoeff⁻¹ * -S.u.leadingCoeff⁻¹) =
      S.P * α * (S.u.leadingCoeff⁻¹) ^ 3 := by
    rw [sub_neg_eq_add, ← two_mul S.u.leadingCoeff]
    field_simp [hU]
    <;> ring
  rw [hcoord] at hvTerm
  have hvCoeff := (hv.compare hvTerm (inv_ne_zero hV)
    (mul_ne_zero (mul_ne_zero S.pole_ne hα) (pow_ne_zero 3 (inv_ne_zero hU)))).2
  have hrel : α * S.v.leadingCoeff * (S.P * (S.u.leadingCoeff⁻¹) ^ 3) = 1 := by
    rw [← mul_inv_cancel₀ hV, hvCoeff]
    ring
  have haScaled :
      S.γ ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * α * S.v.leadingCoeff ^ 3 = -S.H := by
    rw [hbExact.2]
    field_simp [hV]
  have hdScaled :
      S.γ ^ 2 * (S.d.order : K) * ((S.d.order + S.N : ℤ) : K) * α *
        S.v.leadingCoeff ^ 3 = -2 * S.H := by
    calc
      _ = S.H * α * S.v.leadingCoeff * (S.γ ^ 2 * (S.d.order : K) *
          ((S.d.order + S.N : ℤ) : K) * S.d.leadingCoeff) := by
        linear_combination S.γ ^ 2 * (S.d.order : K) * ((S.d.order + S.N : ℤ) : K) *
          α * S.v.leadingCoeff * S.v_terms.2
      _ = _ := by
        rw [hdExact.2]
        linear_combination -2 * S.H * hrel
  rw [hdo, hNo] at hdScaled
  rw [hNo] at haScaled
  push_cast at haScaled hdScaled
  have hz : (2 : K) * S.H = 0 := by linear_combination 12 * haScaled - 5 * hdScaled
  exact (mul_ne_zero (by norm_num) S.gap_ne) hz

include S in
/-- The critical equal-order path equations have no Laurent solution with the
prescribed common pole, constant gap, and nonzero sum of the end residues. -/
theorem impossible : False := S.zero_end_order_impossible S.end_order_zero

end CriticalPathLaurentData

end

end SaariVerification
