import SaariVerification.FiniteAlternatingPathInfinityTerms

/-!
A Laurent solution of the critical equal-order path equations would
have paired affine parameters with the same leading pole at infinity.
The first obstruction compares end residues of different Laurent orders.
-/

namespace SaariVerification

open scoped LaurentSeries

noncomputable section

variable (K : Type*) [Field K]

/-- The critical path equations at a Laurent place at infinity. -/
structure CriticalPathLaurentData where
  factor : K⸨X⸩
  p : K⸨X⸩
  q : K⸨X⸩
  h : K⸨X⸩
  a : K⸨X⸩
  d : K⸨X⸩
  c : K⸨X⸩
  u : K⸨X⸩
  v : K⸨X⸩
  w : K⸨X⸩
  N : ℤ
  γ : K
  P : K
  H : K
  positive : 0 < N
  factor_ne : γ ≠ 0
  pole_ne : P ≠ 0
  gap_ne : H ≠ 0
  factor_term : LaurentTermAt factor N γ
  p_term : LaurentTermAt p (-N) P
  q_term : LaurentTermAt q (-N) P
  h_const : h = HahnSeries.single (0 : ℤ) H
  parameter_difference : ∃ B : K, q - p = HahnSeries.single (0 : ℤ) B
  u_ne : u ≠ 0
  v_ne : v ≠ 0
  w_ne : w ≠ 0
  end_sum_ne : a + c ≠ 0
  u_square : u ^ 2 = p * a
  v_square : v ^ 2 = h * d
  w_square : w ^ 2 = q * c
  potential : u⁻¹ + v⁻¹ + w⁻¹ = 0
  force_a : LaurentTermAt.pathLaurentDerivative factor
      (LaurentTermAt.pathLaurentDerivative factor a) = -h * (v⁻¹) ^ 3
  force_c : LaurentTermAt.pathLaurentDerivative factor
      (LaurentTermAt.pathLaurentDerivative factor c) = h * (v⁻¹) ^ 3
  force_d : LaurentTermAt.pathLaurentDerivative factor
      (LaurentTermAt.pathLaurentDerivative factor d) = -p * (u⁻¹) ^ 3 + q * (w⁻¹) ^ 3

variable {K} [CharZero K]

namespace CriticalPathLaurentData

open LaurentTermAt

variable (S : CriticalPathLaurentData K)

theorem h_term : LaurentTermAt S.h 0 S.H := by rw [S.h_const]; exact const S.H

theorem a_ne : S.a ≠ 0 := by
  intro h
  have := S.u_square
  rw [h, mul_zero] at this
  exact (pow_ne_zero _ S.u_ne) this

theorem d_ne : S.d ≠ 0 := by
  intro h
  have := S.v_square
  rw [h, mul_zero] at this
  exact (pow_ne_zero _ S.v_ne) this

theorem c_ne : S.c ≠ 0 := by
  intro h
  have := S.w_square
  rw [h, mul_zero] at this
  exact (pow_ne_zero _ S.w_ne) this

theorem u_terms :
    2 * S.u.order = S.a.order - S.N ∧
      S.u.leadingCoeff ^ 2 = S.P * S.a.leadingCoeff := by
  have hh := (of_series S.u).sq
  rw [S.u_square] at hh
  simpa only [sub_eq_add_neg, add_comm S.a.order (-S.N)] using hh.compare
    (S.p_term.mul (of_series S.a))
    (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne))
    (mul_ne_zero S.pole_ne (HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne))

theorem v_terms :
    2 * S.v.order = S.d.order ∧ S.v.leadingCoeff ^ 2 = S.H * S.d.leadingCoeff := by
  have hh := (of_series S.v).sq
  rw [S.v_square] at hh
  simpa only [zero_add] using hh.compare (S.h_term.mul (of_series S.d))
    (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne))
    (mul_ne_zero S.gap_ne (HahnSeries.leadingCoeff_ne_iff.mpr S.d_ne))

theorem w_terms :
    2 * S.w.order = S.c.order - S.N ∧
      S.w.leadingCoeff ^ 2 = S.P * S.c.leadingCoeff := by
  have hh := (of_series S.w).sq
  rw [S.w_square] at hh
  simpa only [sub_eq_add_neg, add_comm S.c.order (-S.N)] using hh.compare
    (S.q_term.mul (of_series S.c))
    (pow_ne_zero _ (HahnSeries.leadingCoeff_ne_iff.mpr S.w_ne))
    (mul_ne_zero S.pole_ne (HahnSeries.leadingCoeff_ne_iff.mpr S.c_ne))

theorem inverse_v_eq : S.v⁻¹ = -(S.u⁻¹ + S.w⁻¹) := by
  linear_combination S.potential

theorem end_sum_force :
    pathLaurentDerivative S.factor (pathLaurentDerivative S.factor (S.a + S.c)) = 0 := by
  rw [map_add, map_add, S.force_a, S.force_c, neg_mul, neg_add_cancel]

theorem end_sum_order : (S.a + S.c).order = -S.N ∨ (S.a + S.c).order = 0 := by
  let r := (S.a + S.c).order
  have hterm := (of_series (S.a + S.c)).derivative_twice S.factor_term
  rw [S.end_sum_force] at hterm
  have hzero := hterm.coeff.symm
  change S.γ ^ 2 * (r : K) * ((r + S.N : ℤ) : K) * (S.a + S.c).leadingCoeff = 0 at hzero
  have hnon := HahnSeries.leadingCoeff_ne_iff.mpr S.end_sum_ne
  have hγ := pow_ne_zero 2 S.factor_ne
  rcases (show (r : K) = 0 ∨ ((r + S.N : ℤ) : K) = 0 by
    simpa only [mul_eq_zero, hnon, hγ, false_or, or_false] using hzero) with hr | hr
  · right
    exact Int.cast_eq_zero.mp hr
  · left
    have hr' := Int.cast_eq_zero.mp hr
    omega

theorem derivative_twice_coeff_ne {f : K⸨X⸩} (hf : f ≠ 0)
    (hr : f.order ≠ 0) (hs : f.order ≠ -S.N) :
    S.γ ^ 2 * (f.order : K) * ((f.order + S.N : ℤ) : K) * f.leadingCoeff ≠ 0 := by
  have hj : f.order + S.N ≠ 0 := by omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ S.factor_ne)
    (Int.cast_ne_zero.mpr hr)) (Int.cast_ne_zero.mpr hj))
    (HahnSeries.leadingCoeff_ne_iff.mpr hf)

theorem mixed_order_impossible (hac : S.a.order < S.c.order) : False := by
  have hU := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hW := HahnSeries.leadingCoeff_ne_iff.mpr S.w_ne
  have hC := HahnSeries.leadingCoeff_ne_iff.mpr S.c_ne
  have hu := (of_series S.u).inv hU
  have hv := (of_series S.v).inv hV
  have hw := (of_series S.w).inv hW
  have huw : S.u.order < S.w.order := by
    have := S.u_terms.1
    have := S.w_terms.1
    omega
  have hinverse := ((hu.earlier (show -S.w.order < -S.u.order by omega)).add hw).neg
  rw [zero_add, ← S.inverse_v_eq] at hinverse
  obtain ⟨hvw, hvwCoeff⟩ := hv.compare hinverse (inv_ne_zero hV) (neg_ne_zero.mpr (inv_ne_zero hW))
  have hvo : S.v.order = S.w.order := by omega
  have hVeq : S.v.leadingCoeff = -S.w.leadingCoeff := by
    simpa only [← inv_neg, inv_inj] using hvwCoeff
  have hdorder : S.d.order = S.c.order - S.N := by
    rw [← S.v_terms.1, hvo, S.w_terms.1]
  have hcForce := S.h_term.mul hv.cube
  rw [zero_add, ← S.force_c] at hcForce
  have hcForceNe := mul_ne_zero S.gap_ne (pow_ne_zero 3 (inv_ne_zero hV))
  have hcDiff := (of_series S.c).derivative_twice S.factor_term
  have hcBound := hcDiff.index_le_of hcForce hcForceNe
  have hcn : S.c.order < 0 := by
    have := S.positive
    have := S.w_terms.1
    omega
  have hsum := (of_series S.a).add ((of_series S.c).earlier hac)
  rw [add_zero] at hsum
  have hsumo := hsum.order_eq (HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne)
  have haOrder : S.a.order = -S.N := by
    rcases S.end_sum_order with hh | hh
    · exact hsumo.symm.trans hh
    · omega
  have hcCoeff := (hcDiff.compare hcForce
    (S.derivative_twice_coeff_ne S.c_ne (ne_of_lt hcn) (by omega)) hcForceNe).2
  rw [hVeq, inv_neg] at hcCoeff
  have hcCoef :
      S.γ ^ 2 * (S.c.order : K) * ((S.c.order + S.N : ℤ) : K) * S.c.leadingCoeff =
        -(S.H * (S.w.leadingCoeff⁻¹) ^ 3) := by
    calc
      _ = S.H * (-S.w.leadingCoeff⁻¹) ^ 3 := hcCoeff
      _ = _ := by ring
  have hleft := (S.p_term.neg.mul hu.cube)
  have hright := S.q_term.mul hw.cube
  have hdForce := (hleft.earlier (show -S.N + 3 * -S.w.order < -S.N + 3 * -S.u.order by omega)).add hright
  rw [zero_add, ← S.force_d] at hdForce
  have hdDiff := (of_series S.d).derivative_twice S.factor_term
  have hdCoef := (hdDiff.compare hdForce (S.derivative_twice_coeff_ne S.d_ne (by
    have := S.positive
    omega) (by omega)) (mul_ne_zero S.pole_ne (pow_ne_zero _ (inv_ne_zero hW)))).2
  have hdc : S.H * S.d.leadingCoeff = S.P * S.c.leadingCoeff := by
    rw [← S.v_terms.2, hVeq, ← S.w_terms.2]
    ring
  have hdCoef' :
      S.γ ^ 2 * ((S.c.order - S.N : ℤ) : K) * (S.c.order : K) * S.c.leadingCoeff =
        S.H * (S.w.leadingCoeff⁻¹) ^ 3 := by
    apply mul_left_cancel₀ S.pole_ne
    calc
      _ = S.H * (S.γ ^ 2 * (S.d.order : K) *
          ((S.d.order + S.N : ℤ) : K) * S.d.leadingCoeff) := by
        rw [hdorder, sub_add_cancel]
        linear_combination S.γ ^ 2 * ((S.c.order - S.N : ℤ) : K) * (S.c.order : K) * (-hdc)
      _ = _ := by rw [hdCoef]; ring
  push_cast at hcCoef hdCoef'
  have hz : (2 : K) * S.γ ^ 2 * (S.c.order : K) ^ 2 * S.c.leadingCoeff = 0 := by
    linear_combination hcCoef + hdCoef'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ S.factor_ne))
    (pow_ne_zero _ (Int.cast_ne_zero.mpr (ne_of_lt hcn)))) hC) hz

end CriticalPathLaurentData

end

end SaariVerification
