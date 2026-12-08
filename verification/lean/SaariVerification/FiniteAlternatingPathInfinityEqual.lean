import SaariVerification.FiniteAlternatingPathInfinityMixed

/-!
For equal end orders, negative exponents are excluded by the affine
sum and the comparison of the two force terms for the middle residue.
-/

namespace SaariVerification

open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

namespace CriticalPathLaurentData

open LaurentTermAt

variable (S : CriticalPathLaurentData K)

/-- Reverse the path and exchange the signs of the two middle factors. -/
def swapped : CriticalPathLaurentData K where
  factor := S.factor
  v := S.v
  N := S.N
  γ := S.γ
  P := S.P
  positive := S.positive
  factor_ne := S.factor_ne
  pole_ne := S.pole_ne
  factor_term := S.factor_term
  v_ne := S.v_ne
  p := S.q
  q := S.p
  h := -S.h
  a := S.c
  d := -S.d
  c := S.a
  u := S.w
  w := S.u
  H := -S.H
  gap_ne := neg_ne_zero.mpr S.gap_ne
  p_term := S.q_term
  q_term := S.p_term
  h_const := by
    rw [S.h_const]
    apply HahnSeries.ext
    funext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_single, hn]
  parameter_difference := by
    obtain ⟨B, hB⟩ := S.parameter_difference
    refine ⟨-B, ?_⟩
    rw [show S.p - S.q = -(S.q - S.p) by ring, hB]
    apply HahnSeries.ext
    funext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_single, hn]
  u_ne := S.w_ne
  w_ne := S.u_ne
  end_sum_ne := by rw [add_comm]; exact S.end_sum_ne
  u_square := S.w_square
  v_square := by rw [neg_mul_neg]; exact S.v_square
  w_square := S.u_square
  potential := by linear_combination S.potential
  force_a := by rw [S.force_c, neg_neg]
  force_c := by rw [S.force_a]
  force_d := by rw [map_neg, map_neg, S.force_d]; ring

theorem end_orders_eq : S.a.order = S.c.order := by
  rcases lt_trichotomy S.a.order S.c.order with h | h | h
  · exact (S.mixed_order_impossible h).elim
  · exact h
  · exact (S.swapped.mixed_order_impossible h).elim

theorem equal_order_bound : S.a.order ≤ 0 := by
  have hc := of_series S.c
  rw [← S.end_orders_eq] at hc
  have hs := ((of_series S.a).add hc).index_le S.end_sum_ne
  rcases S.end_sum_order with h | h
  · have := S.positive
    omega
  · omega

theorem equal_pole_order_impossible (ha : S.a.order = -S.N) : False := by
  have huOrder : S.u.order = -S.N := by
    have := S.u_terms.1
    omega
  have hwOrder : S.w.order = -S.N := by
    have := S.w_terms.1
    have := S.end_orders_eq
    omega
  have hU := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hW := HahnSeries.leadingCoeff_ne_iff.mpr S.w_ne
  have hu := (of_series S.u).inv hU
  have hv := (of_series S.v).inv hV
  have hw := (of_series S.w).inv hW
  have huwi : -S.u.order = -S.w.order := by omega
  have hsum := (hu.add (huwi ▸ hw : LaurentTermAt S.w⁻¹ (-S.u.order) S.w.leadingCoeff⁻¹)).neg
  rw [← S.inverse_v_eq] at hsum
  have hb := hsum.index_le_of hv (inv_ne_zero hV)
  have hd := S.v_terms.1
  have hN := S.positive
  have hdOrder : S.d.order ≤ -(2 * S.N) := by omega
  have hleft := S.p_term.neg.mul hu.cube
  have hright := S.q_term.mul hw.cube
  rw [huOrder] at hleft
  rw [hwOrder] at hright
  have hforce := hleft.add hright
  rw [← S.force_d] at hforce
  have hdiff := (of_series S.d).derivative_twice S.factor_term
  have hbound := hforce.index_le_of hdiff (S.derivative_twice_coeff_ne S.d_ne (by omega) (by omega))
  omega

theorem negative_end_order_impossible (ha : S.a.order < 0) : False := by
  have hN := S.positive
  have haN : S.a.order ≠ -S.N := fun h => S.equal_pole_order_impossible h
  have hA := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hU := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hW := HahnSeries.leadingCoeff_ne_iff.mpr S.w_ne
  have hc := of_series S.c
  rw [← S.end_orders_eq] at hc
  have hs := (of_series S.a).add hc
  have hsum : S.a.order < (S.a + S.c).order := by
    have hb := hs.index_le S.end_sum_ne
    rcases S.end_sum_order with h | h <;> omega
  have hOpp : S.c.leadingCoeff = -S.a.leadingCoeff := by
    have hzero := ((of_series (S.a + S.c)).earlier hsum).coeff
    linear_combination hs.coeff.symm + hzero
  have hWsq : S.w.leadingCoeff ^ 2 = -(S.u.leadingCoeff ^ 2) := by
    rw [S.w_terms.2, hOpp, S.u_terms.2]
    ring
  have huw : S.u.order = S.w.order := by
    have := S.u_terms.1
    have := S.w_terms.1
    have := S.end_orders_eq
    omega
  have hu := (of_series S.u).inv hU
  have hv := (of_series S.v).inv hV
  have hw := (of_series S.w).inv hW
  have hsumNe : S.u.leadingCoeff⁻¹ + S.w.leadingCoeff⁻¹ ≠ 0 := by
    intro hz
    have hinv : S.w.leadingCoeff⁻¹ = -(S.u.leadingCoeff⁻¹) := by linear_combination hz
    have hwu : S.w.leadingCoeff = -S.u.leadingCoeff := by
      simpa only [← inv_neg, inv_inj] using hinv
    rw [hwu] at hWsq
    have hzero : (2 : K) * S.u.leadingCoeff ^ 2 = 0 := by linear_combination hWsq
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hU)) hzero
  rw [← huw] at hw
  have hsumInv := (hu.add hw).neg
  rw [← S.inverse_v_eq] at hsumInv
  obtain ⟨hvo', hVi⟩ := hv.compare hsumInv (inv_ne_zero hV) (neg_ne_zero.mpr hsumNe)
  have hvo : S.v.order = S.u.order := by omega
  have hdo : S.d.order = S.a.order - S.N := by
    rw [← S.v_terms.1, hvo, S.u_terms.1]
  have haForce := S.h_term.neg.mul hv.cube
  rw [zero_add, ← S.force_a] at haForce
  have haDiff := (of_series S.a).derivative_twice S.factor_term
  have haCoeff := (haDiff.compare haForce
    (S.derivative_twice_coeff_ne S.a_ne (ne_of_lt ha) haN)
    (mul_ne_zero (neg_ne_zero.mpr S.gap_ne) (pow_ne_zero _ (inv_ne_zero hV)))).2
  have hdForce := (S.p_term.neg.mul hu.cube).add (S.q_term.mul hw.cube)
  rw [← S.force_d] at hdForce
  have hWiSq : (S.w.leadingCoeff⁻¹) ^ 2 = -((S.u.leadingCoeff⁻¹) ^ 2) := by
    simp only [inv_pow, hWsq, inv_neg]
  have hAu : S.a.leadingCoeff⁻¹ = S.P * (S.u.leadingCoeff⁻¹) ^ 2 := by
    apply (eq_inv_of_mul_eq_one_left ?_).symm
    calc
      _ = (S.P * S.a.leadingCoeff) * (S.u.leadingCoeff ^ 2)⁻¹ := by
        rw [inv_pow]
        ring
      _ = 1 := by rw [← S.u_terms.2, mul_inv_cancel₀ (pow_ne_zero _ hU)]
  have hdc :
      -S.P * (S.u.leadingCoeff⁻¹) ^ 3 + S.P * (S.w.leadingCoeff⁻¹) ^ 3 =
        S.a.leadingCoeff⁻¹ * S.v.leadingCoeff⁻¹ := by
    rw [hAu]
    linear_combination S.P * S.w.leadingCoeff⁻¹ * hWiSq -
      S.P * (S.u.leadingCoeff⁻¹) ^ 2 * hVi
  rw [hdc] at hdForce
  have hdDiff := (of_series S.d).derivative_twice S.factor_term
  have hdCoeff := (hdDiff.compare hdForce (S.derivative_twice_coeff_ne S.d_ne
    (by omega) (by omega)) (mul_ne_zero (inv_ne_zero hA) (inv_ne_zero hV))).2
  have hdCoef' :
      S.γ ^ 2 * ((S.a.order - S.N : ℤ) : K) * (S.a.order : K) * S.a.leadingCoeff =
        S.H * (S.v.leadingCoeff⁻¹) ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hV)
    calc
      _ = S.H * S.a.leadingCoeff * (S.γ ^ 2 * (S.d.order : K) *
          ((S.d.order + S.N : ℤ) : K) * S.d.leadingCoeff) := by
        rw [hdo, sub_add_cancel]
        linear_combination S.γ ^ 2 * ((S.a.order - S.N : ℤ) : K) * (S.a.order : K) *
          S.a.leadingCoeff * S.v_terms.2
      _ = _ := by rw [hdCoeff]; field_simp [hA, hV] <;> ring
  push_cast at haCoeff hdCoef'
  have hz : (2 : K) * S.γ ^ 2 * (S.a.order : K) ^ 2 * S.a.leadingCoeff = 0 := by
    linear_combination haCoeff + hdCoef'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ S.factor_ne))
    (pow_ne_zero _ (Int.cast_ne_zero.mpr (ne_of_lt ha)))) hA) hz

theorem end_order_zero : S.a.order = 0 :=
  le_antisymm S.equal_order_bound (le_of_not_gt S.negative_end_order_impossible)

end CriticalPathLaurentData

end

end SaariVerification
