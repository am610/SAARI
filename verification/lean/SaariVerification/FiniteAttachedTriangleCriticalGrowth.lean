import SaariVerification.FiniteAttachedTriangleCriticalMixed

/-!
The critical attached triangle reduces to three candidate growth
orders at infinity. The residue of the difference is then nonzero
and constant.
-/

namespace SaariVerification.CriticalAttachedTriangleLaurentData

open LaurentTermAt
open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K] (S : CriticalAttachedTriangleLaurentData K)

theorem equal_end_orders : S.a.order = S.b.order := by
  rcases lt_trichotomy S.a.order S.b.order with h | h | h
  · exact (S.swapped.slower_first_false h).elim
  · exact h
  · exact (S.slower_first_false h).elim

/-- If the ends grow faster than their difference, the diagonal
and the attachment dominate the reciprocal sum. -/
theorem attachment_of_faster_ends (hFaster : S.a.order < (S.b - S.a).order) :
    S.τ.order = S.σ.order ∧ S.τ.leadingCoeff = -S.σ.leadingCoeff := by
  have hu := S.u_order
  have hv := S.v_order
  have hσ := S.diagonal_order
  have hEq := S.equal_end_orders
  have hσu : S.u.order < S.σ.order := by omega
  have hσv : S.v.order < S.σ.order := by omega
  have hU := (of_series S.u).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne)
  have hV := (of_series S.v).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne)
  have hDiagonalInverse := (of_series S.σ).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne)
  have hTauInv : LaurentTermAt S.τ⁻¹ (-S.σ.order) (-S.σ.leadingCoeff⁻¹) := by
    have h := (((hU.earlier (by omega : -S.σ.order < -S.u.order)).add
      (hV.earlier (by omega : -S.σ.order < -S.v.order))).add hDiagonalInverse).neg
    have he : S.τ⁻¹ = -(S.u⁻¹ + S.v⁻¹ + S.σ⁻¹) := by linear_combination S.potential
    rwa [add_zero, zero_add, ← he] at h
  have hLead : -S.σ.leadingCoeff⁻¹ ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne))
  have hTau := hTauInv.inv hLead
  exact ⟨by simpa only [inv_inv, neg_neg] using hTau.order_eq (inv_ne_zero hLead),
    by simpa only [inv_inv, inv_neg] using hTau.leadingCoeff_eq (inv_ne_zero hLead)⟩

private theorem difference_not_faster : S.a.order ≤ (S.b - S.a).order := by
  apply le_of_not_gt
  intro hlt
  have hb := S.equal_end_orders
  have he := ((of_series S.b).earlier (by omega : (S.b - S.a).order < S.b.order)).sub
    ((of_series S.a).earlier hlt)
  rw [sub_self] at he
  exact (lt_irrefl _ (he.strict_of_zero S.difference_ne))

set_option maxHeartbeats 4800000 in
/-- The difference cannot have a pole, and only the bounded, linear,
or half-linear growth orders remain for each divided end component. -/
theorem growth_candidates :
    (S.b - S.a).order = 0 ∧
      (S.a.order = 0 ∨ S.a.order = -S.N ∨ 2 * S.a.order = -S.N) := by
  have hN := S.positive
  have hEq := S.equal_end_orders
  have hLe := S.difference_not_faster
  have hForceCompare (hf : S.a.order < (S.b - S.a).order)
      (h₀ : S.a.order ≠ 0) (hm : S.a.order ≠ -S.N) :
      S.a.order + 2 * S.N = -3 * S.σ.order := by
    obtain ⟨hTau, _⟩ := S.attachment_of_faster_ends hf
    have hInv := (of_series S.τ).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne)
    have hForce := ((const S.W).neg.mul hInv.cube)
    rw [zero_add, ← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.force_a] at hForce
    have hNe := mul_ne_zero (neg_ne_zero.mpr S.attachment_ne)
      (pow_ne_zero 3 (inv_ne_zero (HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne)))
    have hDeriv := (of_series S.a).derivative_twice S.factor_term
    have hLead := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
      (Int.cast_ne_zero.mpr h₀)) (Int.cast_ne_zero.mpr (show S.a.order + S.N ≠ 0 by omega)))
      (HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne)
    have he := (hDeriv.compare hForce hLead hNe).1
    omega
  have hDiff : (S.b - S.a).order = 0 := by
    rcases S.difference_order with he | he
    · exact he
    exfalso
    by_cases hLinear : S.a.order = -S.N
    · exact S.three_linear_growth_false hLinear (hEq.symm.trans hLinear) he
    have hf : S.a.order < (S.b - S.a).order := by omega
    have hCompare := hForceCompare hf (by omega) hLinear
    have hSig := S.diagonal_order
    omega
  refine ⟨hDiff, ?_⟩
  by_cases hZero : S.a.order = 0
  · exact Or.inl hZero
  by_cases hLinear : S.a.order = -S.N
  · exact Or.inr (Or.inl hLinear)
  have hCompare := hForceCompare (by omega) hZero hLinear
  have hSig := S.diagonal_order
  exact Or.inr (Or.inr (by omega))

end

end SaariVerification.CriticalAttachedTriangleLaurentData
