import SaariVerification.FiniteAttachedTriangleCriticalGrowth

/-!
The diagonal square is affine when the divided end difference is
constant. Subtracting it from the attachment square exposes the
first reciprocal correction without choosing a series truncation.
-/

namespace SaariVerification.CriticalAttachedTriangleLaurentData

open LaurentTermAt
open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K] (S : CriticalAttachedTriangleLaurentData K)

/-- A bounded affine difference is constant on the Laurent chart. -/
theorem difference_constant (hOrder : (S.b - S.a).order = 0) :
    S.b - S.a = HahnSeries.single 0 (S.b - S.a).leadingCoeff := by
  let f := S.b - S.a
  let r := f - HahnSeries.single 0 f.leadingCoeff
  have hAff : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor f) = 0 := by
    dsimp only [f]
    rw [map_sub, map_sub, S.force_a, S.force_b, sub_self]
  have ht := of_series f
  change f.order = 0 at hOrder
  rw [hOrder] at ht
  have hRem := ht.sub (const f.leadingCoeff)
  rw [sub_self] at hRem
  change f = HahnSeries.single 0 f.leadingCoeff
  by_contra he
  have hNe : r ≠ 0 := sub_ne_zero.mpr he
  have hOrderR : 0 < r.order := hRem.strict_of_zero hNe
  have hSecond : pathLaurentDerivative S.factor (pathLaurentDerivative S.factor r) = 0 := by
    dsimp only [r]
    rw [map_sub, derivative_const, sub_zero, hAff]
  have h := (of_series r).derivative_twice S.factor_term
  rw [hSecond] at h
  have hN := S.positive
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
    (Int.cast_ne_zero.mpr (ne_of_gt hOrderR))) (Int.cast_ne_zero.mpr (show r.order + S.N ≠ 0 by omega)))
    (HahnSeries.leadingCoeff_ne_iff.mpr hNe)
  simpa only [HahnSeries.coeff_zero] using h.coeff.symm

private theorem diagonal_square_affine (hOrder : (S.b - S.a).order = 0) :
    pathLaurentDerivative S.factor (pathLaurentDerivative S.factor (S.σ ^ 2)) = 0 := by
  letI : Module K K⸨X⸩ := Algebra.toModule
  let D := pathLaurentDerivative S.factor
  have hFixed : D (S.b - S.a) = 0 := by rw [S.difference_constant hOrder, derivative_const]
  have hProduct (x : K⸨X⸩) : D (x * (S.b - S.a)) = D x * (S.b - S.a) := by
    rw [D.leibniz, hFixed, smul_zero, zero_add, smul_eq_mul, mul_comm]
  change D (D (S.σ ^ 2)) = 0
  rw [S.diagonal_square, hProduct, hProduct, S.gap_affine, zero_mul]

set_option maxHeartbeats 5700000 in
private theorem faster_ends_terms (hf : S.a.order < (S.b - S.a).order) :
    let U := S.u.leadingCoeff
    let V := S.v.leadingCoeff
    let T := S.σ.leadingCoeff
    let C := U⁻¹ + V⁻¹
    S.v.order = S.u.order ∧ V ^ 2 = -(U ^ 2) ∧ C ≠ 0 ∧
    LaurentTermAt (S.τ ^ 2 - S.σ ^ 2) (-S.u.order + 3 * S.σ.order) (-2 * C * T ^ 3) := by
  intro U V T C
  have hu := S.u_order
  have hv := S.v_order
  have hab := S.equal_end_orders
  have hVU : S.v.order = S.u.order := by omega
  have hU : U ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV : V ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hT : T ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hA := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hB := HahnSeries.leadingCoeff_ne_iff.mpr S.b_ne
  have hBlead : S.b.leadingCoeff = S.a.leadingCoeff := by
    have h := (of_series S.a).add ((of_series (S.b - S.a)).earlier hf)
    rw [add_zero, add_comm S.a, sub_add_cancel] at h
    exact h.leadingCoeff_eq hA
  have hSqU := S.p_term.mul (of_series S.a)
  rw [← S.u_square] at hSqU
  have hSqV := S.q_term.mul (of_series S.b)
  rw [← S.v_square] at hSqV
  have hUSq := ((of_series S.u).sq.compare hSqU (pow_ne_zero 2 hU) (mul_ne_zero S.parameter_ne hA)).2
  have hVSq := ((of_series S.v).sq.compare hSqV (pow_ne_zero 2 hV)
    (mul_ne_zero (neg_ne_zero.mpr S.parameter_ne) hB)).2
  change U ^ 2 = _ at hUSq
  change V ^ 2 = _ at hVSq
  have hOpp : V ^ 2 = -(U ^ 2) := by rw [hVSq, hBlead, hUSq, neg_mul]
  have hC : C ≠ 0 := by
    intro he
    have hInv : V⁻¹ = -U⁻¹ := eq_neg_of_add_eq_zero_right he
    have hVU : V = -U := inv_injective (by rw [inv_neg, hInv])
    rw [hVU, neg_sq] at hOpp
    exact (mul_ne_zero (by norm_num : (2 : K) ≠ 0) (pow_ne_zero 2 hU))
      (by linear_combination hOpp)
  obtain ⟨hTauOrder, hTauLead⟩ := S.attachment_of_faster_ends hf
  have hInvU : LaurentTermAt S.u⁻¹ (-S.u.order) U⁻¹ := (of_series S.u).inv hU
  have hInvV : LaurentTermAt S.v⁻¹ (-S.u.order) V⁻¹ := by rw [← hVU]; exact (of_series S.v).inv hV
  have hInvSum : LaurentTermAt (S.u⁻¹ + S.v⁻¹) (-S.u.order) C := hInvU.add hInvV
  have hTau : LaurentTermAt S.τ S.σ.order (-T) := by
    simpa only [hTauOrder, hTauLead, T] using of_series S.τ
  have hDiag : LaurentTermAt S.σ S.σ.order T := of_series S.σ
  have hCong : S.τ ^ 2 - S.σ ^ 2 = -(S.u⁻¹ + S.v⁻¹) * (S.τ * S.σ) * (S.τ - S.σ) := by
    have he : S.τ⁻¹ + S.σ⁻¹ = -(S.u⁻¹ + S.v⁻¹) := by linear_combination S.potential
    rw [← he]
    field_simp [S.attach_ne, S.diagonal_ne]
    ring
  refine ⟨hVU, hOpp, hC, ?_⟩
  rw [hCong]
  convert (hInvSum.neg.mul (hTau.mul hDiag)).mul (hTau.sub hDiag) using 1 <;> ring

private theorem correction_force (hOrder : (S.b - S.a).order = 0) :
    pathLaurentDerivative S.factor (pathLaurentDerivative S.factor (S.τ ^ 2 - S.σ ^ 2)) =
      algebraMap K K⸨X⸩ S.W * (-S.p * S.u⁻¹ ^ 3 - S.q * S.v⁻¹ ^ 3) := by
  letI : Module K K⸨X⸩ := Algebra.toModule
  let D := pathLaurentDerivative S.factor
  have hMul (x : K⸨X⸩) : D (algebraMap K K⸨X⸩ S.W * x) = algebraMap K K⸨X⸩ S.W * D x := by
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  change D (D (S.τ ^ 2 - S.σ ^ 2)) = _
  rw [map_sub, map_sub, S.diagonal_square_affine hOrder, sub_zero, S.attach_square, hMul, hMul, S.force_z]

set_option maxHeartbeats 5000000 in
/-- A linear divided end term gives an attachment correction whose
second derivative is larger than either triangle force. -/
theorem linear_end_growth_false (ha : S.a.order = -S.N) (hDiff : (S.b - S.a).order = 0) : False := by
  have hN := S.positive
  obtain ⟨hVU, _, hC, ht⟩ := S.faster_ends_terms (by omega)
  let U := S.u.leadingCoeff
  let V := S.v.leadingCoeff
  let T := S.σ.leadingCoeff
  let C := U⁻¹ + V⁻¹
  change C ≠ 0 at hC
  change LaurentTermAt (S.τ ^ 2 - S.σ ^ 2) (-S.u.order + 3 * S.σ.order) (-2 * C * T ^ 3) at ht
  let n := -S.u.order + 3 * S.σ.order
  have hu : S.u.order = -S.N := by have he := S.u_order; omega
  have hDiag := S.diagonal_order
  have hT : T ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hLead : -2 * C * T ^ 3 ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) hC) (pow_ne_zero 3 hT)
  have hForce := ht.derivative_twice S.factor_term
  have hG := S.factor_ne
  have hForceNe : S.factor.leadingCoeff ^ 2 * (n : K) * ((n + S.N : ℤ) : K) *
      (-2 * C * T ^ 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
      (Int.cast_ne_zero.mpr (by dsimp [n]; omega))) (Int.cast_ne_zero.mpr (by dsimp [n]; omega))) hLead
  rw [S.correction_force hDiff] at hForce
  have hU := (of_series S.u).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne)
  have hV := (of_series S.v).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne)
  rw [hu, neg_neg] at hU
  rw [hVU, hu, neg_neg] at hV
  have hR := (const S.W).mul ((S.p_term.neg.mul hU.cube).sub (S.q_term.mul hV.cube))
  rw [← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, zero_add] at hR
  have hBound := hR.index_le_of hForce hForceNe
  change -S.N + 3 * S.N ≤ n + 2 * S.N at hBound
  dsimp only [n] at hBound
  omega

set_option maxHeartbeats 7800000 in
/-- Half-linear growth gives different leading coefficients in the
divided end acceleration and in the attachment acceleration. -/
theorem half_linear_end_growth_false (ha : 2 * S.a.order = -S.N)
    (hDiff : (S.b - S.a).order = 0) : False := by
  let n := S.a.order
  let j := -S.u.order + 3 * S.σ.order
  let U := S.u.leadingCoeff
  let V := S.v.leadingCoeff
  let T := S.σ.leadingCoeff
  let C := U⁻¹ + V⁻¹
  let G := S.factor.leadingCoeff
  let A := S.a.leadingCoeff
  let P := S.P
  let W := S.W
  have hN := S.positive
  have hf : S.a.order < (S.b - S.a).order := by omega
  obtain ⟨hVU, hOpp, hC, ht⟩ := S.faster_ends_terms hf
  obtain ⟨hTau, hTauLead⟩ := S.attachment_of_faster_ends hf
  change V ^ 2 = -(U ^ 2) at hOpp
  change C ≠ 0 at hC
  change LaurentTermAt (S.τ ^ 2 - S.σ ^ 2) j (-2 * C * T ^ 3) at ht
  have hU : U ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV : V ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hT : T ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hG : G ≠ 0 := S.factor_ne
  have hA : A ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hW : W ≠ 0 := S.attachment_ne
  have hUSq := S.u_order
  have hDiag := S.diagonal_order
  have hτInv : LaurentTermAt S.τ⁻¹ (-S.σ.order) (-T⁻¹) := by
    have h := (of_series S.τ).inv (HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne)
    simpa only [hTau, hTauLead, inv_neg, T] using h
  have hALead : G ^ 2 * (n : K) * ((n + S.N : ℤ) : K) * A = W * T⁻¹ ^ 3 := by
    have hForce := ((const W).neg.mul hτInv.cube)
    rw [zero_add, ← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, ← S.force_a] at hForce
    have hTerm := (of_series S.a).derivative_twice S.factor_term
    have hTermNe : G ^ 2 * (n : K) * ((n + S.N : ℤ) : K) * A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
        (Int.cast_ne_zero.mpr (by dsimp [n]; omega))) (Int.cast_ne_zero.mpr (by dsimp [n]; omega))) hA
    have hForceNe : -W * (-T⁻¹) ^ 3 ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 3 (neg_ne_zero.mpr (inv_ne_zero hT)))
    have he := (hTerm.compare hForce hTermNe hForceNe).2
    rw [he]
    ring
  have hF := ht.derivative_twice S.factor_term
  rw [S.correction_force hDiff] at hF
  have hUInv : LaurentTermAt S.u⁻¹ (-S.u.order) U⁻¹ := (of_series S.u).inv hU
  have hVInv : LaurentTermAt S.v⁻¹ (-S.u.order) V⁻¹ := by
    rw [← hVU]
    exact (of_series S.v).inv hV
  have hR := (const W).mul ((S.p_term.neg.mul hUInv.cube).sub (S.q_term.mul hVInv.cube))
  rw [← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, zero_add,
    show -S.N + 3 * -S.u.order = j + 2 * S.N by dsimp [j]; omega] at hR
  have hCoeff : G ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * (-2 * C * T ^ 3) =
      W * (-P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3) := hF.coeff.symm.trans hR.coeff
  have hBetaSquare : U ^ 2 = P * A := by
    have h := S.p_term.mul (of_series S.a)
    rw [← S.u_square] at h
    exact ((of_series S.u).sq.compare h (pow_ne_zero 2 hU) (mul_ne_zero S.parameter_ne hA)).2
  have hInverse (x : K) (hx : x ≠ 0) : x ^ 2 * x⁻¹ ^ 3 = x⁻¹ := by
    field_simp [hx]
    ring
  have hRhs : A * (-P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3) = -C := by
    calc
      _ = -(P * A) * U⁻¹ ^ 3 + (P * A) * V⁻¹ ^ 3 := by ring
      _ = -(U ^ 2) * U⁻¹ ^ 3 - V ^ 2 * V⁻¹ ^ 3 := by rw [← hBetaSquare, hOpp]; ring
      _ = -(U ^ 2 * U⁻¹ ^ 3) - (V ^ 2 * V⁻¹ ^ 3) := by ring
      _ = _ := by rw [hInverse U hU, hInverse V hV]; dsimp only [C]; ring
  have hNcast : (S.N : K) = -2 * (n : K) := by
    exact_mod_cast (show S.N = -2 * n by dsimp [n]; omega)
  have hJcast : (j : K) = 3 * (n : K) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
    exact_mod_cast (show j * 2 = 3 * n by dsimp [j, n]; omega)
  have hInd : (j : K) * ((j + S.N : ℤ) : K) = (3 / 4 : K) * (n : K) * ((n + S.N : ℤ) : K) := by
    push_cast
    rw [hJcast, hNcast]
    ring
  have hLhs : A * (G ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * (-2 * C * T ^ 3)) =
      (-3 / 2 : K) * W * C := by
    calc
      _ = (-3 / 2 : K) * (G ^ 2 * (n : K) * ((n + S.N : ℤ) : K) * A) * C * T ^ 3 := by
        linear_combination -(2 * C * T ^ 3 * A * G ^ 2) * hInd
      _ = _ := by
        rw [hALead]
        field_simp [hT]
        ring
  have he := congrArg (fun x : K => A * x) hCoeff
  change A * (G ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * (-2 * C * T ^ 3)) =
    A * (W * (-P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3)) at he
  have hRight : A * (W * (-P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3)) = W * (-C) := by
    calc
      _ = W * (A * (-P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3)) := by ring
      _ = _ := by rw [hRhs]
  rw [hLhs, hRight] at he
  exact (mul_ne_zero hW hC) (by linear_combination -2 * he)

end

end SaariVerification.CriticalAttachedTriangleLaurentData
