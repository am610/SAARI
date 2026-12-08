import SaariVerification.FiniteAttachedTriangleCriticalBounded
import SaariVerification.FiniteAttachedTriangleCriticalFaster

/-!
Ratios with the diagonal remove the common affine parameter from the
bounded case. Their first corrections are determined by the common
tail in the two divided end coordinates.
-/

namespace SaariVerification.CriticalAttachedTriangleLaurentData

open LaurentTermAt
open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem laurent_constant_term (a : K) :
    LaurentTermAt (algebraMap K K⸨X⸩ a) 0 a := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact const a

set_option maxHeartbeats 2900000 in
private theorem ratio_tail {a f err : K⸨X⸩}
    (A f₀ base α : K) (hA : A ≠ 0) (hf₀ : f₀ ≠ 0) (j : ℤ) (hj : 0 < j)
    (ha : LaurentTermAt a 0 A) (hf : LaurentTermAt f 0 f₀)
    (hTail : LaurentTermAt (a - algebraMap K K⸨X⸩ A) j α) (hErr : LaurentTermAt err j 0)
    (hProduct : a * f ^ 2 = algebraMap K K⸨X⸩ base + err) :
    LaurentTermAt (f - algebraMap K K⸨X⸩ f₀) j (-f₀ * α / (2 * A)) := by
  let F₀ := algebraMap K K⸨X⸩ f₀
  let A₀ := algebraMap K K⸨X⸩ A
  have hF₀ : LaurentTermAt F₀ 0 f₀ := laurent_constant_term f₀
  have hBase : base = A * f₀ ^ 2 := by
    have haF := ha.mul hf.sq
    rw [hProduct] at haF
    have ht := (laurent_constant_term base).add (hErr.earlier hj)
    rw [add_zero] at ht
    exact ht.coeff.symm.trans haF.coeff
  have hSquare : a * (f ^ 2 - F₀ ^ 2) = err - (a - A₀) * F₀ ^ 2 := by
    have hVal : algebraMap K K⸨X⸩ base = A₀ * F₀ ^ 2 := by
      dsimp only [A₀, F₀]
      rw [hBase, map_mul, map_pow]
    linear_combination hProduct + hVal
  have hTailProduct := hTail.mul hF₀.sq
  simp only [mul_zero, add_zero] at hTailProduct
  have hSquareTerm := hErr.sub hTailProduct
  rw [zero_sub, ← hSquare] at hSquareTerm
  have hDifference := (ha.inv hA).mul hSquareTerm
  rw [neg_zero, zero_add, ← mul_assoc, inv_mul_cancel₀ (ha.ne_zero hA), one_mul] at hDifference
  have hPlus := hf.add hF₀
  change LaurentTermAt (f + F₀) 0 (f₀ + f₀) at hPlus
  rw [← two_mul] at hPlus
  have hPlusNe : (2 : K) * f₀ ≠ 0 := mul_ne_zero (by norm_num) hf₀
  have hFinish := (hPlus.inv hPlusNe).mul hDifference
  rw [neg_zero, zero_add] at hFinish
  have hLin : (f + F₀)⁻¹ * (f ^ 2 - F₀ ^ 2) = f - F₀ := by
    apply mul_left_cancel₀ (hPlus.ne_zero hPlusNe)
    rw [← mul_assoc, mul_inv_cancel₀ (hPlus.ne_zero hPlusNe), one_mul]
    ring
  rw [hLin] at hFinish
  convert hFinish using 1
  field_simp [hA, hf₀]
  ring

private theorem critical_bounded_scalar_contradiction
    (G A W T j : K) (hW : W ≠ 0) (hT : T ≠ 0)
    (hA : G ^ 2 * (5 * j ^ 2) * A = -W * T⁻¹ ^ 3)
    (hAttach : G ^ 2 * (12 * j ^ 2) * T ^ 2 = -W * (2 / (A * T)))
    (hANe : A ≠ 0) : False := by
  have hOne : T⁻¹ ^ 3 * T ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hT, one_pow]
  have hFirst : G ^ 2 * (5 * j ^ 2) * A * T ^ 3 = -W := by
    rw [hA, mul_assoc, hOne, mul_one]
  have hSecond : G ^ 2 * (12 * j ^ 2) * A * T ^ 3 = -2 * W := by
    calc
      _ = (G ^ 2 * (12 * j ^ 2) * T ^ 2) * (A * T) := by ring
      _ = _ := by rw [hAttach]; field_simp [hANe, hT]; ring
  have h := show (2 : K) * W = 0 by linear_combination 12 * hFirst - 5 * hSecond
  exact (mul_ne_zero (by norm_num) hW) h

variable (S : CriticalAttachedTriangleLaurentData K)

set_option maxHeartbeats 4300000 in
/-- The first nonconstant term of a bounded divided coordinate has
order one fourth of the order of the time factor. -/
theorem bounded_end_tail (ha : S.a.order = 0) (hτ : 4 * S.τ.order = -3 * S.N) :
    let a₀ := S.a.leadingCoeff
    let tail := S.a - algebraMap K K⸨X⸩ a₀
    let α := tail.leadingCoeff
    let j := tail.order
    0 < j ∧ 4 * j = S.N ∧ α ≠ 0 ∧
      S.factor.leadingCoeff ^ 2 * (5 * (j : K) ^ 2) * α = -S.W * S.τ.leadingCoeff⁻¹ ^ 3 := by
  intro a₀ tail α j
  letI : Module K K⸨X⸩ := Algebra.toModule
  let D := pathLaurentDerivative S.factor
  have hTail : LaurentTermAt tail 0 0 := by
    have h := of_series S.a
    rw [ha] at h
    have he := h.sub (laurent_constant_term a₀)
    change LaurentTermAt tail 0 (a₀ - a₀) at he
    rwa [sub_self] at he
  have hDConst : D (algebraMap K K⸨X⸩ a₀) = 0 := D.map_algebraMap _
  have hForce : D (D tail) = -algebraMap K K⸨X⸩ S.W * S.τ⁻¹ ^ 3 := by
    dsimp only [tail]
    rw [map_sub, hDConst, sub_zero, S.force_a]
  have hW : (algebraMap K K⸨X⸩) S.W ≠ 0 := (map_ne_zero _).mpr S.attachment_ne
  have hForceNe : -algebraMap K K⸨X⸩ S.W * S.τ⁻¹ ^ 3 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 3 (inv_ne_zero S.attach_ne))
  have hTailNe : tail ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hForce
    exact hForceNe hForce.symm
  have hj : 0 < j := hTail.strict_of_zero hTailNe
  have hα : α ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hTailNe
  have hN := S.positive
  have hTerm := (of_series tail).derivative_twice S.factor_term
  have hTermNe : S.factor.leadingCoeff ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * α ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
      (Int.cast_ne_zero.mpr hj.ne')) (Int.cast_ne_zero.mpr (show j + S.N ≠ 0 by omega))) hα
  have hAttachLead := HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne
  have hAttachTerm := (laurent_constant_term S.W).neg.mul ((of_series S.τ).inv hAttachLead).cube
  rw [zero_add, ← hForce] at hAttachTerm
  have hResult := hTerm.compare hAttachTerm hTermNe
    (mul_ne_zero (neg_ne_zero.mpr S.attachment_ne) (pow_ne_zero 3 (inv_ne_zero hAttachLead)))
  have hOrder : 4 * j = S.N := by have he := hResult.1; change j + 2 * S.N = _ at he; omega
  have hNcast : (S.N : K) = 4 * (j : K) := by exact_mod_cast hOrder.symm
  have hCoef := hResult.2
  change S.factor.leadingCoeff ^ 2 * (j : K) * ((j + S.N : ℤ) : K) * α = _ at hCoef
  push_cast at hCoef
  rw [hNcast] at hCoef
  exact ⟨hj, hOrder, hα, by linear_combination hCoef⟩

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 13000000 in
/-- Bounded divided end coordinates contradict the first correction
of the reciprocal sum and the leading attachment acceleration. -/
theorem bounded_end_growth_false (ha : S.a.order = 0) (hDiff : (S.b - S.a).order = 0)
    (hParameter : ∃ c : K, S.q + S.p = algebraMap K K⸨X⸩ c) : False := by
  obtain ⟨c, hc⟩ := hParameter
  obtain ⟨hτ, hLeadPot, hCube⟩ := S.bounded_end_pole_order ha hDiff
  obtain ⟨hj, hIndex, hα, hForceA⟩ := S.bounded_end_tail ha hτ
  let A := S.a.leadingCoeff
  let B := S.b.leadingCoeff
  let α := (S.a - algebraMap K K⸨X⸩ A).leadingCoeff
  let j := (S.a - algebraMap K K⸨X⸩ A).order
  let U := S.u.leadingCoeff
  let V := S.v.leadingCoeff
  let T := S.σ.leadingCoeff
  let Γ := S.τ.leadingCoeff
  let P := S.P
  let W := S.W
  let G := S.factor.leadingCoeff
  let Δ := (S.b - S.a).leadingCoeff
  let k := S.u.order
  let f := S.σ / S.u
  let g := S.σ / S.v
  let h := S.σ / S.τ
  let F₀ := T * U⁻¹
  let G₀ := T * V⁻¹
  let R := -P * U⁻¹ ^ 3 - (-P) * V⁻¹ ^ 3
  change 0 < j at hj
  change 4 * j = S.N at hIndex
  change α ≠ 0 at hα
  have hN := S.positive
  have hA : A ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.a_ne
  have hB : B ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.b_ne
  have hU : U ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.u_ne
  have hV : V ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.v_ne
  have hT : T ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.diagonal_ne
  have hΓ : Γ ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr S.attach_ne
  have hP : P ≠ 0 := S.parameter_ne
  have hW : W ≠ 0 := S.attachment_ne
  have hF₀ : F₀ ≠ 0 := mul_ne_zero hT (inv_ne_zero hU)
  have hG₀ : G₀ ≠ 0 := mul_ne_zero hT (inv_ne_zero hV)
  have hb : S.b.order = 0 := S.equal_end_orders.symm.trans ha
  have hu : 2 * k = -S.N := by have he := S.u_order; dsimp only [k]; omega
  have hv : S.v.order = k := by have he := S.v_order; omega
  have hσ : S.σ.order = k := by have he := S.diagonal_order; omega
  have hAterm : LaurentTermAt S.a 0 A := by rw [← ha]; exact of_series S.a
  have hBterm : LaurentTermAt S.b 0 B := by rw [← hb]; exact of_series S.b
  have hTailA : LaurentTermAt (S.a - algebraMap K K⸨X⸩ A) j α := of_series _
  have hDelta : S.b - S.a = algebraMap K K⸨X⸩ Δ := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact S.difference_constant hDiff
  have hHead : Δ = B - A := by
    have ht := hBterm.sub hAterm
    rw [hDelta] at ht
    exact (laurent_constant_term Δ).coeff.symm.trans ht.coeff
  have hTailB : LaurentTermAt (S.b - algebraMap K K⸨X⸩ B) j α := by
    have he : S.b - algebraMap K K⸨X⸩ B = S.a - algebraMap K K⸨X⸩ A := by
      rw [hHead, map_sub] at hDelta
      linear_combination hDelta
    rwa [he]
  have hDiagTerm : LaurentTermAt S.σ k T := by rw [← hσ]; exact of_series S.σ
  have hUInv : LaurentTermAt S.u⁻¹ (-k) U⁻¹ := (of_series S.u).inv hU
  have hVInv : LaurentTermAt S.v⁻¹ (-k) V⁻¹ := by rw [← hv]; exact (of_series S.v).inv hV
  have hFterm : LaurentTermAt f 0 F₀ := by
    have he := hDiagTerm.mul hUInv
    rw [add_neg_cancel] at he
    simpa only [f, div_eq_mul_inv, F₀] using he
  have hGterm : LaurentTermAt g 0 G₀ := by
    have he := hDiagTerm.mul hVInv
    rw [add_neg_cancel] at he
    simpa only [g, div_eq_mul_inv, G₀] using he
  have hHterm : LaurentTermAt h j (T * Γ⁻¹) := by
    have he := hDiagTerm.mul ((of_series S.τ).inv hΓ)
    rw [show k + -S.τ.order = j by omega] at he
    simpa only [h, div_eq_mul_inv] using he
  have hpNe : S.p ≠ 0 := S.p_term.ne_zero hP
  have hqNe : S.q ≠ 0 := S.q_term.ne_zero (neg_ne_zero.mpr hP)
  have hSplit (s a p : K⸨X⸩) (ha : a ≠ 0) (he : s ^ 2 = p * a) :
      a * (S.σ / s) ^ 2 = S.σ ^ 2 * p⁻¹ := by
    rw [div_pow, he, div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (a * a⁻¹) * (S.σ ^ 2 * p⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha, one_mul]
  let fErr := algebraMap K K⸨X⸩ (c * Δ) * S.p⁻¹
  let gErr := algebraMap K K⸨X⸩ (-(c * Δ)) * S.q⁻¹
  have hFprod : S.a * f ^ 2 = algebraMap K K⸨X⸩ (-2 * Δ) + fErr := by
    have he : S.q - S.p = algebraMap K K⸨X⸩ c - 2 * S.p := by linear_combination hc
    rw [show f = S.σ / S.u from rfl, hSplit S.u S.a S.p S.a_ne S.u_square,
      S.diagonal_square, he, hDelta]
    dsimp only [fErr]
    simp only [map_mul, map_neg, map_ofNat]
    field_simp [hpNe]
    ring
  have hGprod : S.b * g ^ 2 = algebraMap K K⸨X⸩ (2 * Δ) + gErr := by
    have he : S.q - S.p = 2 * S.q - algebraMap K K⸨X⸩ c := by linear_combination -hc
    rw [show g = S.σ / S.v from rfl, hSplit S.v S.b S.q S.b_ne S.v_square,
      S.diagonal_square, he, hDelta]
    dsimp only [gErr]
    simp only [map_mul, map_neg, map_ofNat]
    field_simp [hqNe]
    ring
  have hjN : j < S.N := by omega
  have hFErr : LaurentTermAt fErr j 0 := by
    have he := (laurent_constant_term (c * Δ)).mul (S.p_term.inv hP)
    rw [neg_neg, zero_add] at he
    exact he.earlier hjN
  have hGErr : LaurentTermAt gErr j 0 := by
    have he := (laurent_constant_term (-(c * Δ))).mul (S.q_term.inv (neg_ne_zero.mpr hP))
    rw [neg_neg, zero_add] at he
    exact he.earlier hjN
  have hFtail := ratio_tail A F₀ (-2 * Δ) α hA hF₀ j hj hAterm hFterm hTailA hFErr hFprod
  have hGtail := ratio_tail B G₀ (2 * Δ) α hB hG₀ j hj hBterm hGterm hTailB hGErr hGprod
  have hSum : f + g + 1 + h = 0 := by
    dsimp only [f, g, h]
    simp only [div_eq_mul_inv]
    have he := congrArg (fun x : K⸨X⸩ => S.σ * x) S.potential
    simp only [mul_add, mul_inv_cancel₀ S.diagonal_ne, mul_zero] at he
    exact he
  have hConstSum : F₀ + G₀ + 1 = 0 := by
    have he := congrArg (fun x : K => T * x) hLeadPot
    change T * (U⁻¹ + V⁻¹ + T⁻¹) = T * 0 at he
    simpa only [mul_add, mul_inv_cancel₀ hT, mul_zero, F₀, G₀] using he
  have hConstSeries : algebraMap K K⸨X⸩ F₀ + algebraMap K K⸨X⸩ G₀ + 1 = 0 := by
    rw [← map_one (algebraMap K K⸨X⸩), ← map_add, ← map_add, hConstSum, map_zero]
  have hTailSum : f - algebraMap K K⸨X⸩ F₀ + (g - algebraMap K K⸨X⸩ G₀) + h = 0 := by
    linear_combination hSum - hConstSeries
  have hCoefTerm := (hFtail.add hGtail).add hHterm
  rw [hTailSum] at hCoefTerm
  have hBalance : -F₀ * α / (2 * A) + (-G₀ * α / (2 * B)) + T * Γ⁻¹ = 0 := by
    simpa only [HahnSeries.coeff_zero] using hCoefTerm.coeff.symm
  have hUSq : U ^ 2 = P * A := by
    have he := S.p_term.mul hAterm
    rw [← S.u_square] at he
    exact ((of_series S.u).sq.compare he (pow_ne_zero 2 hU) (mul_ne_zero hP hA)).2
  have hVSq : V ^ 2 = -P * B := by
    have he := S.q_term.mul hBterm
    rw [← S.v_square] at he
    exact ((of_series S.v).sq.compare he (pow_ne_zero 2 hV) (mul_ne_zero (neg_ne_zero.mpr hP) hB)).2
  have hInvForce (b u p : K) (hb : b ≠ 0) (hu : u ≠ 0) (hs : u ^ 2 = p * b) :
      u⁻¹ / b = p * u⁻¹ ^ 3 := by
    apply (div_eq_iff hb).mpr
    calc
      _ = u ^ 2 * u⁻¹ ^ 3 := by field_simp [hu]; ring
      _ = _ := by rw [hs]; ring
  have hBalanceLeft : -F₀ * α / (2 * A) + (-G₀ * α / (2 * B)) = (T * α / 2) * R := by
    calc
      _ = -(T * α / 2) * (U⁻¹ / A + V⁻¹ / B) := by
        dsimp only [F₀, G₀]
        field_simp [hA, hB]
        ring
      _ = _ := by
        rw [hInvForce A U P hA hU hUSq, hInvForce B V (-P) hB hV hVSq]
        dsimp only [R]
        ring
  rw [hBalanceLeft] at hBalance
  have hRecip : R = -(2 / (α * Γ)) := by
    apply (eq_neg_iff_add_eq_zero).mpr
    have hFactor : T * (α / 2) ≠ 0 := mul_ne_zero hT (div_ne_zero hα (by norm_num))
    apply mul_left_cancel₀ hFactor
    rw [mul_zero]
    calc
      _ = (T * α / 2) * R + T * Γ⁻¹ := by
        field_simp [hα, hΓ]
        ring
      _ = 0 := hBalance
  have hForceZ := (S.p_term.neg.mul hUInv.cube).sub (S.q_term.mul hVInv.cube)
  rw [← S.force_z] at hForceZ
  have hR : R ≠ 0 := by rw [hRecip]; exact neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero hα hΓ))
  have hZorder : S.z.order = -6 * j := by have he := S.attachment_order; omega
  have hZ := (of_series S.z).derivative_twice S.factor_term
  have hZNe : G ^ 2 * (S.z.order : K) * ((S.z.order + S.N : ℤ) : K) * S.z.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 S.factor_ne)
      (Int.cast_ne_zero.mpr (show S.z.order ≠ 0 by omega)))
      (Int.cast_ne_zero.mpr (show S.z.order + S.N ≠ 0 by omega)))
      (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne)
  have hZcoef := (hZ.compare hForceZ hZNe hR).2
  change G ^ 2 * (S.z.order : K) * ((S.z.order + S.N : ℤ) : K) * S.z.leadingCoeff = R at hZcoef
  have hZcast : (S.z.order : K) = -6 * (j : K) := by exact_mod_cast hZorder
  have hNcast : (S.N : K) = 4 * (j : K) := by exact_mod_cast hIndex.symm
  push_cast at hZcoef
  rw [hZcast, hNcast] at hZcoef
  have hEqZ : G ^ 2 * (12 * (j : K) ^ 2) * S.z.leadingCoeff = R := by linear_combination hZcoef
  have hAttachSquare : Γ ^ 2 = W * S.z.leadingCoeff := by
    have he := (laurent_constant_term W).mul (of_series S.z)
    rw [← S.attach_square] at he
    exact ((of_series S.τ).sq.compare he (pow_ne_zero 2 hΓ)
      (mul_ne_zero hW (HahnSeries.leadingCoeff_ne_iff.mpr S.z_ne))).2
  have hAttach : G ^ 2 * (12 * (j : K) ^ 2) * Γ ^ 2 = -W * (2 / (α * Γ)) := by
    calc
      _ = W * (G ^ 2 * (12 * (j : K) ^ 2) * S.z.leadingCoeff) := by rw [hAttachSquare]; ring
      _ = _ := by rw [hEqZ, hRecip]; ring
  exact critical_bounded_scalar_contradiction G α W Γ (j : K) hW hΓ hForceA hAttach hα

end

end SaariVerification.CriticalAttachedTriangleLaurentData
