import SaariVerification.FiniteAlternatingPathInfinityPlace

/-!
At a branch over a root of the weaker large factor, the maximal
length and the common small factor are units. Three derivatives of
the signed reciprocal correction have a stronger pole than the force.
-/

namespace SaariVerification

open LaurentTermAt
open scoped LaurentSeries

set_option maxHeartbeats 13500000 in
/-- The critical opposite-edge comparison fails at a branch where the
moving weak factor vanishes and the common divided factor is a unit. -/
theorem critical_opposite_attached_triangle_false_at_branch {k F K : Type*}
    [Field k] [CharZero k] [Field F] [Field K] [CharZero K] [Algebra k F] [Algebra k K]
    (D : Derivation k F F) (p q C β γ η : F)
    (rate sum scale w weight α c₀ c₁ c₂ : k)
    (hRate : rate ≠ 0) (hSum : sum ≠ 0) (hScale : scale ≠ 0) (hw : w ≠ 0)
    (hα : α ^ 2 = scale * sum) (hc : c₀ + c₂ * α ≠ 0)
    (hDp : D p = algebraMap k F rate) (hTotal : p + q = algebraMap k F sum)
    (hβ : β ^ 2 = algebraMap k F scale * (q - p))
    (hC : C = algebraMap k F c₀ + algebraMap k F c₁ * p + algebraMap k F c₂ * β)
    (hγ : γ ≠ 0) (hη : η ≠ 0) (hγSq : γ ^ 2 = p * C) (hηSq : η ^ 2 = q * C)
    (hForce : D (D (D (2 * (β ^ 3 * (γ⁻¹ + η⁻¹))))) =
      algebraMap k F weight * β⁻¹ ^ 3 +
        algebraMap k F w * D ((γ⁻¹ + η⁻¹) / C))
    (g : F →ₐ[k] K⸨X⸩) (G : K⸨X⸩)
    (hgD : ∀ y, pathLaurentDerivative G (g y) = g (D y))
    (hBranch : (g ((β - algebraMap k F α)⁻¹)).order < 0) : False := by
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let κ := algebraMap k K
  let j := algebraMap K K⸨X⸩
  have ground (a : k) : g (algebraMap k F a) = j (κ a) := by
    rw [g.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    simp only [κ, j, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  have hConst (a : K) : LaurentTermAt (j a) 0 a := by
    rw [show j a = HahnSeries.single (0 : ℤ) a by
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]]
    exact const a
  have hα₀ : α ≠ 0 := fun he => (mul_ne_zero hScale hSum) (by rw [← hα, he, zero_pow (by decide)])
  have hαK : κ α ≠ 0 := (map_ne_zero κ).mpr hα₀
  have hCLead : κ c₀ + κ c₂ * κ α ≠ 0 := by
    rw [← map_mul, ← map_add]
    exact (map_ne_zero κ).mpr hc
  let T := g (β - algebraMap k F α)
  let N := T.order
  let A := T.leadingCoeff
  have hTn : T ≠ 0 := by
    intro he
    rw [map_inv₀, show g (β - algebraMap k F α) = T from rfl, he, inv_zero,
      HahnSeries.order_zero] at hBranch
    omega
  have hAn : A ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hTn
  have hT : LaurentTermAt T N A := of_series T
  have hN : 0 < N := by
    rw [map_inv₀, show g (β - algebraMap k F α) = T from rfl,
      (hT.inv hAn).order_eq (inv_ne_zero hAn)] at hBranch
    omega
  have hβExpr : g β = j (κ α) + T := by
    rw [← ground, show T = g (β - algebraMap k F α) from rfl, ← map_add]
    congr 1
    ring
  have hβT : LaurentTermAt (g β) 0 (κ α) := by
    rw [hβExpr]
    simpa only [add_zero] using (hConst (κ α)).add (hT.earlier hN)
  let scaleF := algebraMap k F scale
  let a := algebraMap k F α
  have hScaleF : 2 * scaleF ≠ 0 := mul_ne_zero (by norm_num) ((map_ne_zero (algebraMap k F)).mpr hScale)
  have haSq : a ^ 2 = scaleF * algebraMap k F sum := by
    dsimp only [a, scaleF]
    rw [← map_pow, hα, map_mul]
  have hPExpr : p = (2 * scaleF)⁻¹ * (-((β - a) * (β + a))) := by
    apply mul_left_cancel₀ hScaleF
    rw [← mul_assoc, mul_inv_cancel₀ hScaleF, one_mul]
    linear_combination hβ - haSq + scaleF * hTotal
  have hGnd : g (2 * scaleF)⁻¹ = j ((2 * κ scale)⁻¹) := by
    simp only [scaleF, map_inv₀, map_mul, map_ofNat, ground]
  have hβPlus := hβT.add (hConst (κ α))
  rw [show κ α + κ α = 2 * κ α by ring] at hβPlus
  have hPP := ((hConst ((2 * κ scale)⁻¹)).mul ((hT.mul hβPlus).neg))
  simp only [add_zero, zero_add] at hPP
  let P := (2 * κ scale)⁻¹ * -(A * (2 * κ α))
  have hPn : P ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num)
    ((map_ne_zero κ).mpr hScale))) (neg_ne_zero.mpr (mul_ne_zero hAn (mul_ne_zero (by norm_num) hαK)))
  have hpT : LaurentTermAt (g p) N P := by
    rw [hPExpr, map_mul, hGnd, map_neg, map_mul, map_add, ground]
    exact hPP
  have hqT : LaurentTermAt (g q) 0 (κ sum) := by
    have hq : g q = j (κ sum) - g p := by
      rw [← ground, ← map_sub]
      congr 1
      linear_combination hTotal
    rw [hq]
    simpa only [sub_zero] using (hConst (κ sum)).sub (hpT.earlier hN)
  have hCT : LaurentTermAt (g C) 0 (κ c₀ + κ c₂ * κ α) := by
    have hp0 := (hConst (κ c₁)).mul (hpT.earlier hN)
    simp only [zero_add, mul_zero] at hp0
    have hC0 := ((hConst (κ c₀)).add hp0).add ((hConst (κ c₂)).mul hβT)
    simp only [zero_add, add_zero] at hC0
    rw [hC, map_add, map_add, map_mul, map_mul, ground, ground, ground]
    exact hC0
  let M := (g γ).order
  let V := (g γ).leadingCoeff
  have hγT : LaurentTermAt (g γ) M V := of_series _
  have hV : V ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero g).mpr hγ)
  have hγProduct := hpT.mul hCT
  rw [add_zero, ← map_mul, ← hγSq, map_pow] at hγProduct
  have hM : 2 * M = N := (hγT.sq.compare hγProduct (pow_ne_zero _ hV)
    (mul_ne_zero hPn hCLead)).1
  have hMp : 0 < M := by omega
  let W := (g η).leadingCoeff
  have hW : W ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr ((map_ne_zero g).mpr hη)
  have hηProduct := hqT.mul hCT
  rw [add_zero, ← map_mul, ← hηSq, map_pow] at hηProduct
  have hηOrder : (g η).order = 0 := by
    have he := ((of_series (g η)).sq.compare hηProduct (pow_ne_zero _ hW)
      (mul_ne_zero ((map_ne_zero κ).mpr hSum) hCLead)).1
    omega
  have hηT : LaurentTermAt (g η) 0 W := by simpa only [W, hηOrder] using of_series (g η)
  have hS : LaurentTermAt ((g γ)⁻¹ + (g η)⁻¹) (-M) V⁻¹ := by
    have he := hηT.inv hW
    rw [neg_zero] at he
    simpa only [add_zero] using (hγT.inv hV).add (he.earlier (by omega))
  have hG0 : G ≠ 0 := by
    intro he
    have h := hgD p
    rw [he, scaledLaurentEuler_apply, zero_mul, hDp, ground] at h
    exact ((map_ne_zero j).mpr ((map_ne_zero κ).mpr hRate)) h.symm
  have hGLead : G.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hG0
  have hFall := hpT.derivative (of_series G)
  rw [hgD, hDp, ground] at hFall
  have hTime := (hFall.compare (hConst (κ rate))
    (mul_ne_zero hGLead (mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hPn)) ((map_ne_zero κ).mpr hRate)).1
  have hGT : LaurentTermAt G (-N) G.leadingCoeff := by
    simpa only [show G.order = -N by omega] using of_series G
  have hLeft := (hConst (2 : K)).mul (hβT.cube.mul hS)
  have hTwo : j (2 : K) = 2 := map_ofNat j 2
  simp only [mul_zero, zero_add, hTwo] at hLeft
  have hL0 : (2 : K) * ((κ α) ^ 3 * V⁻¹) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ hαK) (inv_ne_zero hV))
  have hLeftD := ((hLeft.derivative hGT).derivative hGT).derivative hGT
  have oneStep (n₀ : ℤ) (hn₀ : n₀ < 0) (x : K) (hx : x ≠ 0) :
      G.leadingCoeff * ((n₀ : K) * x) ≠ 0 :=
    mul_ne_zero hGLead (mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_lt hn₀)) hx)
  have hLeftNe := oneStep (-M + -N + -N) (by omega) _
    (oneStep (-M + -N) (by omega) _ (oneStep (-M) (by omega) _ hL0))
  have hWeak := hS.mul (hCT.inv hCLead)
  simp only [neg_zero, add_zero] at hWeak
  have hWeakD := (hConst (κ w)).mul (hWeak.derivative hGT)
  simp only [zero_add] at hWeakD
  have hWeakNe := mul_ne_zero ((map_ne_zero κ).mpr hw) (oneStep (-M) (by omega) _
    (mul_ne_zero (inv_ne_zero hV) (inv_ne_zero hCLead)))
  have hSelf := (hConst (κ weight)).mul ((hβT.inv hαK).cube)
  simp only [neg_zero, mul_zero, add_zero] at hSelf
  have hRight := (hSelf.earlier (show -M + -N < 0 by omega)).add hWeakD
  simp only [zero_add] at hRight
  let L₀ := 2 * (β ^ 3 * (γ⁻¹ + η⁻¹))
  let R₀ := (γ⁻¹ + η⁻¹) / C
  have hLMap : g L₀ = 2 * ((g β) ^ 3 * ((g γ)⁻¹ + (g η)⁻¹)) := by
    simp only [L₀, map_mul, map_ofNat, map_pow, map_add, map_inv₀]
  have hRMap : g R₀ = ((g γ)⁻¹ + (g η)⁻¹) * (g C)⁻¹ := by
    simp only [R₀, map_div₀, map_mul, map_add, map_inv₀, div_eq_mul_inv]
  have hTransport : pathLaurentDerivative G (pathLaurentDerivative G (pathLaurentDerivative G (g L₀))) =
      g (D (D (D L₀))) := by
    rw [hgD L₀, hgD (D L₀), hgD (D (D L₀))]
  change D (D (D L₀)) = algebraMap k F weight * β⁻¹ ^ 3 + algebraMap k F w * D R₀ at hForce
  have hMapped : pathLaurentDerivative G (pathLaurentDerivative G (pathLaurentDerivative G
      (2 * ((g β) ^ 3 * ((g γ)⁻¹ + (g η)⁻¹))))) =
      j (κ weight) * (g β)⁻¹ ^ 3 +
        j (κ w) * pathLaurentDerivative G (((g γ)⁻¹ + (g η)⁻¹) * (g C)⁻¹) := by
    rw [← hLMap, hTransport, hForce, map_add, map_mul, map_mul, ground, ground, map_pow, map_inv₀,
      ← hgD R₀, hRMap]
  rw [hMapped] at hLeftD
  have hOrder := (hLeftD.compare hRight hLeftNe hWeakNe).1
  omega

end SaariVerification
