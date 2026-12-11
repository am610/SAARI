import SaariVerification.FiniteAlternatingPathUnequalResidues

/-!
Beyond the critical middle delay, the middle square is affine. The
divided end correction then has a third derivative whose Laurent order
cannot match a multiple of the derivative of the reciprocal end length.
-/

namespace SaariVerification

open LaurentTermAt
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

noncomputable section

universe u

set_option maxHeartbeats 2200000 in
private theorem end_correction_false_at_laurent_pole {K : Type*} [Field K] [CharZero K]
    (G β γ : K⸨X⸩) (N : ℤ) (hN : 0 < N) (hG : G.leadingCoeff ≠ 0)
    (hβ : β.leadingCoeff ≠ 0) (hγ : γ ≠ 0)
    (hGterm : LaurentTermAt G N G.leadingCoeff) (hβterm : LaurentTermAt β (-N) β.leadingCoeff)
    (hMiddle : pathLaurentDerivative G (pathLaurentDerivative G (γ ^ 2)) = 0)
    (weight : K)
    (hForce : pathLaurentDerivative G (pathLaurentDerivative G
      (pathLaurentDerivative G (2 * β ^ 3 / γ))) =
      algebraMap K K⸨X⸩ weight * pathLaurentDerivative G β⁻¹) : False := by
  let j := γ.order
  have hγlead : γ.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_iff.mpr hγ
  have hγterm : LaurentTermAt γ j γ.leadingCoeff := of_series γ
  have hMiddleOrder : 2 * j = 0 ∨ 2 * j = -N := by
    by_cases hz : 2 * j = 0
    · exact Or.inl hz
    by_cases hNeg : 2 * j = -N
    · exact Or.inr hNeg
    exfalso
    have hTerm := hγterm.sq.derivative_twice hGterm
    rw [hMiddle] at hTerm
    have hNZ : 2 * j + N ≠ 0 := by omega
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
      (Int.cast_ne_zero.mpr hz)) (Int.cast_ne_zero.mpr hNZ)) (pow_ne_zero 2 hγlead)
    simpa only [HahnSeries.coeff_zero] using hTerm.coeff.symm
  have hTwo : LaurentTermAt (2 : K⸨X⸩) 0 (2 : K) := by
    have he := const (2 : K)
    rwa [← HahnSeries.C_apply, ← LaurentSeries.algebraMap_apply, map_ofNat] at he
  have hCorrection := (hTwo.mul hβterm.cube).mul (hγterm.inv hγlead)
  rw [← div_eq_mul_inv, zero_add] at hCorrection
  have hCorrectionNe : 2 * β.leadingCoeff ^ 3 * γ.leadingCoeff⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)) (inv_ne_zero hγlead)
  have hThird := (hCorrection.derivative_twice hGterm).derivative hGterm
  let i := 3 * -N + -j
  have hThirdNe : G.leadingCoeff * ((((i + 2 * N : ℤ) : K)) *
      (G.leadingCoeff ^ 2 * (i : K) * ((i + N : ℤ) : K) *
        (2 * β.leadingCoeff ^ 3 * γ.leadingCoeff⁻¹))) ≠ 0 := by
    rcases hMiddleOrder with he | he <;>
      exact mul_ne_zero hG (mul_ne_zero (Int.cast_ne_zero.mpr (by dsimp only [i]; omega))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hG)
          (Int.cast_ne_zero.mpr (by dsimp only [i]; omega)))
          (Int.cast_ne_zero.mpr (by dsimp only [i]; omega))) hCorrectionNe))
  have hIndex : i + 2 * N + N < 0 + (-(-N) + N) := by
    rcases hMiddleOrder with he | he <;> dsimp only [i] <;> omega
  have hConst : LaurentTermAt (algebraMap K K⸨X⸩ weight) 0 weight := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact const weight
  have hRight := hConst.mul ((hβterm.inv hβ).derivative hGterm)
  have hEarly := (hRight.earlier hIndex).coeff
  rw [hForce] at hThird
  exact hThirdNe (hThird.coeff.symm.trans hEarly)

private theorem end_correction_false_of_transport {k F K : Type*}
    [Field k] [Field F] [Algebra k F] [Field K] [CharZero K]
    (D : Derivation k F F) (β γ weight : F) (f : F →+* K⸨X⸩) (G : K⸨X⸩)
    (N : ℤ) (hN : 0 < N) (hG : G.leadingCoeff ≠ 0)
    (hβ : (f β).leadingCoeff ≠ 0) (hγ : γ ≠ 0)
    (hGterm : LaurentTermAt G N G.leadingCoeff) (hβterm : LaurentTermAt (f β) (-N) (f β).leadingCoeff)
    (hTransport : ∀ x, pathLaurentDerivative G (f x) = f (D x))
    (hMiddle : D (D (γ ^ 2)) = 0) (w : K) (hw : f weight = algebraMap K K⸨X⸩ w)
    (hForce : D (D (D (2 * β ^ 3 / γ))) = weight * D β⁻¹) : False := by
  apply end_correction_false_at_laurent_pole G (f β) (f γ) N hN hG hβ
    ((map_ne_zero f).mpr hγ) hGterm hβterm _ w
  · have hP : f (2 * β ^ 3 / γ) = 2 * f β ^ 3 / f γ := by
      simp only [map_div₀, map_mul, map_pow, map_ofNat]
    rw [← hP, ← map_inv₀ f β, hTransport, hTransport, hTransport, hForce, map_mul, hw, hTransport]
  · rw [← map_pow f γ 2, hTransport, hTransport, hMiddle, map_zero]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 3200000 in
/-- The divided end correction cannot satisfy a third-derivative
identity with a constant multiple of the derivative of the inverse end length. -/
theorem alternating_path_end_correction_false_over_curve {k B F : Type u}
    [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [Field F] [Algebra k F] [Algebra B F]
    [IsScalarTower k B F] [IsFractionRing B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg (derivationConstantSubfield D) F ≤ 1)
    (p q β γ scale weight : F) (hMove : D p ≠ 0) (hRate : D (D p) = 0)
    (hScale : scale ≠ 0) (hScaleD : D scale = 0) (hShift : D (q - p) = 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hSquare : β ^ 2 = scale * (p * q))
    (hMiddle : D (D (γ ^ 2)) = 0) (hWeight : D weight = 0)
    (hForce : D (D (D (2 * β ^ 3 / γ))) = weight * D β⁻¹) : False := by
  obtain ⟨E, hClosed, s, hs, i, δ, _, hiD, hiDim, hiConst⟩ :=
    exists_finite_curve_extension_with_closed_constants (B := B) D hDim
  let C := derivationConstantSubfield E
  letI : IsAlgClosed C := hClosed
  let kC : k →+* C := (algebraMap k (AlgebraicClosure F)).codRestrict C (fun a => E.map_algebraMap a)
  letI : Algebra k C := kC.toAlgebra
  letI : CharZero C := Algebra.charZero_of_charZero k C
  let B' := Algebra.adjoin C s
  letI : Algebra.FiniteType C B' :=
    (Subalgebra.fg_iff_finiteType B').mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨slope, hr⟩ := hiConst (D p) hRate
  obtain ⟨shift, ht⟩ := hiConst (q - p) hShift
  obtain ⟨a, ha⟩ := hiConst scale hScaleD
  obtain ⟨w, hw⟩ := hiConst weight hWeight
  have hSlope' : slope ≠ 0 := fun he => ((map_ne_zero i).mpr hMove)
    (by simpa only [he, map_zero] using hr.symm)
  have ha' : a ≠ 0 := fun he => ((map_ne_zero i).mpr hScale)
    (by simpa only [he, map_zero] using ha.symm)
  have hRate' := (hiD p).trans hr.symm
  have hMove' : δ (i p) ≠ 0 := hRate'.trans_ne ((map_ne_zero _).mpr hSlope')
  have hShift' : i q - i p = algebraMap C _ shift := by rw [← map_sub, ht]
  have hSq' : i β ^ 2 = algebraMap C _ a * (i p * i q) := by
    rw [← map_pow, hSquare, map_mul, map_mul, ha]
  refine with_laurent_chart_at_parameter_pole (R := B') hiDim δ (i p) hMove' ?_
  intro K _ _ _ g G hgD hPole
  obtain ⟨N, hN, hG, hβlead, hGterm, hβterm⟩ :=
    alternating_path_ends_laurent_terms δ (i p) (i q) (i β) shift slope a hSlope' ha'
      ((map_ne_zero i).mpr hβ) hRate' hShift' hSq' g G hgD hPole
  let f := g.toRingHom.comp i
  have hfD (x : F) : pathLaurentDerivative G (f x) = f (D x) := by
    change pathLaurentDerivative G (g (i x)) = g (i (D x))
    rw [hgD, hiD]
  have hW : f weight = algebraMap K K⸨X⸩ (algebraMap C K w) := by
    change g (i weight) = _
    calc
      g (i weight) = algebraMap C K⸨X⸩ w := (congrArg g hw.symm).trans (g.commutes w)
      _ = _ := by
        rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
        simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  exact end_correction_false_of_transport D β γ weight f G N hN hG hβlead hγ
    hGterm hβterm hfD hMiddle (algebraMap C K w) hW hForce

end

end SaariVerification
