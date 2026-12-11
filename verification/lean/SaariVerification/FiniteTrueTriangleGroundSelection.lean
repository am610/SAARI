import SaariVerification.FiniteTrueTrianglePlaceModel

namespace SaariVerification

open Polynomial

universe u

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 8000000 in
/-- Over the algebraically closed constants of the residue curve, the
varying inner separation selects a transverse exterior place. The
physical residue derivation differs from the normalized one by a unit
in the ground field. -/
theorem finite_true_triangle_ground_exterior_place {C F B : Type u}
    [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]
    [CommRing B] [IsDomain B] [Algebra C B] [Algebra.FiniteType C B]
    [Algebra B F] [IsScalarTower C B F] [IsFractionRing B F]
    (D : Derivation C F F) (hDim : Algebra.trdeg C F ≤ 1)
    (h b q : F) (hMove : D h ≠ 0) (hAffine : D (D h) = 0)
    (hB : D (D b) = 0) (hQ : D (D q) = 0) (hb : b ≠ 0)
    (a v : C) (ha : a ≠ 0) (hv : v ≠ 0)
    (r : Fin 4 → F) (hr : ∀ j, r j ≠ 0)
    (hInner : r 0 ^ 2 = h * q) (hShort : r 1 ^ 2 = -(h * b))
    (hPair : r 2 ^ 2 = algebraMap C F v * (algebraMap C F a + h / 3))
    (hThird : r 3 ^ 2 = algebraMap C F v * (algebraMap C F a - 2 * h / 3))
    (hIdentity : D (D (D (2 * (r 0) ^ 3 / r 1))) = 0) :
    letI : Algebra C[X] F := (aeval h : C[X] →ₐ[C] F).toRingHom.toAlgebra
    ∃ (d : Derivation C F F) (rate : Cˣ),
      (∀ x, D x = algebraMap C F (rate : C) * d x) ∧
      TrueTriangleTransverseExteriorPlaceExists d a r := by
  letI : CharZero F := Algebra.charZero_of_charZero C F
  let e : C[X] →ₐ[C] F := aeval h
  letI : Algebra C[X] F := e.toRingHom.toAlgebra
  have hEval (p : C[X]) : algebraMap C[X] F p = aeval h p := rfl
  letI : IsScalarTower C C[X] F := IsScalarTower.of_algebraMap_eq fun p => by
    rw [hEval, Polynomial.algebraMap_apply, aeval_C]
    rfl
  let d : Derivation C F F := (D h)⁻¹ • D
  obtain ⟨hParam, hIterated⟩ := affine_residue_derivation_normalization D h hMove hAffine
  change d h = 1 at hParam
  have hd : d ≠ 0 := fun he => one_ne_zero (hParam.symm.trans (by rw [he, Derivation.zero_apply]))
  have hD : D ≠ 0 := fun he => hMove (by rw [he, Derivation.zero_apply])
  obtain ⟨rate, hRate⟩ := derivation_constants_of_trdeg_le_one D hD hDim hAffine
  have hRate₀ : rate ≠ 0 := fun he => hMove (by rw [he, map_zero] at hRate; exact hRate.symm)
  let rateUnit := (isUnit_iff_ne_zero.mpr hRate₀).unit
  have hPhysical (x : F) : D x = algebraMap C F (rateUnit : C) * d x := by
    rw [IsUnit.unit_spec, hRate]
    change D x = D h * ((D h)⁻¹ * D x)
    rw [← mul_assoc, mul_inv_cancel₀ hMove, one_mul]
  have hSecond (x : F) (hx : D (D x) = 0) : d (d x) = 0 := by
    have hn := hIterated 2 x
    change d (d x) = (D h)⁻¹ ^ 2 * D (D x) at hn
    rw [hn, hx, mul_zero]
  have hThirdDerivative : d (d (d (2 * (r 0) ^ 3 / r 1))) = 0 := by
    have hn := hIterated 3 (2 * (r 0) ^ 3 / r 1)
    change d (d (d (2 * (r 0) ^ 3 / r 1))) =
      (D h)⁻¹ ^ 3 * D (D (D (2 * (r 0) ^ 3 / r 1))) at hn
    rw [hn, hIdentity, mul_zero]
  let K := derivationConstantSubfield d
  let aK : K := ⟨algebraMap C F a, d.map_algebraMap a⟩
  let vK : K := ⟨algebraMap C F v, d.map_algebraMap v⟩
  obtain ⟨scaleK, slopeK, interceptK, hScaleK, hLineK, _, hRad⟩ :=
    finite_true_triangle_exterior_polynomial_model_of_third_derivative d h b q hParam
      (hSecond b hB) (hSecond q hQ) hb aK vK r hr hInner hShort hPair hThird hThirdDerivative
  obtain ⟨scale, hScale⟩ := derivation_constants_of_trdeg_le_one d hd hDim scaleK.property
  obtain ⟨slope, hSlope⟩ := derivation_constants_of_trdeg_le_one d hd hDim slopeK.property
  obtain ⟨intercept, hIntercept⟩ := derivation_constants_of_trdeg_le_one d hd hDim interceptK.property
  have hNonzero {x : C} {xK : K} (he : algebraMap C F x = (xK : F)) (hx : xK ≠ 0) : x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact hx (Subtype.ext he.symm)
  have hScale₀ : scale ≠ 0 := hNonzero hScale hScaleK
  have hLine : slope ≠ 0 ∨ intercept ≠ 0 := hLineK.imp (hNonzero hSlope) (hNonzero hIntercept)
  have hS : algebraMap K F scaleK = algebraMap C F scale := hScale.symm
  have hM : algebraMap K F slopeK = algebraMap C F slope := hSlope.symm
  have hB₀ : algebraMap K F interceptK = algebraMap C F intercept := hIntercept.symm
  have hRad' (j : Fin 4) : r j ^ 2 =
      algebraMap C[X] F (trueTrianglePlaceRadicands a v scale slope intercept j) := by
    rw [hEval]
    fin_cases j
    · change r 0 ^ 2 = _
      rw [hRad 0]
      change aeval h (Polynomial.C scaleK * X * (Polynomial.C slopeK * X + Polynomial.C interceptK)) =
        aeval h (Polynomial.C scale * X * (Polynomial.C slope * X + Polynomial.C intercept))
      simp only [map_mul, map_add, aeval_C, aeval_X]
      rw [hS, hM, hB₀]
    · change r 1 ^ 2 = _
      rw [hRad 1]
      change aeval h (-(X * (Polynomial.C slopeK * X + Polynomial.C interceptK))) =
        aeval h (-(X * (Polynomial.C slope * X + Polynomial.C intercept)))
      simp only [map_neg, map_mul, map_add, aeval_C, aeval_X]
      rw [hM, hB₀]
    · change r 2 ^ 2 = _
      rw [hPair]
      change _ = aeval h (Polynomial.C v * (Polynomial.C a + Polynomial.C (1 / 3 : C) * X))
      simp only [map_mul, map_add, aeval_C, aeval_X, map_div₀, map_one, map_ofNat]
      ring
    · change r 3 ^ 2 = _
      rw [hThird]
      change _ = aeval h (Polynomial.C v * (Polynomial.C a - Polynomial.C (2 / 3 : C) * X))
      simp only [map_mul, map_sub, aeval_C, aeval_X, map_div₀, map_ofNat]
      ring
  have he : Function.Injective e := aeval_injective_of_nonconstant_derivative D h hMove
  let g : RatFunc C →ₐ[C] F := IsFractionRing.liftAlgHom he
  letI : Algebra (RatFunc C) F := g.toAlgebra
  letI : IsScalarTower C (RatFunc C) F := IsScalarTower.of_algHom g
  letI : IsScalarTower C[X] (RatFunc C) F := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap (K := RatFunc C) he p).symm
  letI : FiniteDimensional (RatFunc C) F := finiteDimensional_over_rational_of_affine_function_field (B := B) hDim
  have hX : d (algebraMap C[X] F X) = 1 := by rw [hEval, aeval_X]; exact hParam
  have hPlace : TrueTriangleExteriorPlaceExists a r :=
    finite_true_triangle_exterior_polynomial_place a v scale slope intercept ha hv hScale₀ hLine r hr hRad'
  exact ⟨d, rateUnit, hPhysical, hPlace.transverse_fraction_field d hX a r⟩

end SaariVerification
