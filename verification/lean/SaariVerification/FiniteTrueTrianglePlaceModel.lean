import SaariVerification.FiniteTrueTrianglePolynomialPlace
import SaariVerification.DifferentialRationalParameter
import SaariVerification.FiniteTrueTriangleHigherProportional
import SaariVerification.RationalFunctionFieldFinite
import SaariVerification.NormalizedPolynomialTransverse

namespace SaariVerification

open Polynomial

universe u

private theorem true_triangle_affine_in_parameter {k F : Type*}
    [Field k] [Field F] [Algebra k F] (d : Derivation k F F) (h y : F)
    (hh : d h = 1) (hy : d (d y) = 0) :
    ∃ m b : derivationConstantSubfield d, y = (m : F) * h + (b : F) := by
  let K := derivationConstantSubfield d
  let m : K := ⟨d y, hy⟩
  let b : K := ⟨y - d y * h, by
    change d (y - d y * h) = 0
    rw [map_sub, d.leibniz, hh, hy, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, mul_one, sub_self]⟩
  refine ⟨m, b, ?_⟩
  change y = d y * h + (y - d y * h)
  ring

set_option maxHeartbeats 3600000 in
/-- A varying affine separation normalized to have derivative one gives
the polynomial model for the true triangle's leading signed lengths. -/
theorem finite_true_triangle_exterior_polynomial_model {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (d : Derivation k F F) (h B : F) (hh : d h = 1)
    (hAffine : d (d B) = 0) (hB : B ≠ 0)
    (a b scale : derivationConstantSubfield d) (r : Fin 4 → F)
    (hInner : r 0 ^ 2 = (scale : F) * h * B) (hShort : r 1 ^ 2 = -(h * B))
    (hPair : r 2 ^ 2 = (b : F) * ((a : F) + h / 3))
    (hThird : r 3 ^ 2 = (b : F) * ((a : F) - 2 * h / 3)) :
    let K := derivationConstantSubfield d
    ∃ slope intercept : K, (slope ≠ 0 ∨ intercept ≠ 0) ∧
      B = aeval h (C slope * X + C intercept) ∧
      ∀ j, r j ^ 2 = aeval h (trueTrianglePlaceRadicands a b scale slope intercept j) := by
  intro K
  classical
  obtain ⟨slope, intercept, hRepresentation⟩ := true_triangle_affine_in_parameter d h B hh hAffine
  have hCoefficients : slope ≠ 0 ∨ intercept ≠ 0 := by
    by_contra! hZero
    apply hB
    rw [hRepresentation, hZero.1, hZero.2]
    simp
  have hEval : B = aeval h (C slope * X + C intercept) := by
    simp only [map_add, map_mul, aeval_C, aeval_X]
    exact hRepresentation
  have hConst (x : derivationConstantSubfield d) :
      (algebraMap (derivationConstantSubfield d) F) x = (x : F) := rfl
  refine ⟨slope, intercept, hCoefficients, hEval, ?_⟩
  intro j
  fin_cases j
  · change r 0 ^ 2 = aeval h (C scale * X * (C slope * X + C intercept))
    rw [map_mul, map_mul, aeval_C, aeval_X, ← hEval]
    exact hInner
  · change r 1 ^ 2 = aeval h (-(X * (C slope * X + C intercept)))
    rw [map_neg, map_mul, aeval_X, ← hEval]
    exact hShort
  · change r 2 ^ 2 = aeval h (C b * (C a + C (1 / 3) * X))
    rw [hPair]
    simp only [map_mul, map_add, aeval_C, aeval_X]
    rw [map_div₀, map_one, map_ofNat, hConst a, hConst b]
    ring
  · change r 3 ^ 2 = aeval h (C b * (C a - C (2 / 3) * X))
    rw [hThird]
    simp only [map_mul, map_sub, aeval_C, aeval_X]
    rw [map_div₀, map_ofNat, map_ofNat, hConst a, hConst b]
    ring

set_option maxHeartbeats 4500000 in
/-- The vanishing third derivative gives the proportional internal
squares needed for the polynomial exterior-place construction. -/
theorem finite_true_triangle_exterior_polynomial_model_of_third_derivative {k F : Type*}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (d : Derivation k F F) (h B Q : F) (hh : d h = 1)
    (hAffineB : d (d B) = 0) (hAffineQ : d (d Q) = 0) (hB : B ≠ 0)
    (a b : derivationConstantSubfield d) (r : Fin 4 → F) (hr : ∀ j, r j ≠ 0)
    (hInner : r 0 ^ 2 = h * Q) (hShort : r 1 ^ 2 = -(h * B))
    (hPair : r 2 ^ 2 = (b : F) * ((a : F) + h / 3))
    (hThird : r 3 ^ 2 = (b : F) * ((a : F) - 2 * h / 3))
    (hIdentity : d (d (d (2 * (r 0) ^ 3 / r 1))) = 0) :
    let K := derivationConstantSubfield d
    ∃ scale slope intercept : K, scale ≠ 0 ∧ (slope ≠ 0 ∨ intercept ≠ 0) ∧
      B = aeval h (C slope * X + C intercept) ∧
      ∀ j, r j ^ 2 = aeval h (trueTrianglePlaceRadicands a b scale slope intercept j) := by
  intro K
  obtain ⟨f, hEval, _⟩ := exists_rational_parameter_derivation_closed d h hh
  obtain ⟨mB, bB, hB'⟩ := true_triangle_affine_in_parameter d h B hh hAffineB
  obtain ⟨mQ, bQ, hQ'⟩ := true_triangle_affine_in_parameter d h Q hh hAffineQ
  let H := algebraMap K[X] (RatFunc K) X
  have hH : f H = h := (hEval X).trans (aeval_X _)
  have hE : r 0 ^ 2 = f H * ((mQ : F) * h + (bQ : F)) := by
    rw [hH, ← hQ']
    exact hInner
  have hT : r 1 ^ 2 = -(f H * ((mB : F) * h + (bB : F))) := by
    rw [hH, ← hB']
    exact hShort
  obtain ⟨scale, hScale, hProportion⟩ := finite_true_triangle_higher_products_proportional d h hh
    f hEval H mQ bQ mB bB (r 0) (r 1) (hr 0) (hr 1) hE hT hIdentity
  have hProduct : r 0 ^ 2 = (scale : F) * h * B := by
    rw [hProportion, hShort, neg_neg, mul_assoc]
  obtain ⟨slope, intercept, hLine, hAffine, hRadicands⟩ :=
    finite_true_triangle_exterior_polynomial_model d h B hh hAffineB hB a b scale r hProduct hShort hPair hThird
  exact ⟨scale, slope, intercept, hScale, hLine, hAffine, hRadicands⟩

/-- A normalized exterior place with unit internal signed lengths. -/
def TrueTriangleExteriorPlaceExists {K F : Type*} [Field K] [Field F] [Algebra K[X] F]
    (a : K) (r : Fin 4 → F) : Prop :=
  let C := integralClosure K[X] F
  ∃ (ξ : K) (i : Fin 4), (i = 2 ∨ i = 3) ∧ (ξ = -3 * a ∨ ξ = 3 * a / 2) ∧
    ∃ (p : Ideal C) (_hp : p.IsPrime),
      p.under K[X] = RingHom.ker (evalRingHom ξ) ∧ IsDiscreteValuationRing (Localization.AtPrime p) ∧
      ∃ (f : Localization.AtPrime p →+* F) (lift : Fin 4 → Localization.AtPrime p), Function.Injective f ∧
        (∀ c : C, f (algebraMap C _ c) = algebraMap C F c) ∧ (∀ j, f (lift j) = r j) ∧
        ¬IsUnit (lift i) ∧ (∀ j, j ≠ i → IsUnit (lift j)) ∧
        (∑ j, (r j)⁻¹) ∉ f.range

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 5700000 in
/-- Realize the selected exterior place inside an affine function
field carrying the true triangle's leading signed lengths. -/
theorem finite_true_triangle_exterior_place_from_affine_field {k F : Type u}
    [Field k] [Field F] [CharZero F] [Algebra k F]
    (d : Derivation k F F) (h B Q : F) (hh : d h = 1)
    (hAffineB : d (d B) = 0) (hAffineQ : d (d Q) = 0) (hB : B ≠ 0)
    (a b : derivationConstantSubfield d) (ha : a ≠ 0) (hb : b ≠ 0)
    (r : Fin 4 → F) (hr : ∀ j, r j ≠ 0)
    (hInner : r 0 ^ 2 = h * Q) (hShort : r 1 ^ 2 = -(h * B))
    (hPair : r 2 ^ 2 = (b : F) * ((a : F) + h / 3))
    (hThird : r 3 ^ 2 = (b : F) * ((a : F) - 2 * h / 3))
    (hIdentity : d (d (d (2 * (r 0) ^ 3 / r 1))) = 0) :
    let K := derivationConstantSubfield d
    ∀ [Algebra K[X] F], (∀ p : K[X], algebraMap K[X] F p = aeval h p) →
      ∀ (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
      [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F],
      Algebra.trdeg K F ≤ 1 → TrueTriangleExteriorPlaceExists a r := by
  intro K _ hPoly R _ _ _ _ _ _ _ hDim
  have hModel := finite_true_triangle_exterior_polynomial_model_of_third_derivative d h B Q hh hAffineB hAffineQ hB
    a b r hr hInner hShort hPair hThird hIdentity
  dsimp only at hModel
  rcases hModel with ⟨scale, slope, intercept, hs, hLine, _, hRadicands⟩
  have hParameter := exists_rational_parameter_derivation_closed d h hh
  dsimp only at hParameter
  rcases hParameter with ⟨g, hEval, _⟩
  letI : Algebra (RatFunc K) F := g.toAlgebra
  letI : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algHom g
  letI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap K[X] F p = g (algebraMap K[X] (RatFunc K) p)
    exact (hPoly p).trans (hEval p).symm
  letI : FiniteDimensional (RatFunc K) F :=
    finiteDimensional_over_rational_of_affine_function_field (k := K) (B := R) hDim
  exact finite_true_triangle_exterior_polynomial_place a b scale slope intercept ha hb hs hLine r hr
    (fun j => (hRadicands j).trans (hPoly _).symm)

/-- A normalized exterior place with a fraction field and transverse derivative. -/
def TrueTriangleTransverseExteriorPlaceExists {K F : Type*}
    [Field K] [Field F] [Algebra K F] [Algebra K[X] F]
    (D : Derivation K F F) (a : K) (r : Fin 4 → F) : Prop :=
    let C := integralClosure K[X] F
    ∃ (ξ : K) (i : Fin 4), (i = 2 ∨ i = 3) ∧ (ξ = -3 * a ∨ ξ = 3 * a / 2) ∧
      ∃ (p : Ideal C) (_hp : p.IsPrime),
        p.under K[X] = RingHom.ker (evalRingHom ξ) ∧ IsDiscreteValuationRing (Localization.AtPrime p) ∧
        let A := Localization.AtPrime p
        ∃ (f : A →+* F) (lift : Fin 4 → A), Function.Injective f ∧
          (letI : Algebra A F := f.toAlgebra; IsFractionRing A F) ∧
          (∀ c : C, f (algebraMap C _ c) = algebraMap C F c) ∧ (∀ j, f (lift j) = r j) ∧
          ¬IsUnit (lift i) ∧ (∀ j, j ≠ i → IsUnit (lift j)) ∧ (∑ j, (r j)⁻¹) ∉ f.range ∧
          ∃ (z : A), Irreducible z ∧ ∃ (m : ℕ) (speed : Aˣ),
            (∀ b : A, f z ^ m * D (f b) ∈ f.range) ∧ f z ^ m * D (f z) = f (speed : A)

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 5200000 in
/-- The selected exterior place is a fraction ring chart with a
transverse scaling of the normalized affine parameter derivative. -/
theorem TrueTriangleExteriorPlaceExists.transverse_fraction_field {K F : Type*}
    [Field K] [CharZero K] [Field F] [Algebra K F]
    [Algebra K[X] F] [IsScalarTower K K[X] F]
    [Algebra (RatFunc K) F] [IsScalarTower K[X] (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    (D : Derivation K F F) (hX : D (algebraMap K[X] F X) = 1)
    (a : K) (r : Fin 4 → F) (hPlace : TrueTriangleExteriorPlaceExists a r) :
    TrueTriangleTransverseExteriorPlaceExists D a r := by
  let C := integralClosure K[X] F
  rcases hPlace with ⟨ξ, i, hi, hTarget, p, hp, hUnder, hDvr, f, lift, hf, hMap, hLift, hZero, hUnit, hPole⟩
  letI : p.IsPrime := hp
  let A := Localization.AtPrime p
  letI : IsDiscreteValuationRing A := hDvr
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension (RatFunc K) F
  have hFraction : letI : Algebra A F := f.toAlgebra; IsFractionRing A F :=
    fractionField_of_prime_localization p f hMap
  obtain ⟨z, hz, m, hRegular, speed, hTransverse⟩ :=
    normalized_polynomial_place_transverse_scaling D hX ξ p hUnder f hf hMap
  exact ⟨ξ, i, hi, hTarget, p, hp, hUnder, hDvr, f, lift, hf, hFraction, hMap, hLift,
    hZero, hUnit, hPole, z, hz, m, speed, hRegular, hTransverse⟩

/-- Dividing by the nonzero constant rate of an affine coordinate
makes its derivative one and scales every iterated derivative by the
corresponding power of the reciprocal rate. -/
theorem affine_residue_derivation_normalization {k F : Type*}
    [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (h : F)
    (hMove : D h ≠ 0) (hAffine : D (D h) = 0) :
    let d : Derivation k F F := (D h)⁻¹ • D
    d h = 1 ∧ ∀ n y, ((d : F → F)^[n]) y = ((D h)⁻¹) ^ n * ((D : F → F)^[n]) y := by
  intro d
  let u := (D h)⁻¹
  have hu : D u = 0 := by
    change D (D h)⁻¹ = 0
    rw [D.leibniz_inv, hAffine, smul_zero]
  have hMul (n : ℕ) (x : F) : D (u ^ n * x) = u ^ n * D x := by
    rw [D.leibniz, D.leibniz_pow, hu]
    simp only [smul_eq_mul, mul_zero, nsmul_zero, smul_zero, add_zero]
  refine ⟨inv_mul_cancel₀ hMove, ?_⟩
  intro n y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change u * D (u ^ n * ((D : F → F)^[n]) y) = u ^ (n + 1) * D (((D : F → F)^[n]) y)
    rw [hMul, pow_succ]
    ring

end SaariVerification
