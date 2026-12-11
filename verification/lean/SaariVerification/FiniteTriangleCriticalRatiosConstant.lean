import SaariVerification.FiniteTriangleCriticalRatioLocal
import SaariVerification.LocalQuadraticRoots
import SaariVerification.NormalizedPolynomialTransverse
import SaariVerification.RationalFunctionFieldFinite

/-!
The divided zero-energy triangle over a one-dimensional affine function
field cannot have a varying signed-length ratio.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 650000 in
/-- With zero kinetic product and zero signed potential, the three signed
    lengths have constant ratios on a one-dimensional differential
    function field. A varying ratio would give a transverse place above
    its zero, with regular circular ratios and incompatible force orders. -/
theorem critical_triangle_signed_length_ratios_constant {k B F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Field F]
    [Algebra k B] [Algebra.FiniteType k B] [Algebra B F] [IsFractionRing B F]
    [Algebra k F] [IsScalarTower k B F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hU : (∑ i, (β i)⁻¹) = 0) (hT : (∑ i, D (x i) * D (y i)) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i) :
    ∀ i, D (β i / β 0) = 0 := by
  let charF : CharZero F := Algebra.charZero_of_charZero k F
  letI : CharZero F := charF
  let t := β 2 / β 0
  obtain ⟨-, hSigned⟩ := triangle_zero_potential_ratio β hβ hU
  change β 1 / β 0 = -t / (1 + t) at hSigned
  have hConstant : D t = 0 := by
    by_contra hVar
    have hD : D ≠ 0 := by
      intro h
      apply hVar
      rw [h, Derivation.zero_apply]
    obtain ⟨hP, hR⟩ := critical_triangle_cross_pairings_constant D β x y hβ hSq hU hT hForceX hForceY
    obtain ⟨p₀, hp₀⟩ := derivation_constants_of_trdeg_le_one D hD hDim hP
    obtain ⟨r₀, hr₀⟩ := derivation_constants_of_trdeg_le_one D hD hDim hR
    let ep : k[X] →ₐ[k] F := aeval t
    have hInj : Function.Injective ep := aeval_injective_of_nonconstant_derivative D t hVar
    let e : RatFunc k →ₐ[k] F := IsFractionRing.liftAlgHom hInj
    letI : Algebra (RatFunc k) F := e.toRingHom.toAlgebra
    letI : Algebra k[X] F := ep.toRingHom.toAlgebra
    letI : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun b => (e.commutes b).symm)
    letI : IsScalarTower k k[X] F := IsScalarTower.of_algebraMap_eq (fun b => (ep.commutes b).symm)
    have hEval (q : k[X]) : e (algebraMap k[X] (RatFunc k) q) = ep q :=
      IsFractionRing.lift_algebraMap (K := RatFunc k) hInj q
    letI : IsScalarTower k[X] (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun q => (hEval q).symm)
    letI : FiniteDimensional (RatFunc k) F := finiteDimensional_over_rational_of_affine_function_field (B := B) hDim
    let δ : Derivation k F F := (D t)⁻¹ • D
    have hδ : δ t = 1 := inv_mul_cancel₀ hVar
    have hTime (v : F) : D v = D t * δ v := by
      change D v = D t * ((D t)⁻¹ * D v)
      rw [← mul_assoc, mul_inv_cancel₀ hVar, one_mul]
    have hδX : δ (algebraMap k[X] F X) = 1 := by
      change δ (aeval t X) = 1
      rwa [aeval_X]
    obtain ⟨Q, hQ, hUnder, -, hDvr, f, hf, hLift⟩ := exists_normalized_polynomial_place (F := F) (0 : k)
    letI : Q.IsPrime := hQ
    let R := k[X]
    let C₀ := integralClosure R F
    let A := Localization.AtPrime Q
    letI : IsDiscreteValuationRing A := hDvr
    let M := algebraMap R C₀
    let J := algebraMap C₀ A
    let algKA : Algebra k A := (J.comp (M.comp (algebraMap k R))).toAlgebra
    let algAF : Algebra A F := f.toAlgebra
    letI : Algebra k A := algKA
    letI : Algebra A F := algAF
    letI : IsScalarTower C₀ A F := IsScalarTower.of_algebraMap_eq (fun c => (hLift c).symm)
    letI : IsFractionRing C₀ F := integralClosure.isFractionRing_of_finite_extension (RatFunc k) F
    have hFrac : IsFractionRing A F := fractionField_of_prime_localization Q f hLift
    letI : IsFractionRing A F := hFrac
    have hMap (q : R) : f (J (M q)) = algebraMap R F q :=
      (hLift _).trans (IsScalarTower.algebraMap_apply R C₀ F q).symm
    have hGround (c : k) : algebraMap A F (algebraMap k A c) = algebraMap k F c :=
      (hMap (algebraMap k R c)).trans (IsScalarTower.algebraMap_apply k R F c).symm
    let θ := J (M X)
    have hθ : f θ = t := (hMap X).trans (aeval_X (R := k) (x := t))
    have hθR : IsLocalRing.residue A θ = 0 := by
      have he := normalized_polynomial_place_residue_eval (F := F) (0 : k) Q hUnder (X : k[X])
      simpa only [eval_X, map_zero] using he
    have hOneρ : IsLocalRing.residue A (1 + θ) = 1 := by
      rw [map_add (IsLocalRing.residue A) 1 θ, map_one, hθR, add_zero]
    have hOne : IsUnit (1 + θ) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
      rw [hOneρ]; exact one_ne_zero)
    let w := hOne.unit
    have hw : f (w : A) = 1 + f θ := by rw [hOne.unit_spec, map_add, map_one]
    let Xf := (x 2 - x 0) / (x 1 - x 0)
    let Yf := (y 2 - y 0) / (y 1 - y 0)
    let S := 1 + θ ^ 2 - (θ * (↑w⁻¹ : A)) ^ 2
    obtain ⟨-, -, -, hXY, hSum⟩ := triangle_circular_shape_equations β x y (hβ 0) hSq
    have hXY' : Xf * Yf = algebraMap A F (θ ^ 2) := by
      change Xf * Yf = f (θ ^ 2)
      rw [map_pow, hθ]
      exact hXY
    have hSum' : Xf + Yf = algebraMap A F S := by
      change Xf + Yf = f S
      change Xf + Yf = 1 + t ^ 2 - (β 1 / β 0) ^ 2 at hSum
      rw [hSum, hSigned, neg_div, neg_sq]
      simp only [S, map_sub, map_add, map_one, map_pow, map_mul, map_units_inv, hw, hθ, div_eq_mul_inv]
    obtain ⟨⟨Xₐ, hXₐ⟩, ⟨Yₐ, hYₐ⟩⟩ := integrally_closed_quadratic_roots_regular Xf Yf S (θ ^ 2) hSum' hXY'
    obtain ⟨z, hz, m, hRegular, d, hTransverse⟩ :=
      normalized_polynomial_place_transverse_scaling δ hδX 0 Q hUnder f hf hLift
    have hδθ : δ (algebraMap A F θ) = 1 := by change δ (f θ) = 1; rwa [hθ]
    have hVar' : D (algebraMap A F θ) ≠ 0 := by change D (f θ) ≠ 0; rwa [hθ]
    have hTime' (v : F) : D v = D (algebraMap A F θ) * δ v := by change D v = D (f θ) * δ v; rw [hθ, ← hTime]
    let contradictionAtZero := @critical_triangle_ratio_zero_local_false k A F
      ‹Field k› ‹CharZero k› (inferInstanceAs (CommRing (Localization.AtPrime Q)))
      (inferInstanceAs (IsDomain (Localization.AtPrime Q))) hDvr ‹Field F› charF
      algKA ‹Algebra k F› algAF hFrac
    refine contradictionAtZero ?_ D δ (z := z) ?_ m ?_ d ?_
      β x y hβ hSq hCenterX hCenterY hU hT hForceX hForceY p₀ r₀ hp₀ hr₀
      θ Xₐ Yₐ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hGround
    · exact hz
    · change ∀ b : A, f z ^ m * δ (f b) ∈ f.range
      exact hRegular
    · change f z ^ m * δ (f z) = f (d : A)
      exact hTransverse
    · exact hθR
    · change f θ = t
      exact hθ
    · exact hXₐ
    · exact hYₐ
    · exact hδθ
    · exact hVar'
    · exact hTime'
  intro i
  fin_cases i
  · change D (β 0 / β 0) = 0
    rw [div_self (hβ 0), D.map_one_eq_zero]
  · change D (β 1 / β 0) = 0
    rw [hSigned]
    simp only [D.leibniz_div, map_neg, map_add, D.map_one_eq_zero, hConstant, zero_add,
      neg_zero, smul_eq_mul, mul_zero, sub_zero]
  · exact hConstant

end SaariVerification
