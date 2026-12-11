import SaariVerification.FiniteTrueTrianglePlaceModel

namespace SaariVerification

open Polynomial

universe u

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 6500000 in
/-- The normalized affine true-triangle data give a transverse
exterior place over the differential constants. The derivative
on the coefficient field is the original normalized derivative. -/
theorem finite_true_triangle_transverse_place_from_affine_field {k F : Type u}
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
    ∀ (R : Type u) [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
      [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F],
    Algebra.trdeg K F ≤ 1 →
    letI : Algebra K[X] F := (aeval h : K[X] →ₐ[K] F).toRingHom.toAlgebra
    ∃ D : Derivation K F F, (∀ x, D x = d x) ∧ TrueTriangleTransverseExteriorPlaceExists D a r := by
  intro K R _ _ _ _ _ _ _ hDim
  let φ : K[X] →ₐ[K] F := aeval h
  letI : Algebra K[X] F := φ.toRingHom.toAlgebra
  have hPoly (p : K[X]) : algebraMap K[X] F p = aeval h p := rfl
  letI : IsScalarTower K K[X] F := IsScalarTower.of_algebraMap_eq fun x => by
    rw [hPoly, Polynomial.algebraMap_apply, aeval_C]
    simp
  obtain ⟨g, hEval, _⟩ := exists_rational_parameter_derivation_closed d h hh
  letI : Algebra (RatFunc K) F := g.toAlgebra
  letI : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algHom g
  letI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap K[X] F p = g (algebraMap K[X] (RatFunc K) p)
    exact (hPoly p).trans (hEval p).symm
  letI : FiniteDimensional (RatFunc K) F :=
    finiteDimensional_over_rational_of_affine_function_field (k := K) (B := R) hDim
  let D : Derivation K F F :=
    { toFun := d
      map_add' := map_add d
      map_smul' := fun c x => by
        change d ((c : F) * x) = (c : F) * d x
        rw [d.leibniz, smul_eq_mul, smul_eq_mul, c.property, mul_zero, add_zero]
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := d.leibniz }
  have hDX : D (algebraMap K[X] F X) = 1 := by
    rw [hPoly, aeval_X]
    exact hh
  have hPlace := finite_true_triangle_exterior_place_from_affine_field d h B Q hh hAffineB hAffineQ hB a b
    ha hb r hr hInner hShort hPair hThird hIdentity (hPoly) R hDim
  exact ⟨D, fun _ => rfl, hPlace.transverse_fraction_field D hDX a r⟩

end SaariVerification
