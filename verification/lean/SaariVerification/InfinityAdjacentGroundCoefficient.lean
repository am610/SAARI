import SaariVerification.InfinityAdjacentExteriorPlace
import SaariVerification.RationalFunctionFieldFinite
import SaariVerification.FiniteTrueTrianglePlaceModel

namespace SaariVerification

open Polynomial

universe u

set_option synthInstance.maxHeartbeats 235000 in
set_option maxHeartbeats 10000000 in
/-- Affine residues over the closed differential constants give the
coefficient place at the common zero of the exterior pair. -/
theorem infinity_adjacent_ground_exterior_place {K F B : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    [Algebra B F] [IsFractionRing B F] [IsScalarTower K B F]
    (D : Derivation K F F) (hDim : Algebra.trdeg K F ≤ 1)
    (h x y β : F) (hMove : D h ≠ 0) (hAffine : D (D h) = 0)
    (c l a : K) (hc : c ≠ 0) (hl : l ≠ 0) (ha : a ≠ 0) :
    let m := algebraMap K F
    3 * x - h = m c → (3 * y - m l) * m c = 4 * h * m l → β ^ 2 = h * m a →
    ∀ r : Fin 4 → F, (∀ j, r j ≠ 0) →
    (∀ j, r j ^ 2 = (![ -(h * m l), x * y, (x - h) * y, x * (y - m l)] : Fin 4 → F) j) →
    letI : Algebra K[X] F := (aeval h : K[X] →ₐ[K] F).toRingHom.toAlgebra
    ∃ (d : Derivation K F F) (rate : Kˣ),
      (∀ v, D v = algebraMap K F (rate : K) * d v) ∧ InfinityAdjacentExteriorPlaceExists d c β r := by
  intro m hX hY hB r hr hSq
  letI : CharZero F := Algebra.charZero_of_charZero K F
  let e : K[X] →ₐ[K] F := aeval h
  letI : Algebra K[X] F := e.toRingHom.toAlgebra
  letI : IsScalarTower K K[X] F := IsScalarTower.of_algebraMap_eq fun t => by
    change algebraMap K F t = aeval h (algebraMap K K[X] t)
    rw [Polynomial.algebraMap_apply, aeval_C]
    rfl
  have he : Function.Injective e := aeval_injective_of_nonconstant_derivative D h hMove
  let f : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom he
  letI : Algebra (RatFunc K) F := f.toAlgebra
  letI : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algHom f
  letI : IsScalarTower K[X] (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun p =>
    (IsFractionRing.lift_algebraMap (K := RatFunc K) he p).symm
  letI : FiniteDimensional (RatFunc K) F := finiteDimensional_over_rational_of_affine_function_field (B := B) hDim
  let d : Derivation K F F := (D h)⁻¹ • D
  obtain ⟨hParam, _⟩ := affine_residue_derivation_normalization D h hMove hAffine
  have hParam' : d (algebraMap K[X] F X) = 1 := by
    change d (aeval h X) = 1
    rw [aeval_X]
    exact hParam
  have hD : D ≠ 0 := fun hh => hMove (by rw [hh, Derivation.zero_apply])
  obtain ⟨rate, hRate⟩ := derivation_constants_of_trdeg_le_one D hD hDim hAffine
  have hRate₀ : rate ≠ 0 := fun ht => hMove (by rw [ht, map_zero] at hRate; exact hRate.symm)
  let u := (isUnit_iff_ne_zero.mpr hRate₀).unit
  have hPhysical (v : F) : D v = m (u : K) * d v := by
    change D v = algebraMap K F (u : K) * d v
    rw [IsUnit.unit_spec, hRate]
    change D v = D h * ((D h)⁻¹ * D v)
    rw [← mul_assoc, mul_inv_cancel₀ hMove, one_mul]
  let Px : K[X] := C (1 / 3) * (X + C c)
  let Py : K[X] := C (l / 3) + C (4 * l / (3 * c)) * X
  let PB : K[X] := X * C a
  have hC : m c ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have hx : e Px = x := by
    simp only [e, Px, map_mul, map_add, aeval_C, aeval_X, map_div₀, map_one, map_ofNat]
    change (1 / 3 : F) * (h + m c) = x
    field_simp
    linear_combination -hX
  have hy : e Py = y := by
    simp only [e, Py, map_mul, map_add, aeval_C, aeval_X, map_div₀, map_ofNat]
    change m l / 3 + (4 * m l / (3 * m c)) * h = y
    field_simp [hC]
    linear_combination -3 * hY
  have hPX : 3 * Px - X = C c := by
    apply he
    simpa only [map_sub, map_mul, map_ofNat, hx, show e X = h from aeval_X h,
      show e (C c) = m c from aeval_C h c] using hX
  have hPY : (3 * Py - C l) * C c = 4 * X * C l := by
    apply he
    simpa only [map_sub, map_mul, map_ofNat, hy, show e X = h from aeval_X h,
      show e (C c) = m c from aeval_C h c, show e (C l) = m l from aeval_C h l] using hY
  have hPB : PB.eval (-c) ≠ 0 := by
    simp only [PB, eval_mul, eval_X, eval_C]
    exact mul_ne_zero (neg_ne_zero.mpr hc) ha
  have hSqB : β ^ 2 = algebraMap K[X] F PB := by
    change β ^ 2 = e PB
    simpa only [PB, map_mul, show e X = h from aeval_X h,
      show e (C a) = m a from aeval_C h a] using hB
  have hRad (j : Fin 4) : r j ^ 2 = algebraMap K[X] F
      ((![ -(X * C l), Px * Py, (Px - X) * Py, Px * (Py - C l)] : Fin 4 → K[X]) j) := by
    change r j ^ 2 = e _
    rw [hSq]
    fin_cases j <;> simp [map_neg, map_mul, map_sub, hx, hy,
      show e X = h from aeval_X h, show e (C l) = m l from aeval_C h l] <;> ring
  exact ⟨d, u, hPhysical,
    infinity_adjacent_affine_exterior_place d hParam' c l hc hl Px Py PB hPX hPY hPB β hSqB r hr hRad⟩

end SaariVerification
