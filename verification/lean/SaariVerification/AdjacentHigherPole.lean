import SaariVerification.ResidueDerivativePole

/-!
The higher-order adjacent force identity gives regularity of the
exterior potential at each place where the leading length is a unit.
-/
namespace SaariVerification

set_option maxHeartbeats 2200000 in
/-- The higher-order force identity excludes a pole of the exterior
    potential at a transverse place where the leading signed length
    is a unit and the indicated polynomial coefficients are regular. -/
theorem adjacent_higher_exterior_regular_of_leading_length_unit {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, (algebraMap A F z) ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    (c : A) (hc : IsUnit c)
    (hTransverse : (algebraMap A F z) ^ m * D (algebraMap A F z) = algebraMap A F c)
    (u : Aˣ) (U V T e : F) (hU : U ∈ (algebraMap A F).range)
    (hT : T ∈ (algebraMap A F).range) (hDT : D T ∈ (algebraMap A F).range)
    (hDB : D ((algebraMap A F (u : A)) ^ 2) ∈ (algebraMap A F).range)
    (he : e ∈ (algebraMap A F).range) :
    let β := algebraMap A F (u : A)
    let P := -2 * β ^ 3 * (U - V)
    D (D (D P)) * β ^ 5 = e * (4 * D T * β ^ 2 - 3 * T * D (β ^ 2)) →
    V ∈ (algebraMap A F).range := by
  intro β P hIdentity
  let f := algebraMap A F
  let R := f.range
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hβ : β ∈ R := ⟨(u : A), rfl⟩
  have hβ₀ : β ≠ 0 := (u.isUnit.map f).ne_zero
  have hβInv : β⁻¹ ∈ R := ⟨(↑u⁻¹ : A), map_units_inv f u⟩
  have hFour : (4 : F) ∈ R := ⟨4, map_ofNat _ _⟩
  have hThree : (3 : F) ∈ R := ⟨3, map_ofNat _ _⟩
  have hRight : e * (4 * D T * β ^ 2 - 3 * T * D (β ^ 2)) ∈ R :=
    R.mul_mem he (R.sub_mem (R.mul_mem (R.mul_mem hFour hDT) (R.pow_mem hβ 2))
      (R.mul_mem (R.mul_mem hThree hT) hDB))
  have hDerivative : D (D (D P)) ∈ R := by
    have h := R.mul_mem hRight (R.pow_mem hβInv 5)
    rw [← hIdentity, mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ₀, one_pow, mul_one] at h
    exact h
  have hP : P ∈ R := by
    apply Classical.byContradiction
    intro hPole
    have hp := transverse_iterate_derivation_preserves_pole D hz m hRegular c hc hTransverse
      (a := P) hPole 3
    apply hp
    exact hDerivative
  have hHalf : ((-2 : F)⁻¹) ∈ R := by
    refine ⟨algebraMap k A ((-2 : k)⁻¹), ?_⟩
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_neg, map_ofNat]
  have hNorm : ((-2 : F)⁻¹) * β⁻¹ ^ 3 * P ∈ R :=
    R.mul_mem (R.mul_mem hHalf (R.pow_mem hβInv 3)) hP
  have hScale : ((-2 : F)⁻¹) * β⁻¹ ^ 3 * P = U - V := by
    dsimp only [P]
    field_simp [hβ₀]
  rw [hScale] at hNorm
  simpa only [sub_sub_cancel] using R.sub_mem hU hNorm

/-- The same regularity implication for a normalized place presented
    by its injective map into the function field. -/
theorem adjacent_higher_exterior_regular_of_place_map {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →+* F) (hGround : ∀ a : k, f (algebraMap k A a) = algebraMap k F a)
    (hFraction : letI : Algebra A F := f.toAlgebra; IsFractionRing A F)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, f z ^ m * D (f a) ∈ f.range)
    (c : Aˣ) (hTransverse : f z ^ m * D (f z) = f (c : A))
    (u : Aˣ) (U V T e : F) (hU : U ∈ f.range) (hT : T ∈ f.range)
    (hDT : D T ∈ f.range) (hDB : D (f (u : A) ^ 2) ∈ f.range) (he : e ∈ f.range) :
    let β := f (u : A)
    let P := -2 * β ^ 3 * (U - V)
    D (D (D P)) * β ^ 5 = e * (4 * D T * β ^ 2 - 3 * T * D (β ^ 2)) →
    V ∈ f.range := by
  letI : Algebra A F := f.toAlgebra
  letI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq (fun a => (hGround a).symm)
  letI : IsFractionRing A F := hFraction
  exact adjacent_higher_exterior_regular_of_leading_length_unit D hz m hRegular (c : A) c.isUnit
    hTransverse u U V T e hU hT hDT hDB he

end SaariVerification
