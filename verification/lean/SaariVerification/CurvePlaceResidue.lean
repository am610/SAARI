import SaariVerification.RationalFunctionFieldFinite
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
A discrete valuation place of a function field of transcendence degree
at most one has algebraic residue over the ground field.
-/
namespace SaariVerification

open Polynomial AlgebraicIndependent
open scoped nonZeroDivisors

universe u

set_option maxHeartbeats 2600000 in
/-- Every residue of a discrete valuation place of a curve is algebraic
over its ground constants. -/
theorem curve_place_residue_isAlgebraic {k A F : Type u}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (hDim : Algebra.trdeg k F ≤ 1) : Algebra.IsAlgebraic k (IsLocalRing.ResidueField A) := by
  constructor
  intro a
  by_contra ha
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective a
  let K := IsLocalRing.ResidueField A
  let ρ : A →ₐ[k] K := {toRingHom := IsLocalRing.residue A, commutes' := fun _ => rfl}
  let R := RatFunc k
  have hInj : Function.Injective (aeval a : k[X] →ₐ[k] K) :=
    transcendental_iff_injective.mp ha
  have hUnit (p : k[X]⁰) : IsUnit ((aeval x : k[X] →ₐ[k] A) p) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (aeval x (p : k[X])) ≠ 0
    rw [← aeval_algHom_apply, show ρ x = a from hx]
    exact (map_ne_zero_iff _ hInj).mpr (nonZeroDivisors.ne_zero p.property)
  let j : R →ₐ[k] A := IsLocalization.liftAlgHom hUnit
  let g : R →ₐ[k] F := (IsScalarTower.toAlgHom k A F).comp j
  letI : Algebra R A := j.toRingHom.toAlgebra
  letI : Algebra R F := g.toRingHom.toAlgebra
  letI : @IsScalarTower R A F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : @IsScalarTower k R F Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : Algebra.Transcendental k R := ⟨algebraMap k[X] R X,
    (transcendental_algebraMap_iff (IsFractionRing.injective k[X] R)).mpr (transcendental_X k)⟩
  letI : Algebra.IsAlgebraic R F := trdeg_eq_zero_iff.mp (by
    by_contra! h
    have hLower : (1 : Cardinal) + 1 ≤ Algebra.trdeg k R + Algebra.trdeg R F :=
      add_le_add (Cardinal.one_le_iff_ne_zero.mpr (trdeg_pos k R).ne')
        (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [trdeg_add_eq k R (A := F)] at hLower
    have hBad : (2 : Cardinal) ≤ 1 := by simpa only [one_add_one_eq_two] using hLower.trans hDim
    have hNat : (2 : ℕ) ≤ 1 := by exact_mod_cast hBad
    omega)
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible A
  let Z := algebraMap A F z
  have hZ : Z ≠ 0 := (map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hIntegral : IsIntegral A (Z⁻¹ : F) :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := R) (Z⁻¹ : F)).isIntegral).tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hIntegral
  apply hz.not_isUnit
  apply isUnit_of_mul_eq_one z b
  apply IsFractionRing.injective A F
  rw [map_mul, hb, map_one]
  exact mul_inv_cancel₀ hZ

end SaariVerification
