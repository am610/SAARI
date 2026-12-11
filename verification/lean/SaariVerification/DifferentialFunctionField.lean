import SaariVerification.AffineDimension
import SaariVerification.DifferentialPolynomials
import SaariVerification.TangentLocalRotation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
A nonzero derivation of a function field of a curve over an
algebraically closed field has exactly the ground-field constants.
-/
namespace SaariVerification

open Polynomial AlgebraicIndependent

universe u

/-- A nonzero derivation in characteristic zero cannot have an
    algebraic ambient field over its own constants. -/
theorem derivation_eq_zero_of_algebraic_over_constants {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    [Algebra.IsAlgebraic (derivationConstantSubfield D) F] : D = 0 := by
  let C := derivationConstantSubfield D
  ext a
  let p := minpoly C a
  have hIntegral : IsIntegral C a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hp : aeval a p = 0 := minpoly.aeval C a
  have hSep : p.Separable := (minpoly.irreducible hIntegral).separable
  have hMul : aeval a p.derivative * D a = 0 := by
    have h := derivation_aeval_constant_coefficients D a p
    rw [hp, map_zero] at h
    exact h.symm
  have hZero := (mul_eq_zero.mp hMul).resolve_left (hSep.aeval_derivative_ne_zero hp)
  simpa only [Derivation.zero_apply] using hZero

/-- In transcendence degree at most one, every element killed by a
    nonzero derivation is a ground-field constant. -/
theorem derivation_constants_of_trdeg_le_one {k F : Type u}
    [Field k] [IsAlgClosed k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) (hD : D ≠ 0) (hDim : Algebra.trdeg k F ≤ 1)
    {a : F} (ha : D a = 0) : a ∈ Set.range (algebraMap k F) := by
  let C := derivationConstantSubfield D
  let f : k →+* C := (algebraMap k F).codRestrict C (fun x => D.map_algebraMap x)
  letI : Algebra k C := f.toAlgebra
  letI : IsScalarTower k C F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hF : Algebra.trdeg C F ≠ 0 := by
    intro h
    letI : Algebra.IsAlgebraic C F := trdeg_eq_zero_iff.mp h
    exact hD (derivation_eq_zero_of_algebraic_over_constants D)
  have hC : Algebra.trdeg k C = 0 := by
    by_contra h
    have hLower : (1 : Cardinal) + 1 ≤ Algebra.trdeg k C + Algebra.trdeg C F :=
      add_le_add (Cardinal.one_le_iff_ne_zero.mpr h) (Cardinal.one_le_iff_ne_zero.mpr hF)
    rw [trdeg_add_eq k C (A := F)] at hLower
    have hTwo : (2 : Cardinal) ≤ 1 := (by simpa only [one_add_one_eq_two] using hLower.trans hDim)
    have hNat : (2 : ℕ) ≤ 1 := by exact_mod_cast hTwo
    omega
  letI : Algebra.IsAlgebraic k C := trdeg_eq_zero_iff.mp hC
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 (⟨a, ha⟩ : C)
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The residue field of an affine curve prime has transcendence
    degree one over the ground field. -/
theorem affine_residueField_trdeg_one {k C : Type u} [Field k] [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (p : Ideal C) [p.IsPrime]
    [Algebra k p.ResidueField] [IsScalarTower k C p.ResidueField]
    (hDim : ringKrullDim (C ⧸ p) = 1) : Algebra.trdeg k p.ResidueField = 1 := by
  let L := p.ResidueField
  letI : IsScalarTower k (C ⧸ p) L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k C L, IsScalarTower.algebraMap_apply k C (C ⧸ p),
      ← IsScalarTower.algebraMap_apply C (C ⧸ p) L]
  have h := ringKrullDim_eq_trdeg_fractionField_of_affine_domain k (C ⧸ p) L
  have hNat : (Algebra.trdeg k L).toNat = 1 := by
    have hh := h.symm.trans hDim
    exact_mod_cast hh
  exact Cardinal.toNat_eq_one.mp hNat

/-- On an affine curve prime, a nonconstant residue varies under
    every nonzero derivation over the ground field. -/
theorem affine_nonconstant_residue_derivative_ne_zero
    {k C : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (p : Ideal C) [p.IsPrime]
    [Algebra k p.ResidueField] [IsScalarTower k C p.ResidueField]
    (hDim : ringKrullDim (C ⧸ p) = 1)
    (D : Derivation k p.ResidueField p.ResidueField) (hD : D ≠ 0)
    {a : p.ResidueField} (ha : a ∉ Set.range (algebraMap k p.ResidueField)) : D a ≠ 0 := by
  letI : CharZero p.ResidueField := Algebra.charZero_of_charZero k p.ResidueField
  have h := affine_residueField_trdeg_one (k := k) p hDim
  exact fun hz => ha (derivation_constants_of_trdeg_le_one D hD h.le hz)

/-- A varying coefficient residue still varies after adjoining an
    exact local rotation. -/
theorem local_polynomial_residue_derivative_ne_zero {k A : Type*}
    [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A) (a : A) (hVar : IsLocalRing.residue A (D a) ≠ 0) :
    let B := Localization.AtPrime (polynomialResidueIdeal A)
    let j := (algebraMap (Polynomial A) B).comp Polynomial.C
    ∀ (E : Derivation k B B)
      (d : Derivation k (IsLocalRing.ResidueField B) (IsLocalRing.ResidueField B)),
      (∀ a, E (j a) = j (D a)) →
      (∀ x, d (IsLocalRing.residue B x) = IsLocalRing.residue B (E x)) →
      d (IsLocalRing.residue B (j a)) ≠ 0 := by
  intro B j E d hCompat hd hZero
  have h : IsLocalRing.residue B (j (D a)) = 0 := by
    rw [← hCompat, ← hd, hZero]
  exact hVar ((local_polynomial_residue_C_eq_zero (D a)).mp h)

end SaariVerification
