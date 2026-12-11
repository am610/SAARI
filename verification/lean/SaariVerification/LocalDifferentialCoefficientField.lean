import SaariVerification.DifferentialFunctionField
import SaariVerification.RationalFunctionFieldFinite
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.Polynomial.Derivation

/-!
The rational parameter lifts to the local ring. Across the remaining
algebraic extension, derivative compatibility follows from separability.
-/
namespace SaariVerification

open Polynomial

/-- A local lift of a varying residue parameter embeds its rational
function field into the local ring, since every nonzero parameter
polynomial has nonzero residue and is therefore a unit. -/
theorem local_rational_parameter_lift {k A : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    (h : A) (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hDiff : d (IsLocalRing.residue A h) ≠ 0) :
    ∃ f : RatFunc k →ₐ[k] A, f (algebraMap k[X] (RatFunc k) X) = h ∧
      ∀ p : k[X], f (algebraMap k[X] (RatFunc k) p) = aeval h p := by
  let ρ : A →ₐ[k] IsLocalRing.ResidueField A :=
    { toRingHom := IsLocalRing.residue A, commutes' := fun _ => rfl }
  have hInj := aeval_injective_of_nonconstant_derivative d (ρ h) hDiff
  have hUnit (p : nonZeroDivisors k[X]) : IsUnit ((aeval h : k[X] →ₐ[k] A) p) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (aeval h (p : k[X])) ≠ 0
    rw [← aeval_algHom_apply]
    exact (map_ne_zero_iff _ hInj).mpr (nonZeroDivisors.ne_zero p.property)
  let f : RatFunc k →ₐ[k] A := IsLocalization.liftAlgHom hUnit
  have hf (p : k[X]) : f (algebraMap k[X] (RatFunc k) p) = aeval h p :=
    IsLocalization.lift_eq hUnit p
  exact ⟨f, (hf X).trans (aeval_X (R := k) (x := h)), hf⟩

/-- A derivation of an algebraic field extension of characteristic zero
into any module over the extension field is zero. -/
theorem algebraic_derivation_eq_zero_into_module {k L M : Type*}
    [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
    (D : Derivation k L M) : D = 0 := by
  ext x
  let p := minpoly k x
  have hIntegral : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hRoot : aeval x p = 0 := minpoly.aeval k x
  have hSep : p.Separable := (minpoly.irreducible hIntegral).separable
  have hCoeff : aeval x p.derivative ≠ 0 := hSep.aeval_derivative_ne_zero hRoot
  have he := D.map_aeval p x
  rw [hRoot, map_zero] at he
  change D x = 0
  rw [← one_smul L (D x), ← inv_mul_cancel₀ hCoeff, mul_smul, ← he, smul_zero]

universe u

set_option maxHeartbeats 2000000 in
/-- A separable algebraic residue extension has a differential section
across a nilpotent thickening once the base parameter has been lifted
compatibly with the two derivations. -/
theorem exists_differential_section_of_nilpotent_kernel {k k₀ K A : Type u}
    [Field k] [Field k₀] [CharZero k₀] [Field K] [CommRing A]
    [Algebra k k₀] [Algebra k K] [Algebra k A] [Algebra k₀ K] [Algebra k₀ A]
    [IsScalarTower k k₀ K] [IsScalarTower k k₀ A]
    [Algebra.IsSeparable k₀ K]
    (ρ : A →ₐ[k₀] K) (hρ : Function.Surjective ρ)
    (hNil : IsNilpotent (RingHom.ker ρ.toRingHom))
    (d₀ : Derivation k k₀ k₀) (d : Derivation k K K) (D : Derivation k A A)
    (hd : ∀ a : k₀, d (algebraMap k₀ K a) = algebraMap k₀ K (d₀ a))
    (hD : ∀ a : k₀, D (algebraMap k₀ A a) = algebraMap k₀ A (d₀ a)) :
    ∃ s : K →ₐ[k₀] A, (∀ a, ρ (s a) = a) ∧ ∀ a, D (s a) = s (d a) := by
  letI : Algebra.FormallyEtale k₀ K := Algebra.FormallyEtale.of_isSeparable k₀ K
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k₀ K) ρ hρ hNil
  have hs (a : K) : ρ (s a) = a :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k₀ K) ρ hρ hNil a
  letI : Algebra K A := s.toRingHom.toAlgebra
  letI : IsScalarTower k₀ K A := IsScalarTower.of_algebraMap_eq (fun a => (s.commutes a).symm)
  letI : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply k k₀ K, IsScalarTower.algebraMap_apply k k₀ A,
      IsScalarTower.algebraMap_apply k₀ K A])
  let Δ : Derivation k K A := D.compAlgebraMap K - (Algebra.linearMap K A).compDer d
  have hZero (a : k₀) : Δ (algebraMap k₀ K a) = 0 := by
    change D (s (algebraMap k₀ K a)) - s (d (algebraMap k₀ K a)) = 0
    rw [hd, s.commutes, hD, s.commutes, sub_self]
  let Δ' : Derivation k₀ K A :=
    { toFun := Δ
      map_add' := Δ.map_add
      map_smul' := fun a x => by
        rw [Algebra.smul_def a x, RingHom.id_apply, Δ.leibniz, hZero, smul_zero, add_zero,
          IsScalarTower.algebraMap_smul]
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := Δ.leibniz }
  have hΔ := algebraic_derivation_eq_zero_into_module Δ'
  refine ⟨s, hs, fun a => ?_⟩
  have he := congrArg (fun G : Derivation k₀ K A => G a) hΔ
  change D (s a) - s (d a) = 0 at he
  exact sub_eq_zero.mp he

set_option maxHeartbeats 2800000 in
/-- A lifted rational parameter gives a differential coefficient
section of an algebraic residue extension across a nilpotent kernel. -/
theorem exists_differential_coefficient_section_of_rational_lift {k A K B : Type u}
    [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    (ρ : A →ₐ[k] K) (hρ : Function.Surjective ρ)
    (hNil : IsNilpotent (RingHom.ker ρ.toRingHom))
    (D : Derivation k A A) (d : Derivation k K K)
    (hCompat : ∀ a, d (ρ a) = ρ (D a)) (hDim : Algebra.trdeg k K ≤ 1)
    (x : A) (hx : D x = 1) (f : RatFunc k →ₐ[k] A)
    (hf : ∀ p : k[X], f (algebraMap k[X] (RatFunc k) p) = aeval x p) :
    ∃ s : K →ₐ[k] A, (∀ a, ρ (s a) = a) ∧ s (ρ x) = x ∧ ∀ a, D (s a) = s (d a) := by
  let R := RatFunc k
  let g := ρ.comp f
  letI : Algebra R A := f.toRingHom.toAlgebra
  letI : Algebra R K := g.toRingHom.toAlgebra
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  letI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : FiniteDimensional R K := finiteDimensional_over_rational_of_affine_function_field (B := B) hDim
  letI : CharZero R := Algebra.charZero_of_charZero k R
  let ρ' : A →ₐ[R] K := { toRingHom := ρ.toRingHom, commutes' := fun _ => rfl }
  have hSurj : Function.Surjective ρ' := hρ
  have hKer : IsNilpotent (RingHom.ker ρ'.toRingHom) := hNil
  let d₀ : Derivation k R R := fractionDerivation (Polynomial.derivative' : Derivation k k[X] k[X])
  have hBase (p : k[X]) : D (f (algebraMap k[X] R p)) = f (algebraMap k[X] R p.derivative) := by
    rw [hf, hf, D.map_aeval, hx, smul_eq_mul, mul_one]
  have hBaseK (p : k[X]) : d (g (algebraMap k[X] R p)) = g (algebraMap k[X] R p.derivative) := by
    change d (ρ (f (algebraMap k[X] R p))) = ρ (f (algebraMap k[X] R p.derivative))
    rw [hCompat, hBase]
  have hD₀ (a : R) : D (algebraMap R A a) = algebraMap R A (d₀ a) :=
    localizationDerivation_compatible (nonZeroDivisors k[X]) _ f D hBase a
  have hd₀ (a : R) : d (algebraMap R K a) = algebraMap R K (d₀ a) :=
    localizationDerivation_compatible (nonZeroDivisors k[X]) _ g d hBaseK a
  obtain ⟨s, hs, hDs⟩ := exists_differential_section_of_nilpotent_kernel ρ' hSurj hKer d₀ d D hd₀ hD₀
  refine ⟨s.restrictScalars k, hs, ?_, hDs⟩
  change s (ρ x) = x
  have hfX : f (algebraMap k[X] R X) = x := (hf X).trans (aeval_X (R := k) (x := x))
  rw [← hfX]
  exact s.commutes (algebraMap k[X] R X)

set_option maxHeartbeats 2800000 in
/-- In a local nilpotent thickening of an affine curve's function field,
a parameter with derivative one gives a differential coefficient
section fixing that parameter. -/
theorem exists_local_differential_coefficient_section {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal A))
    (x : A) (hx : D x = 1) :
    ∃ s : IsLocalRing.ResidueField A →ₐ[k] A,
      (∀ a, IsLocalRing.residue A (s a) = a) ∧ s (IsLocalRing.residue A x) = x ∧
      ∀ a, D (s a) = s (d a) := by
  let ρ : A →ₐ[k] IsLocalRing.ResidueField A :=
    { toRingHom := IsLocalRing.residue A, commutes' := fun _ => rfl }
  have hdx : d (ρ x) = 1 := by
    change d (IsLocalRing.residue A x) = 1
    rw [hCompat, hx, map_one]
  obtain ⟨f, -, hf⟩ := local_rational_parameter_lift x d (hdx.symm ▸ one_ne_zero)
  have hKer : IsNilpotent (RingHom.ker ρ.toRingHom) := by
    change IsNilpotent (RingHom.ker (IsLocalRing.residue A))
    rw [IsLocalRing.ker_residue]
    exact hNil
  exact exists_differential_coefficient_section_of_rational_lift (B := B)
    ρ Ideal.Quotient.mk_surjective hKer D d hCompat hDim x hx f hf

set_option maxHeartbeats 1400000 in
/-- A moving parameter whose derivative is a unit gives a coefficient
section for the normalized derivation. The physical derivation on
lifted coefficients retains the full local time factor. -/
theorem exists_local_coefficient_section_with_unit_rate {k A B : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hCompat : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg k (IsLocalRing.ResidueField A) ≤ 1)
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal A))
    (x : A) (hx : IsUnit (D x)) :
    let K := IsLocalRing.ResidueField A
    let ρ := IsLocalRing.residue A
    let v := D x
    let δ : Derivation k K K := (ρ v)⁻¹ • d
    ∃ s : K →ₐ[k] A, (∀ a, ρ (s a) = a) ∧ s (ρ x) = x ∧
      ∀ a, D (s a) = v * s (δ a) := by
  intro K ρ v δ
  let u := hx.unit
  have hu : (u : A) = v := hx.unit_spec
  let E : Derivation k A A := (↑u⁻¹ : A) • D
  have hEx : E x = 1 := by
    change (↑u⁻¹ : A) * D x = 1
    change (↑u⁻¹ : A) * v = 1
    rw [← hu, Units.inv_mul]
  have hδ (a : A) : δ (ρ a) = ρ (E a) := by
    change (ρ v)⁻¹ * d (ρ a) = ρ ((↑u⁻¹ : A) * D a)
    rw [map_mul, map_units_inv, hu, hCompat]
  obtain ⟨s, hs, hsx, hD⟩ :=
    exists_local_differential_coefficient_section (B := B) E δ hδ hDim hNil x hEx
  refine ⟨s, hs, hsx, fun a => ?_⟩
  rw [← hD]
  change D (s a) = v * ((↑u⁻¹ : A) * D (s a))
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

end SaariVerification
