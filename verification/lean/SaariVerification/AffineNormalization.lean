import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
The normalization of a characteristic-zero affine domain in a finite
extension of its fraction field is finite. This gives the affine-chart
finiteness needed for the projective signed-distance boundary.
-/
namespace SaariVerification

noncomputable section

/-- A finite domain extension gives a finite extension of fraction fields. -/
theorem fractionField_finite_of_finite {A R P K : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Field P] [Field K] [Algebra A R] [Algebra A P] [Algebra A K]
    [Algebra R K] [Algebra P K] [IsScalarTower A R K] [IsScalarTower A P K]
    [IsFractionRing R K] [Module.Finite A R] : FiniteDimensional P K := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := R)
  let m := algebraMap R K
  let T := IntermediateField.adjoin P (m '' (s : Set R))
  have hR (r : R) : m r ∈ T := by
    have hr : r ∈ Algebra.adjoin A (s : Set R) := hs.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun a _ => m a ∈ T) ?_ ?_ ?_ ?_ hr
    · intro a ha
      exact IntermediateField.subset_adjoin P _ ⟨a, ha, rfl⟩
    · intro a
      change algebraMap R K (algebraMap A R a) ∈ T
      rw [← IsScalarTower.algebraMap_apply A R K, IsScalarTower.algebraMap_apply A P K]
      exact T.algebraMap_mem (algebraMap A P a)
    · intro a b _ _ ha hb
      rw [map_add]
      exact T.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul]
      exact T.mul_mem ha hb
  have hTop : T = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := R) z
    rw [← hab]
    exact T.div_mem (hR a) (hR b)
  letI : Finite (m '' (s : Set R)) := ((Set.toFinite (s : Set R)).image m).to_subtype
  letI : FiniteDimensional P T := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨a, _, rfl⟩
    exact (IsIntegral.algebraMap (B := K) (Algebra.IsIntegral.isIntegral (R := A) a)).tower_top)
  exact FiniteDimensional.of_surjective T.val.toLinearMap (fun z =>
    ⟨⟨z, hTop.symm ▸ IntermediateField.mem_top⟩, rfl⟩)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1000000 in
/-- The normalization of an affine domain over a characteristic-zero
    field is finite in any finite extension of its fraction field. -/
theorem finite_integralClosure_of_affine_domain (k R K L : Type*)
    [Field k] [CharZero k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [FiniteDimensional K L] : Module.Finite R (integralClosure R L) := by
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  let P := FractionRing A
  let C := integralClosure R L
  letI : Algebra A R := f.toRingHom.toAlgebra
  letI : Module.Finite A R := hfin
  letI : Algebra A K := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
  letI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAK : Function.Injective (algebraMap A K) :=
    (IsFractionRing.injective R K).comp hf
  let g : P →ₐ[A] K := IsFractionRing.liftAlgHom (g := Algebra.ofId A K) hAK
  letI : Algebra P K := g.toRingHom.toAlgebra
  letI : IsScalarTower A P K := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : Algebra P L := ((algebraMap K L).comp (algebraMap P K)).toAlgebra
  letI : IsScalarTower P K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K L (algebraMap R K (algebraMap A R a)) = algebraMap R L (algebraMap A R a)
    exact (IsScalarTower.algebraMap_apply R K L _).symm)
  letI : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K L (algebraMap A K a) =
      algebraMap K L (algebraMap P K (algebraMap A P a))
    rw [IsScalarTower.algebraMap_apply A P K])
  letI : Algebra A C := ((algebraMap R C).comp (algebraMap A R)).toAlgebra
  letI : IsScalarTower A R C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A C L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply A R L, IsScalarTower.algebraMap_apply R C L]
    rfl)
  letI : IsIntegralClosure C A L :=
    { algebraMap_injective' := IsIntegralClosure.algebraMap_injective C R L
      isIntegral_iff := fun {x} => by
        rw [← IsIntegralClosure.isIntegral_iff (A := C) (R := R) (B := L)]
        exact ⟨IsIntegral.tower_top, isIntegral_trans x⟩ }
  letI : FiniteDimensional P K := fractionField_finite_of_finite (A := A) (R := R)
  letI : FiniteDimensional P L := FiniteDimensional.trans P K L
  letI : CharZero A := charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k)
  letI : CharZero P := charZero_of_injective_algebraMap (IsFractionRing.injective A P)
  letI : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  letI : Module.Finite A C := IsIntegralClosure.finite A P L C
  exact Module.Finite.of_restrictScalars_finite A R C

end
end SaariVerification
