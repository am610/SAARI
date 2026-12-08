import SaariVerification.NormalizedProjectivePole
import SaariVerification.LocalDerivation

namespace SaariVerification

universe u

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 3500000 in
/-- A normalized projective divisor admits a primitive integer scaling of
    a nonzero derivation. The derivative of a uniformizer is either a
    multiple of that uniformizer or a unit in the divisor ring. -/
theorem normalized_boundary_primitive_scaling {k K L : Type u}
    [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    {ι : Type*} [Fintype ι] (coords : Option ι → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin k (Set.range coords) = ⊤)
    {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (f : Localization.AtPrime p →+* L)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (D : Derivation k L L) (hD : D ≠ 0) :
    let A := Localization.AtPrime p
    ∃ (z : A) (m : ℤ), Irreducible z ∧
      (∀ a : A, f z ^ m * D (f a) ∈ f.range) ∧
      (∃ a : A, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A)) ∧
      ((∃ c : A, f z ^ m * D (f z) = f (z * c)) ∨
        ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A)) := by
  intro A
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hj hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k C L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap k L a = algebraMap K L (algebraMap k K a)
    exact IsScalarTower.algebraMap_apply k K L a
  let hFiniteR : Algebra.FiniteType k R := projectiveChartRing_finiteType coords j
  letI : Algebra.FiniteType k R := hFiniteR
  letI : Module.Finite R C := finite_integralClosure_of_affine_domain k R K L
  letI : Algebra.FiniteType k C := Algebra.FiniteType.trans hFiniteR inferInstance
  letI : Algebra A L := f.toAlgebra
  letI : IsFractionRing A L := fractionField_of_prime_localization p f hf
  letI : IsScalarTower C A L := IsScalarTower.of_algebraMap_eq fun a => (hf a).symm
  obtain ⟨z, hzI⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨m, hRegular, hPrimitive⟩ :=
    derivation_primitive_after_uniformizer_power D hD p A hzI
  refine ⟨z, m, hzI, hRegular, hPrimitive, ?_⟩
  obtain ⟨a, ha⟩ := hRegular z
  change f a = f z ^ m * D (f z) at ha
  by_cases hUnit : IsUnit a
  · exact Or.inr ⟨hUnit.unit, by rw [hUnit.unit_spec, ha]⟩
  · have hMem : a ∈ IsLocalRing.maximalIdeal A := hUnit
    have hdvd : z ∣ a := Ideal.mem_span_singleton.mp (hzI.maximalIdeal_eq ▸ hMem)
    obtain ⟨c, hc⟩ := hdvd
    exact Or.inl ⟨c, ha.symm.trans (congrArg f hc)⟩

end SaariVerification
