import SaariVerification.NormalizedProjectivePole
import SaariVerification.AlgebraicResidueTransverse

namespace SaariVerification

open AlgebraicIndependent

universe u

set_option maxHeartbeats 3000000 in
/-- A nonzero prime of an affine curve has algebraic residue field. -/
theorem affine_curve_residue_isAlgebraic {k C : Type u} [Field k] [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.FiniteType k C] (p : Ideal C) [p.IsPrime]
    [Algebra k p.ResidueField] [IsScalarTower k C p.ResidueField]
    (hC : ringKrullDim C = 1) (hp : p ≠ ⊥) : Algebra.IsAlgebraic k p.ResidueField := by
  let B := C ⧸ p
  let K := p.ResidueField
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff p).mp hp
  have hUp := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_iff_ne_zero.mpr hv₀) (Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  rw [hC] at hUp
  have hB : ringKrullDim B = 0 := by
    apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
    by_contra! h
    have hOne : (1 : WithBot ℕ∞) ≤ ringKrullDim B := by
      simpa only [zero_add] using (WithBot.add_one_le_iff (n := 0)).mpr h
    have hTwo : (2 : WithBot ℕ∞) ≤ 1 := (add_le_add_right hOne 1).trans hUp
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) hTwo
  letI : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k C K, IsScalarTower.algebraMap_apply k C B,
      ← IsScalarTower.algebraMap_apply C B K]
  have hNat : (Algebra.trdeg k B).toNat = 0 := by
    have h := (ringKrullDim_eq_trdeg_of_affine_domain k B).symm.trans hB
    exact_mod_cast h
  have hDim : Algebra.trdeg k B = 0 := (Cardinal.toNat_eq_zero.mp hNat).resolve_right
    (not_le_of_gt trdeg_lt_aleph0)
  have he : Algebra.trdeg k K = 0 := (affine_trdeg_eq_fractionField k B K).symm.trans hDim
  exact trdeg_eq_zero_iff.mp he

set_option synthInstance.maxHeartbeats 220000 in
set_option maxRecDepth 4500 in
set_option maxHeartbeats 8400000 in
/-- An arbitrary normalized place on a projective curve has a
primitive transverse scaling of the nonzero field derivation. -/
theorem normalized_curve_place_primitive_transverse {k K L : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    {ι : Type*} [Fintype ι] (coords : Option ι → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin k (Set.range coords) = ⊤)
    (hDim : ((Algebra.trdeg k K).toNat : WithBot ℕ∞) = 1)
    {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (hp : p ≠ ⊥)
    (f : Localization.AtPrime p →+* L)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (D : Derivation k L L) (hD : D ≠ 0) :
    ∃ (z : Localization.AtPrime p) (m : ℤ) (u : (Localization.AtPrime p)ˣ), Irreducible z ∧
      (∀ a, f z ^ m * D (f a) ∈ f.range) ∧ f z ^ m * D (f z) = f (u : Localization.AtPrime p) := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hj hGen
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra.FiniteType k R := projectiveChartRing_finiteType coords j
  letI : Module.Finite R C := finite_integralClosure_of_affine_domain k R K L
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : Algebra k A := ((algebraMap C A).comp (algebraMap k C)).toAlgebra
  letI : IsScalarTower k C p.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  have hR : ringKrullDim R = 1 := (ringKrullDim_eq_trdeg_fractionField_of_affine_domain k R K).trans hDim
  have hInj : Function.Injective (algebraMap R C) := by
    intro a b h
    have he := congrArg (algebraMap C L) h
    rw [← IsScalarTower.algebraMap_apply R C L, ← IsScalarTower.algebraMap_apply R C L,
      IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K L] at he
    exact Subtype.ext ((algebraMap K L).injective he)
  have hC : ringKrullDim C = 1 := (ringKrullDim_eq_of_integral_injection hInj).trans hR
  letI : Algebra.IsAlgebraic k (IsLocalRing.ResidueField A) := affine_curve_residue_isAlgebraic p hC hp
  have hGround (a : k) : f (algebraMap k A a) = algebraMap k L a := by
    change f (algebraMap C A (algebraMap R C (algebraMap k R a))) = _
    exact (hf _).trans (IsScalarTower.algebraMap_apply k K L a).symm
  let fA : A →ₐ[k] L := { toRingHom := f, commutes' := hGround }
  have hPrimitive : ∃ z : A, Irreducible z ∧ ∃ m : ℤ,
      (∀ a : A, f z ^ m * D (f a) ∈ f.range) ∧
      ∃ a : A, ∃ v : Aˣ, f z ^ m * D (f a) = f (v : A) :=
    normalized_chart_derivation_primitive (k := k) (K := K) (L := L)
      (e := none) (j := j) coords hOne hj hGen D hD p f hf
  obtain ⟨z, hz, m, hReg, hPrim⟩ := hPrimitive
  have hInjective : Function.Injective fA := by
    letI : Algebra A L := f.toAlgebra
    letI : IsFractionRing A L := fractionField_of_prime_localization p f hf
    exact IsFractionRing.injective A L
  have hUnit : ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) :=
    primitive_scaled_uniformizer_unit_of_algebraic_residue (k := k) (A := A) (F := L)
      fA hInjective D (z := z) hz m hReg hPrim
  obtain ⟨u, hu⟩ := hUnit
  exact ⟨z, m, u, hz, hReg, hu⟩

end SaariVerification
