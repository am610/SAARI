import SaariVerification.ProjectiveResidueVariation
import SaariVerification.PrimitiveCoordinateVariation

/-!
A regular primitive scaling detects affine coordinate variation on
a finite normalized curve divisor.
-/
namespace SaariVerification

universe u

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1700000 in
/-- The primitive tangent scaling of a rational derivation on a finite
    normalized curve chart gives a unit value on some affine coordinate. -/
theorem normalized_chart_primitive_affine_derivative_isUnit {k K L : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    {ι : Type*} [Fintype ι] (coords : Option ι → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin k (Set.range coords) = ⊤) {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)]
    (hImage : ringKrullDim (projectiveChartRing k coords j ⧸
      p.under (projectiveChartRing k coords j)) = 1)
    (f : Localization.AtPrime p →+* L) (hInj : Function.Injective f)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (r : ι → Localization.AtPrime p) (hr : ∀ a, f (r a) = algebraMap K L (coords (some a)))
    (D : Derivation k L L) (z : Localization.AtPrime p) (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ f.range)
    (c : Localization.AtPrime p) (hTangent : f z ^ m * D (f z) = f (z * c))
    (hPrimitive : ∃ a, ∃ u : (Localization.AtPrime p)ˣ,
      f z ^ m * D (f a) = f (u : Localization.AtPrime p)) :
    ∃ (a : ι) (s : Localization.AtPrime p), IsUnit s ∧ f s = f z ^ m * D (f (r a)) := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  let kA : Algebra k A :=
    ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
  letI : Algebra k A := kA
  let Acomm : CommRing A := inferInstance
  let Adomain : IsDomain A := inferInstance
  let Advr : IsDiscreteValuationRing A := ‹IsDiscreteValuationRing (Localization.AtPrime p)›
  letI : IsFractionRing R K := chart_isFractionRing coords hOne hj hGen
  letI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let hFiniteR : Algebra.FiniteType k R := projectiveChartRing_finiteType coords j
  letI : Algebra.FiniteType k R := hFiniteR
  letI : Module.Finite R C := finite_integralClosure_of_affine_domain k R K L
  let hFiniteRC : Algebra.FiniteType R C := inferInstance
  let hFinite : Algebra.FiniteType k C := Algebra.FiniteType.trans hFiniteR hFiniteRC
  have hfC (a : C) : f (algebraMap C A a) = algebraMap C L a := hf a
  have hfK (a : k) : f (algebraMap C A (algebraMap R C (algebraMap k R a))) =
      algebraMap k L a := (hfC _).trans (IsScalarTower.algebraMap_apply k K L a).symm
  let g : A →ₐ[k] L := {
    toRingHom := f
    commutes' := hfK }
  have hDetect (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
      (hd : d ≠ 0) : ∃ a, d (IsLocalRing.residue A (r a)) ≠ 0 :=
    normalized_chart_affine_residue_varies coords hOne hj p hImage f hInj hf r hr hFinite d hd
  have hgInj : Function.Injective g := hInj
  have hgRegular (a : A) : g z ^ m * D (g a) ∈ g.toRingHom.range := hRegular a
  have hgTangent : g z ^ m * D (g z) = g (z * c) := hTangent
  have hgPrimitive : ∃ a : A, ∃ u : Aˣ, g z ^ m * D (g a) = g (u : A) := hPrimitive
  have hu : ∃ (a : ι) (s : A), IsUnit s ∧ g s = g z ^ m * D (g (r a)) :=
    @primitive_tangent_coordinate_derivative_isUnit k A L ι
      ‹Field k› Acomm Adomain Advr kA ‹Field L› ‹Algebra k L›
      g hgInj D z hz m hgRegular c hgTangent hgPrimitive r hDetect
  exact hu

end SaariVerification
