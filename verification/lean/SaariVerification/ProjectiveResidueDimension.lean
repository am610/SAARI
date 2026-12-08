import SaariVerification.NormalizedProjectivePole
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
A positive-dimensional projective chart image has a coordinate ratio
whose residue is outside the ground field.
-/
namespace SaariVerification

noncomputable section

/-- If an affine coordinate ring maps into the ground field inside
    a residue field, the quotient by the kernel has dimension zero. -/
theorem quotient_dimension_zero_of_constant_image {k R F : Type*}
    [Field k] [CommRing R] [Field F] [Algebra k R] [Algebra k F]
    (f : R →ₐ[k] F) (hf : ∀ a, f a ∈ (algebraMap k F).range) :
    ringKrullDim (R ⧸ RingHom.ker f.toRingHom) = 0 := by
  let m : k →ₐ[k] F := Algebra.ofId k F
  let e := AlgEquiv.ofInjective m m.injective
  let g := f.codRestrict m.range (fun a => hf a)
  let h := e.symm.toAlgHom.comp g
  have hApply (a : R) : m (h a) = f a := by
    exact congrArg Subtype.val (e.apply_symm_apply (g a))
  have hOnto : Function.Surjective h := by
    intro a
    refine ⟨algebraMap k R a, m.injective ?_⟩
    change m (h (algebraMap k R a)) = m a
    rw [hApply, f.commutes]
    rfl
  have hKer : RingHom.ker h.toRingHom = RingHom.ker f.toRingHom := by
    ext a
    change h a = 0 ↔ f a = 0
    rw [← hApply, map_eq_zero_iff m m.injective]
  rw [← hKer]
  exact (RingHom.quotientKerEquivOfSurjective (f := h.toRingHom) hOnto).ringKrullDim.trans
    (ringKrullDim_eq_zero_of_field k)

variable {k K F ι : Type*} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F]

/-- The projective-coordinate ratio considered as a chart generator. -/
def projectiveChartCoordinate (coords : ι → K) (j a : ι) : projectiveChartRing k coords j :=
  ⟨coords a / coords j, Algebra.subset_adjoin (Set.mem_range_self a)⟩

/-- A chart with positive-dimensional image has a nonconstant ratio
    in the field of that image. -/
theorem exists_nonconstant_projectiveChartCoordinate (coords : ι → K) (j : ι)
    (f : projectiveChartRing k coords j →ₐ[k] F)
    (hd : ringKrullDim (projectiveChartRing k coords j ⧸ RingHom.ker f.toRingHom) ≠ 0) :
    ∃ a, f (projectiveChartCoordinate (k := k) coords j a) ∉ (algebraMap k F).range := by
  classical
  by_contra! h
  apply hd
  apply quotient_dimension_zero_of_constant_image f
  rintro ⟨a, ha⟩
  let R := (algebraMap k F).range
  change f ⟨a, ha⟩ ∈ R
  refine Algebra.adjoin_induction (p := fun z hz => f ⟨z, hz⟩ ∈ R) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨a, rfl⟩
    exact h a
  · intro a
    change f (algebraMap k (projectiveChartRing k coords j) a) ∈ R
    rw [f.commutes]
    exact ⟨a, rfl⟩
  · intro a b ha hb hfa hfb
    change f ((⟨a, ha⟩ : projectiveChartRing k coords j) + ⟨b, hb⟩) ∈ R
    rw [map_add]
    exact R.add_mem hfa hfb
  · intro a b ha hb hfa hfb
    change f ((⟨a, ha⟩ : projectiveChartRing k coords j) * ⟨b, hb⟩) ∈ R
    rw [map_mul]
    exact R.mul_mem hfa hfb

/-- If all homogeneous coordinates lift with constant residue, their
    chart ratios do as well. The coordinate equal to one ensures the
    chart denominator remains a unit. -/
theorem exists_nonconstant_homogeneous_residue (coords : ι → K) {e j : ι}
    {A : Type*} [CommRing A] [IsLocalRing A] [Algebra k A]
    (h : projectiveChartRing k coords j →ₐ[k] A) (r : ι → A)
    (hOne : r e = 1) (hRatio : ∀ a, h (projectiveChartCoordinate coords j a) * r j = r a)
    (hd : ringKrullDim (projectiveChartRing k coords j ⧸
      RingHom.ker ((IsLocalRing.residue A).comp h.toRingHom)) ≠ 0) :
    ∃ a, IsLocalRing.residue A (r a) ∉ (algebraMap k (IsLocalRing.ResidueField A)).range := by
  classical
  let ρ := IsLocalRing.residue A
  let f : projectiveChartRing k coords j →ₐ[k] IsLocalRing.ResidueField A :=
    { toRingHom := ρ.comp h.toRingHom
      commutes' := fun c => by
        change IsLocalRing.residue A (h (algebraMap k _ c)) = algebraMap k _ c
        rw [h.commutes, ← IsLocalRing.ResidueField.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply] }
  have he : f (projectiveChartCoordinate coords j e) * ρ (r j) = 1 := by
    simpa only [f, ρ, RingHom.comp_apply, AlgHom.coe_mk, map_mul, hOne, map_one]
      using congrArg ρ (hRatio e)
  have hj : ρ (r j) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact zero_ne_one he
  obtain ⟨a, ha⟩ := exists_nonconstant_projectiveChartCoordinate coords j f hd
  by_cases hConst : ∀ a, ρ (r a) ∈ (algebraMap k (IsLocalRing.ResidueField A)).range
  swap
  · exact not_forall.mp hConst
  exfalso
  obtain ⟨c, hc⟩ := hConst a
  obtain ⟨d, hd⟩ := hConst j
  have hEq : f (projectiveChartCoordinate coords j a) * ρ (r j) = ρ (r a) := by
    change ρ (h (projectiveChartCoordinate coords j a)) * ρ (r j) = ρ (r a)
    rw [← map_mul, hRatio]
  apply ha
  exact ⟨c / d, by rw [map_div₀, hc, hd]; exact ((eq_div_iff hj).mpr hEq).symm⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- At a normalized chart prime with positive-dimensional image,
    finite affine coordinates cannot all have constant residue. -/
theorem normalized_chart_exists_nonconstant_residue {L : Type*} [Field L] [Algebra K L]
    (coords : ι → K) {e j : ι} (hOne : coords e = 1) (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hd : ringKrullDim (projectiveChartRing k coords j ⧸
      p.under (projectiveChartRing k coords j)) ≠ 0)
    (f : Localization.AtPrime p →+* L) (hInj : Function.Injective f)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (r : ι → Localization.AtPrime p) (hr : ∀ a, f (r a) = algebraMap K L (coords a)) :
    let R := projectiveChartRing k coords j
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra k A :=
      ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    ∃ a, IsLocalRing.residue A (r a) ∉ (algebraMap k (IsLocalRing.ResidueField A)).range := by
  let R := projectiveChartRing k coords j
  let C := integralClosure R L
  let A := Localization.AtPrime p
  letI : Algebra k A :=
    ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
  let g : R →ₐ[k] A :=
    { toRingHom := (algebraMap C A).comp (algebraMap R C)
      commutes' := fun _ => rfl }
  have hR : r e = 1 := by
    apply hInj
    rw [hr, hOne, map_one, map_one]
  have hRatio (a : ι) : g (projectiveChartCoordinate coords j a) * r j = r a := by
    apply hInj
    rw [map_mul, hr j, hr a]
    have hg (x : R) : f (g x) = algebraMap K L (x : K) := by
      change f (algebraMap C A (algebraMap R C x)) = algebraMap K L (x : K)
      rw [hf, ← IsScalarTower.algebraMap_apply R C L, IsScalarTower.algebraMap_apply R K L]
      rfl
    rw [hg (projectiveChartCoordinate coords j a), ← map_mul]
    exact congrArg (algebraMap K L) (div_mul_cancel₀ (coords a) hj)
  have hKer : RingHom.ker ((IsLocalRing.residue A).comp g.toRingHom) = p.under R := by
    change Ideal.comap (algebraMap R C) (Ideal.comap (algebraMap C A)
      (RingHom.ker (IsLocalRing.residue A))) = p.under R
    rw [IsLocalRing.ker_residue, Localization.AtPrime.comap_maximalIdeal, Ideal.under_def]
  exact exists_nonconstant_homogeneous_residue coords g r hR hRatio (hKer.symm ▸ hd)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- For a chart written with a homogenizing coordinate equal to one,
    the nonconstant residue belongs to one of the affine coordinates. -/
theorem normalized_chart_exists_nonconstant_affine_residue {L : Type*} [Field L] [Algebra K L]
    (coords : Option ι → K) (hOne : coords none = 1) {j : Option ι} (hj : coords j ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing k coords j) L)) [p.IsPrime]
    (hd : ringKrullDim (projectiveChartRing k coords j ⧸
      p.under (projectiveChartRing k coords j)) ≠ 0)
    (f : Localization.AtPrime p →+* L) (hInj : Function.Injective f)
    (hf : ∀ a : integralClosure (projectiveChartRing k coords j) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (r : ι → Localization.AtPrime p) (hr : ∀ a, f (r a) = algebraMap K L (coords (some a))) :
    let R := projectiveChartRing k coords j
    let C := integralClosure R L
    let A := Localization.AtPrime p
    letI : Algebra k A :=
      ((algebraMap C A).comp ((algebraMap R C).comp (algebraMap k R))).toAlgebra
    ∃ a, IsLocalRing.residue A (r a) ∉ (algebraMap k (IsLocalRing.ResidueField A)).range := by
  let x : Option ι → Localization.AtPrime p := fun a => a.elim 1 r
  have hx (a : Option ι) : f (x a) = algebraMap K L (coords a) := by
    cases a with
    | none => simp [x, hOne]
    | some a => exact hr a
  obtain ⟨a, ha⟩ := normalized_chart_exists_nonconstant_residue coords hOne hj p hd f hInj hf x hx
  cases a with
  | none => exact (ha ⟨1, by simp [x]⟩).elim
  | some a => exact ⟨a, ha⟩

end

end SaariVerification
