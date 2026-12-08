import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
Chosen lifts of transcendence basis values extend to separable function
fields across nilpotent quotient maps.
-/
namespace SaariVerification

open scoped nonZeroDivisors

universe u v

set_option maxHeartbeats 2600000 in
/-- An algebra map from a characteristic-zero field lifts through a
nilpotent quotient with freely prescribed lifts of its transcendence basis. -/
theorem exists_nilpotent_lift_with_basis_values {k K T Q : Type u} {ι : Type v}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    [CommRing T] [Algebra k T] [CommRing Q] [Algebra k Q]
    (π : Q →ₐ[k] T) (hπ : Function.Surjective π)
    (hNil : IsNilpotent (RingHom.ker π.toRingHom))
    (g : K →ₐ[k] T) (b : ι → K) (hb : IsTranscendenceBasis k b)
    (B : ι → Q) (hB : ∀ i, π (B i) = g (b i)) :
    ∃ f : K →ₐ[k] Q, (∀ a, π (f a) = g a) ∧ ∀ i, f (b i) = B i := by
  let M := MvPolynomial ι k
  let R := FractionRing M
  let S := IntermediateField.adjoin k (Set.range b)
  let e : R ≃ₐ[k] S := hb.1.aevalEquivField
  let p : M →ₐ[k] Q := MvPolynomial.aeval B
  let q : M →ₐ[k] K := MvPolynomial.aeval b
  have hEval : π.comp p = g.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, p, q] using hB i
  let c := π.toRingHom.quotientKerEquivOfSurjective hπ
  have hDen (a : M⁰) : IsUnit (p (a : M)) := by
    have ha : q (a : M) ≠ 0 :=
      (map_ne_zero_iff q (algebraicIndependent_iff_injective_aeval.mp hb.1)).mpr
        (nonZeroDivisors.ne_zero a.property)
    have hu : IsUnit (g (q (a : M))) := (isUnit_iff_ne_zero.mpr ha).map g.toRingHom
    have hEq : π (p (a : M)) = g (q (a : M)) := AlgHom.congr_fun hEval a
    rw [← hEq] at hu
    change IsUnit (c (Ideal.Quotient.mk _ (p (a : M)))) at hu
    exact hNil.isUnit_quotient_mk_iff.mp (c.isUnit_map.mp hu)
  let j : R →ₐ[k] Q := IsLocalization.liftAlgHom hDen
  let fS := j.comp e.symm.toAlgHom
  have hE (a : M) : (e (algebraMap M R a) : K) = q a :=
    hb.1.aevalEquivField_algebraMap_apply_coe a
  have heq : π.comp j = (g.comp S.val).comp e.toAlgHom := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors M)
    apply RingHom.ext
    intro a
    change π (j (algebraMap M R a)) = g (e (algebraMap M R a) : K)
    rw [show j (algebraMap M R a) = p a from IsLocalization.lift_eq hDen a, hE]
    exact AlgHom.congr_fun hEval a
  have hS (a : S) : π (fS a) = g (a : K) := by
    have he := AlgHom.congr_fun heq (e.symm a)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply, fS] using he
  letI : Algebra S Q := fS.toRingHom.toAlgebra
  letI : Algebra S T := (g.comp S.val).toRingHom.toAlgebra
  letI : IsScalarTower k S Q := IsScalarTower.of_algebraMap_eq (fun a => (fS.commutes a).symm)
  letI : IsScalarTower k S T :=
    IsScalarTower.of_algebraMap_eq (fun a => ((g.comp S.val).commutes a).symm)
  let π' : Q →ₐ[S] T := { toRingHom := π.toRingHom, commutes' := hS }
  let g' : K →ₐ[S] T := { toRingHom := g.toRingHom, commutes' := fun _ => rfl }
  letI : Algebra.IsAlgebraic S K := hb.isAlgebraic_field
  letI : CharZero S := Algebra.charZero_of_charZero k S
  letI : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isSeparable S K
  let f := Algebra.FormallySmooth.liftOfSurjective g' π' hπ hNil
  refine ⟨f.restrictScalars k, fun a =>
    Algebra.FormallySmooth.liftOfSurjective_apply g' π' hπ hNil a, ?_⟩
  intro i
  let a := algebraMap M R (MvPolynomial.X i)
  have hx : (e a : K) = b i := (hE (MvPolynomial.X i)).trans (MvPolynomial.aeval_X b i)
  change f (b i) = B i
  rw [← hx]
  change f (algebraMap S K (e a)) = B i
  rw [f.commutes]
  change j (e.symm (e a)) = B i
  rw [AlgEquiv.symm_apply_apply]
  exact (IsLocalization.lift_eq hDen (MvPolynomial.X i)).trans (MvPolynomial.aeval_X B i)

end SaariVerification
