import SaariVerification.ReducedPhaseIdentification
import SaariVerification.ReducedShapeFinite

/-!
The field carrying the moving-frame Newtonian derivation is a finite
extension of the signed-distance field. The embedding agrees with the
one through the reduced shape field.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 170000

private theorem finiteDimensional_transport {k E T L : Type*} [Field k] [Field E] [Field T]
    [Field L] [Algebra k E] [Algebra k T] [Algebra k L] (f : T ≃ₐ[k] L) (g : E →ₐ[k] T)
    (h : letI : Algebra E T := g.toRingHom.toAlgebra
      FiniteDimensional E T) :
    letI : Algebra E L := (f.toAlgHom.comp g).toRingHom.toAlgebra
    FiniteDimensional E L := by
  letI : Algebra E T := g.toRingHom.toAlgebra
  letI : Algebra E L := (f.toAlgHom.comp g).toRingHom.toAlgebra
  letI : FiniteDimensional E T := h
  let e : T →ₗ[E] L :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a b => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        change f (g a * b) = f (g a) * f b
        exact f.map_mul _ _ }
  exact FiniteDimensional.of_surjective e f.surjective

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime] {i j : ι} [(q.reducedPhaseIdeal i j).IsPrime]

set_option maxHeartbeats 1300000 in
private def reducedPhaseEquiv (hij : i ≠ j) :
    q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] q.reducedPhaseField i j := by
  let f := q.reducedPhaseFunctionFieldToPhaseField hij
  let T := q.reducedPhaseField i j
  let g : q.ReducedPhaseFunctionField i j →ₐ[ℂ] T := f.codRestrict T.toSubalgebra (fun z => by
    change f z ∈ q.reducedPhaseField i j
    rw [← q.reducedPhaseFunctionFieldToPhaseField_range hij]
    exact AlgHom.mem_fieldRange.mpr ⟨z, rfl⟩)
  refine AlgEquiv.ofBijective g ⟨g.injective, ?_⟩
  intro z
  have hz : z.val ∈ f.fieldRange := by
    change z.val ∈ (q.reducedPhaseFunctionFieldToPhaseField hij).fieldRange
    rw [q.reducedPhaseFunctionFieldToPhaseField_range hij]
    exact z.property
  obtain ⟨w, h⟩ := AlgHom.mem_fieldRange.mp hz
  exact ⟨w, Subtype.ext h⟩

set_option maxHeartbeats 1100000 in
private def reducedShapeFieldToReducedPhaseField (i j : ι) :
    q.ReducedShapeField i j →ₐ[ℂ] q.reducedPhaseField i j :=
  let F := q.ReducedShapeField i j
  let b := q.reducedShapeFieldToPhaseField i j
  letI : Algebra F q.PhaseField := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ F q.PhaseField := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  let T := IntermediateField.adjoin F (Set.range (q.phaseVelocityValues i j))
  IsScalarTower.toAlgHom ℂ F T

set_option maxHeartbeats 1300000 in
/-- The reduced shape field embeds in the orbit's reduced phase
    function field. -/
def reducedShapeFieldToReducedPhaseFunctionField (hij : i ≠ j) :
    q.ReducedShapeField i j →ₐ[ℂ] q.ReducedPhaseFunctionField i j :=
  (q.reducedPhaseEquiv hij).symm.toAlgHom.comp (q.reducedShapeFieldToReducedPhaseField i j)

set_option maxHeartbeats 1300000 in
theorem reducedShapeFieldToReducedPhaseFunctionField_apply (hij : i ≠ j)
    (a : q.ReducedShapeField i j) :
    q.reducedPhaseFunctionFieldToPhaseField hij (q.reducedShapeFieldToReducedPhaseFunctionField hij a) =
      q.reducedShapeFieldToPhaseField i j a := by
  let e := q.reducedPhaseEquiv hij
  let b := q.reducedShapeFieldToReducedPhaseField i j
  change (↑(e (e.symm (b a))) : q.PhaseField) = q.reducedShapeFieldToPhaseField i j a
  rw [e.apply_symm_apply]
  rfl

variable [q.signedDistanceIdeal.IsPrime]

/-- The signed-distance field embeds canonically in the moving-frame
    phase function field. -/
def signedDistanceFieldToReducedPhaseFunctionField (hij : i ≠ j) :
    q.SignedDistanceField →ₐ[ℂ] q.ReducedPhaseFunctionField i j :=
  (q.reducedShapeFieldToReducedPhaseFunctionField hij).comp
    (q.signedDistanceFieldToReducedShapeField hij)

set_option maxHeartbeats 1900000 in
/-- Finite extension used to normalize the projective signed-distance
    closure in the reduced phase function field. -/
theorem reducedPhaseFunctionField_finite_over_signedDistances [Nontrivial ι] [DecidableEq ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    letI : Algebra q.SignedDistanceField (q.ReducedPhaseFunctionField i j) :=
      (q.signedDistanceFieldToReducedPhaseFunctionField hij).toRingHom.toAlgebra
    FiniteDimensional q.SignedDistanceField (q.ReducedPhaseFunctionField i j) := by
  let E := q.SignedDistanceField
  let F := q.ReducedShapeField i j
  let L := q.PhaseField
  let a := q.reducedShapeFieldToPhaseField i j
  letI : Algebra F L := a.toRingHom.toAlgebra
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  let T := IntermediateField.adjoin F (Set.range (q.phaseVelocityValues i j))
  let b := q.signedDistanceFieldToReducedShapeField hij
  letI : Algebra E F := b.toRingHom.toAlgebra
  let g : E →ₐ[ℂ] T := (IsScalarTower.toAlgHom ℂ F T).comp b
  letI : Algebra E T := g.toRingHom.toAlgebra
  letI : IsScalarTower E F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional E F := q.reducedShapeField_finite_over_signedDistances hcenter hij hI
  letI : FiniteDimensional F T := q.reducedPhaseField_finite_over_shape ho hc hcenter hij ht₀ hI
  have hT : FiniteDimensional E T := FiniteDimensional.trans E F T
  exact finiteDimensional_transport (q.reducedPhaseEquiv hij).symm g hT

end
end SaariVerification.NewtonianTrajectory
