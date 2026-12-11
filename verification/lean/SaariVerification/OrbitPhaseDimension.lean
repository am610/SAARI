import SaariVerification.ReducedPhaseProjection
import SaariVerification.ReducedShapeField

/-!
The reduced phase field is obtained from the reduced shape field by
adjoining finitely many algebraic velocity coordinates. Since the
reduced shape field is algebraic over the signed-distance field,
these fields have the same transcendence degree.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 170000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  [q.phaseIdeal.IsPrime]

def phaseVelocityValues (i j : ι) (e : VelocityIndex ι) : q.PhaseField :=
  algebraMap q.PhaseCoordinateRing q.PhaseField (q.reducedVelocity i j e)

/-- The function field of reduced positions, velocities and reciprocal
    distances, as a subfield of the full Cartesian phase field. -/
def reducedPhaseField (i j : ι) : IntermediateField ℂ q.PhaseField :=
  let b := q.reducedShapeFieldToPhaseField i j
  letI : Algebra (q.ReducedShapeField i j) q.PhaseField := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (q.ReducedShapeField i j) q.PhaseField :=
    IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  (IntermediateField.adjoin (q.ReducedShapeField i j)
    (Set.range (q.phaseVelocityValues i j))).restrictScalars ℂ

/-- Adjoining the actual reduced velocities gives a finite field extension
    of the reduced shape field. -/
theorem reducedPhaseField_finite_over_shape [Nontrivial ι] [DecidableEq ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    letI : Algebra (q.ReducedShapeField i j) q.PhaseField :=
      (q.reducedShapeFieldToPhaseField i j).toRingHom.toAlgebra
    FiniteDimensional (q.ReducedShapeField i j)
      (IntermediateField.adjoin (q.ReducedShapeField i j) (Set.range (q.phaseVelocityValues i j))) := by
  letI : Algebra (q.ReducedShapeField i j) q.PhaseField :=
    (q.reducedShapeFieldToPhaseField i j).toRingHom.toAlgebra
  letI : Finite (Set.range (q.phaseVelocityValues i j)) := (Set.finite_range _).to_subtype
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨e, rfl⟩
  exact q.reducedVelocity_isIntegral_over_shape_field ho hc hcenter hij ht₀ hI e

set_option maxHeartbeats 1200000 in
theorem reducedPhaseField_trdeg_eq_shape [Nontrivial ι] [DecidableEq ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    Algebra.trdeg ℂ (q.reducedPhaseField i j) = Algebra.trdeg ℂ (q.ReducedShapeField i j) := by
  let F := q.ReducedShapeField i j
  let L := q.PhaseField
  let b := q.reducedShapeFieldToPhaseField i j
  letI : Algebra F L := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ F L := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  let T := IntermediateField.adjoin F (Set.range (q.phaseVelocityValues i j))
  letI : FiniteDimensional F T := q.reducedPhaseField_finite_over_shape ho hc hcenter hij ht₀ hI
  have h₀ : Algebra.trdeg F T = 0 := trdeg_eq_zero
  have hs := trdeg_add_eq ℂ F (A := T)
  rw [h₀, add_zero] at hs
  exact hs.symm

variable [q.signedDistanceIdeal.IsPrime]

private theorem trdeg_eq_of_integral_extension {K : Type*} {E F : Type v}
    [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] (b : E →ₐ[K] F)
    (h : letI : Algebra E F := b.toRingHom.toAlgebra
      Algebra.IsIntegral E F) : Algebra.trdeg K F = Algebra.trdeg K E := by
  letI : Algebra E F := b.toRingHom.toAlgebra
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq (fun c => (b.commutes c).symm)
  letI : Algebra.IsAlgebraic E F := ⟨fun z => (h.isIntegral z).isAlgebraic⟩
  have h₀ : Algebra.trdeg E F = 0 := trdeg_eq_zero
  have hs := trdeg_add_eq K E (A := F)
  rw [h₀, add_zero] at hs
  exact hs.symm

set_option maxHeartbeats 1600000 in
theorem reducedShapeField_trdeg_eq_signedDistances [Nontrivial ι] (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    Algebra.trdeg ℂ (q.ReducedShapeField i j) = Algebra.trdeg ℂ q.SignedDistanceField := by
  exact trdeg_eq_of_integral_extension (q.signedDistanceFieldToReducedShapeField hij)
    (q.reducedShapeField_isIntegral hcenter hij hI)

/-- The reduced phase and signed-distance closures have the same
    function-field transcendence degree. -/
theorem reducedPhaseField_trdeg_eq_signedDistances [Nontrivial ι] [DecidableEq ι]
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : ι} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) :
    Algebra.trdeg ℂ (q.reducedPhaseField i j) = Algebra.trdeg ℂ q.SignedDistanceField :=
  (q.reducedPhaseField_trdeg_eq_shape ho hc hcenter hij ht₀ hI).trans
    (q.reducedShapeField_trdeg_eq_signedDistances hcenter hij hI)

end
end SaariVerification.NewtonianTrajectory
