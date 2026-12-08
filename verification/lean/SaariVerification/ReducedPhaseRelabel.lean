import SaariVerification.Relabel
import SaariVerification.FourEdgeLabeling
import SaariVerification.ReducedFrameBoundary

namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 180000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

/-- Relabel the bodies in both kinds of phase coordinate. -/
def phaseIndexRelabel (order : Equiv.Perm ι) : Equiv.Perm (PhaseIndex ι) :=
  ((Equiv.refl (Fin 4)).prodCongr order).sumCongr (order.prodCongr order)

private theorem relabel_reduced_evaluation (order : Equiv.Perm ι) (a b : ι) (t : ℝ)
    (P : PhasePolynomial (PhaseIndex ι)) :
    MvPolynomial.aeval (q.reducedPhaseValue (order a) (order b) t)
      (MvPolynomial.rename (phaseIndexRelabel order) P) =
    MvPolynomial.aeval ((q.relabel order).reducedPhaseValue a b t) P := by
  rw [MvPolynomial.aeval_rename]
  have hValues : q.reducedPhaseValue (order a) (order b) t ∘ phaseIndexRelabel order =
      (q.relabel order).reducedPhaseValue a b t := by
    funext j
    rcases j with ⟨k, i⟩ | ⟨i, j⟩
    · rfl
    · rfl
  rw [hValues]

private theorem relabel_reducedPhaseIdeal (order : Equiv.Perm ι) (a b : ι) :
    (q.relabel order).reducedPhaseIdeal a b =
      (q.reducedPhaseIdeal (order a) (order b)).comap
        (MvPolynomial.renameEquiv ℂ (phaseIndexRelabel order)).toRingEquiv.toRingHom := by
  ext P
  change P ∈ (q.relabel order).reducedPhaseIdeal a b ↔
    MvPolynomial.rename (phaseIndexRelabel order) P ∈ q.reducedPhaseIdeal (order a) (order b)
  rw [mem_polynomialFlowIdeal, mem_polynomialFlowIdeal]
  simp only [q.relabel_reduced_evaluation order a b]

/-- Relabeling both the bodies and the reference edge gives the same
reduced phase coordinate ring. -/
def reducedPhaseRelabelEquiv (order : Equiv.Perm ι) (a b : ι) :
    (q.relabel order).ReducedPhaseCoordinateRing a b ≃ₐ[ℂ] q.ReducedPhaseCoordinateRing (order a) (order b) := by
  let e := MvPolynomial.renameEquiv ℂ (phaseIndexRelabel order)
  refine Ideal.quotientEquivAlg ((q.relabel order).reducedPhaseIdeal a b)
    (J := q.reducedPhaseIdeal (order a) (order b)) e ?_
  change q.reducedPhaseIdeal (order a) (order b) =
    ((q.relabel order).reducedPhaseIdeal a b).map e.toRingEquiv.toRingHom
  rw [q.relabel_reducedPhaseIdeal order a b]
  exact (Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective _).symm

theorem reducedPhaseRelabelEquiv_mk (order : Equiv.Perm ι) (a b : ι)
    (P : PhasePolynomial (PhaseIndex ι)) :
    q.reducedPhaseRelabelEquiv order a b (Ideal.Quotient.mkₐ ℂ ((q.relabel order).reducedPhaseIdeal a b) P) =
    Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal (order a) (order b))
      (MvPolynomial.rename (phaseIndexRelabel order) P) := rfl

/-- The ring relabeling commutes with the reduced Newtonian derivation. -/
theorem reducedPhaseDerivation_relabel (ho : IsOpen times)
    (order : Equiv.Perm ι) {a b : ι} (hab : a ≠ b)
    (v : (q.relabel order).ReducedPhaseCoordinateRing a b) :
    q.reducedPhaseDerivation ho (order.injective.ne hab) (q.reducedPhaseRelabelEquiv order a b v) =
      q.reducedPhaseRelabelEquiv order a b ((q.relabel order).reducedPhaseDerivation ho hab v) := by
  apply q.reducedPhaseRing_eq_of_eval
  intro t ht
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ ((q.relabel order).reducedPhaseIdeal a b) v
  rw [q.reducedPhaseRelabelEquiv_mk, q.reducedPhaseDerivation_apply_mk,
    (q.relabel order).reducedPhaseDerivation_apply_mk, q.reducedPhaseRelabelEquiv_mk,
    q.evalReducedPhaseRing_mk, q.evalReducedPhaseRing_mk, q.relabel_reduced_evaluation]
  have hOld := hasDerivAt_polynomial_along_flow (reducedPhaseVectorField (order a) (order b))
    (q.reducedPhaseValue (order a) (order b)) (q.hasDerivAt_reducedPhaseValue ht (order.injective.ne hab))
    (MvPolynomial.rename (phaseIndexRelabel order) P)
  have hNew := hasDerivAt_polynomial_along_flow (reducedPhaseVectorField a b)
    ((q.relabel order).reducedPhaseValue a b) ((q.relabel order).hasDerivAt_reducedPhaseValue ht hab) P
  exact (hOld.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    (q.relabel_reduced_evaluation order a b t P).symm)).unique hNew

section FunctionFields

variable (order : Equiv.Perm ι) {a b : ι}
  [((q.relabel order).reducedPhaseIdeal a b).IsPrime] [(q.reducedPhaseIdeal (order a) (order b)).IsPrime]

/-- Relabeling induces an isomorphism on the reduced phase fields. -/
def reducedPhaseFunctionFieldRelabelEquiv :
    (q.relabel order).ReducedPhaseFunctionField a b ≃ₐ[ℂ] q.ReducedPhaseFunctionField (order a) (order b) :=
  IsFractionRing.algEquivOfAlgEquiv (q.reducedPhaseRelabelEquiv order a b)

omit [((q.relabel order).reducedPhaseIdeal a b).IsPrime] [(q.reducedPhaseIdeal (order a) (order b)).IsPrime] in
theorem reducedPhaseFunctionFieldRelabelEquiv_algebraMap
    (v : (q.relabel order).ReducedPhaseCoordinateRing a b) :
    q.reducedPhaseFunctionFieldRelabelEquiv order (algebraMap _ ((q.relabel order).ReducedPhaseFunctionField a b) v) =
      algebraMap _ (q.ReducedPhaseFunctionField (order a) (order b)) (q.reducedPhaseRelabelEquiv order a b v) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (q.reducedPhaseRelabelEquiv order a b) v

set_option maxHeartbeats 3000000 in
/-- Relabeling the field preserves differentiation in physical time. -/
theorem reducedPhaseFieldDerivation_relabel (ho : IsOpen times) (hc : IsPreconnected times)
    (ht : times.Nonempty) (hab : a ≠ b) (x : (q.relabel order).ReducedPhaseFunctionField a b) :
    q.reducedPhaseFieldDerivation ho hc ht (order.injective.ne hab) (q.reducedPhaseFunctionFieldRelabelEquiv order x) =
      q.reducedPhaseFunctionFieldRelabelEquiv order ((q.relabel order).reducedPhaseFieldDerivation ho hc ht hab x) := by
  obtain ⟨u, v, _, hx⟩ := IsFractionRing.div_surjective (A := (q.relabel order).ReducedPhaseCoordinateRing a b) x
  rw [← hx, map_div₀, (q.reducedPhaseFieldDerivation ho hc ht (order.injective.ne hab)).leibniz_div,
    ((q.relabel order).reducedPhaseFieldDerivation ho hc ht hab).leibniz_div]
  simp only [smul_eq_mul, map_inv₀, map_mul, map_pow, map_sub,
    q.reducedPhaseFunctionFieldRelabelEquiv_algebraMap order,
    q.reducedPhaseFieldDerivation_algebraMap ho hc ht,
    (q.relabel order).reducedPhaseFieldDerivation_algebraMap ho hc ht,
    q.reducedPhaseDerivation_relabel ho order hab]

omit [((q.relabel order).reducedPhaseIdeal a b).IsPrime] [(q.reducedPhaseIdeal (order a) (order b)).IsPrime] in
theorem reducedFieldCoordinate_relabel (e : PhaseIndex ι) :
    q.reducedPhaseFunctionFieldRelabelEquiv order ((q.relabel order).reducedFieldCoordinate (i := a) (j := b) e) =
      q.reducedFieldCoordinate (i := order a) (j := order b) (phaseIndexRelabel order e) := by
  unfold reducedFieldCoordinate reducedPhasePolynomialValue
  rw [q.reducedPhaseFunctionFieldRelabelEquiv_algebraMap, q.reducedPhaseRelabelEquiv_mk, MvPolynomial.rename_X]

variable [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  [(q.relabel order).phaseIdeal.IsPrime] [(q.relabel order).signedDistanceIdeal.IsPrime]

/-- The reduced field relabeling carries the signed distance to the
signed distance of the relabeled pair. -/
theorem reducedSignedCoordinate_relabel (hab : a ≠ b) {i j : ι} (hij : i ≠ j) :
    q.reducedPhaseFunctionFieldRelabelEquiv order ((q.relabel order).signedDistanceFieldToReducedPhaseFunctionField hab
      (algebraMap _ (q.relabel order).SignedDistanceField ((q.relabel order).signedCoordinate (i, j)))) =
    q.signedDistanceFieldToReducedPhaseFunctionField (order.injective.ne hab)
      (algebraMap _ q.SignedDistanceField (q.signedCoordinate (order i, order j))) := by
  rw [(q.relabel order).signedDistance_eq_inverse_reducedReciprocal hab hij,
    q.signedDistance_eq_inverse_reducedReciprocal (order.injective.ne hab) (order.injective.ne hij),
    map_inv₀, q.reducedFieldCoordinate_relabel order]
  rfl

end FunctionFields

end

end SaariVerification.NewtonianTrajectory
