import SaariVerification.FractionDerivation
import SaariVerification.ReducedNewtonianFlow

/-!
The moving-frame vector field acts on the reduced phase coordinate ring
because its vanishing ideal is closed under Lie differentiation. The
action extends to the fraction field.
-/
namespace SaariVerification.NewtonianTrajectory

noncomputable section

set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)

abbrev reducedPhaseIdeal (i j : ι) := polynomialFlowIdeal (q.reducedPhaseValue i j) times

abbrev ReducedPhaseCoordinateRing (i j : ι) :=
  PhasePolynomial (PhaseIndex ι) ⧸ q.reducedPhaseIdeal i j

abbrev ReducedPhaseFunctionField (i j : ι) := FractionRing (q.ReducedPhaseCoordinateRing i j)

theorem reducedPhaseIdeal_isPrime (ho : IsOpen times) (hc : IsPreconnected times)
    (hn : times.Nonempty) {i j : ι} (hij : i ≠ j) : (q.reducedPhaseIdeal i j).IsPrime :=
  polynomialFlowIdeal_isPrime (reducedPhaseVectorField i j) (q.reducedPhaseValue i j) ho hc hn
    (fun _ ht e => q.hasDerivAt_reducedPhaseValue ht hij e)

/-- The Lie derivative descends to the reduced phase coordinate ring. -/
def reducedPhaseDerivation (ho : IsOpen times) {i j : ι} (hij : i ≠ j) :
    Derivation ℂ (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseCoordinateRing i j) :=
  polynomialFlowDerivation (reducedPhaseVectorField i j) (q.reducedPhaseValue i j)
    ho (fun _ ht e => q.hasDerivAt_reducedPhaseValue ht hij e)

theorem reducedPhaseDerivation_apply_mk (ho : IsOpen times) {i j : ι} (hij : i ≠ j)
    (p : PhasePolynomial (PhaseIndex ι)) :
    q.reducedPhaseDerivation ho hij (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) p) =
      Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j) (lieDerivative (reducedPhaseVectorField i j) p) :=
  polynomialFlowDerivation_apply_mk (reducedPhaseVectorField i j) (q.reducedPhaseValue i j)
    ho (fun _ ht e => q.hasDerivAt_reducedPhaseValue ht hij e) p

/-- The reduced phase function field carries the rational Newtonian
    derivation induced by the moving-frame equations. -/
def reducedPhaseFieldDerivation (ho : IsOpen times) (hc : IsPreconnected times) (hn : times.Nonempty)
    {i j : ι} (hij : i ≠ j) :
    Derivation ℂ (q.ReducedPhaseFunctionField i j) (q.ReducedPhaseFunctionField i j) :=
  letI : (q.reducedPhaseIdeal i j).IsPrime := q.reducedPhaseIdeal_isPrime ho hc hn hij
  fractionDerivation (q.reducedPhaseDerivation ho hij)

theorem reducedPhaseFieldDerivation_algebraMap (ho : IsOpen times) (hc : IsPreconnected times)
    (hn : times.Nonempty) {i j : ι} (hij : i ≠ j) (a : q.ReducedPhaseCoordinateRing i j) :
    q.reducedPhaseFieldDerivation ho hc hn hij
        (algebraMap (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j) a) =
      algebraMap (q.ReducedPhaseCoordinateRing i j) (q.ReducedPhaseFunctionField i j)
        (q.reducedPhaseDerivation ho hij a) := by
  letI : (q.reducedPhaseIdeal i j).IsPrime := q.reducedPhaseIdeal_isPrime ho hc hn hij
  exact fractionDerivation_algebraMap (q.reducedPhaseDerivation ho hij) a

def reducedPhaseCoordinate (i j : ι) : PhaseIndex ι → q.PhaseCoordinateRing
  | .inl (k, a) =>
    (![q.reducedX i j a, q.reducedY i j a, q.reducedVelocity i j (0, a),
      q.reducedVelocity i j (1, a)] : Fin 4 → q.PhaseCoordinateRing) k
  | .inr e => q.phaseCoordinate (.inr e)

private def reducedPhaseSubstitution (i j : ι) :
    PhasePolynomial (PhaseIndex ι) →ₐ[ℂ] q.PhaseCoordinateRing :=
  MvPolynomial.aeval (q.reducedPhaseCoordinate i j)

theorem eval_reducedPhaseCoordinate {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j)
    (e : PhaseIndex ι) :
    q.evalPhaseCoordinateRing t ht (q.reducedPhaseCoordinate i j e) = q.reducedPhaseValue i j t e := by
  rw [q.reducedPhaseValue_eq_rotatedAt ht hij]
  rcases e with ⟨k, a⟩ | ⟨a, b⟩
  · fin_cases k
    · exact q.eval_reducedX ht hij a
    · exact q.eval_reducedY ht hij a
    · simp [reducedPhaseCoordinate, reducedVelocity, phaseValue, rotatedAt, rotate]
    · simp [reducedPhaseCoordinate, reducedVelocity, phaseValue, rotatedAt, rotate]
  · exact (q.eval_phaseCoordinate t ht (.inr (a, b))).trans
      (q.rotatedAt_reciprocal ht hij t (a, b)).symm

private theorem reducedPhaseSubstitution_eval {t : ℝ} (ht : t ∈ times) {i j : ι} (hij : i ≠ j) :
    (q.evalPhaseCoordinateRing t ht).comp (q.reducedPhaseSubstitution i j) =
      MvPolynomial.aeval (q.reducedPhaseValue i j t) := by
  apply MvPolynomial.algHom_ext
  intro e
  simp only [AlgHom.comp_apply, reducedPhaseSubstitution, MvPolynomial.aeval_X]
  exact q.eval_reducedPhaseCoordinate ht hij e

/-- The moving-frame observables embed their coordinate ring in the
    Cartesian phase coordinate ring. -/
def reducedPhaseRingToPhaseRing {i j : ι} (hij : i ≠ j) :
    q.ReducedPhaseCoordinateRing i j →ₐ[ℂ] q.PhaseCoordinateRing :=
  Ideal.Quotient.liftₐ (q.reducedPhaseIdeal i j) (q.reducedPhaseSubstitution i j) (fun p hp =>
    q.phaseCoordinateRing_eq_zero_of_eval _ (fun t ht => by
      change ((q.evalPhaseCoordinateRing t ht).comp (q.reducedPhaseSubstitution i j)) p = 0
      rw [q.reducedPhaseSubstitution_eval ht hij]
      exact mem_polynomialFlowIdeal.mp hp t ht))

theorem reducedPhaseRingToPhaseRing_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (q.reducedPhaseRingToPhaseRing hij) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (q.reducedPhaseIdeal i j) a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_polynomialFlowIdeal.mpr
  intro t ht
  rw [← q.reducedPhaseSubstitution_eval ht hij, AlgHom.comp_apply]
  change q.reducedPhaseSubstitution i j p = 0 at ha
  rw [ha, map_zero]

theorem reducedPhaseRingToPhaseRing_X {i j : ι} (hij : i ≠ j) (e : PhaseIndex ι) :
    q.reducedPhaseRingToPhaseRing hij (Ideal.Quotient.mkₐ ℂ (q.reducedPhaseIdeal i j)
        (MvPolynomial.X e)) = q.reducedPhaseCoordinate i j e := by
  change q.reducedPhaseSubstitution i j (MvPolynomial.X e) = _
  rw [reducedPhaseSubstitution, MvPolynomial.aeval_X]

end
end SaariVerification.NewtonianTrajectory
