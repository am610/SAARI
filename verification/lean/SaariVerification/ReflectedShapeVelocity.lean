import SaariVerification.ReducedShapeRealVelocity

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {ι : Type*} [Fintype ι]

private def reflectPhaseCoordinate (e : ScaledPhaseIndex ι) : PhasePolynomial (ScaledPhaseIndex ι) :=
  match e with
  | some (.inl (k, _)) => if k = 1 ∨ k = 3 then -X e else X e
  | _ => X e

private def reflectPhase : PhasePolynomial (ScaledPhaseIndex ι) →ₐ[ℂ] PhasePolynomial (ScaledPhaseIndex ι) :=
  aeval reflectPhaseCoordinate

private theorem reflectPhase_vectorField (e : ScaledPhaseIndex ι) :
    reflectPhase (scaledPhaseVectorField e) = lieDerivative scaledPhaseVectorField (reflectPhase (X e)) := by
  cases e with
  | none => simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, scaledPhaseVectorField]
  | some e =>
    rcases e with ⟨k, i⟩ | ⟨i, j⟩
    · fin_cases k
      · change reflectPhase (scaledPhaseVectorField (some (.inl (0, i)))) = _
        simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, (scaledPhaseVectorField_position i).1]
      · change reflectPhase (scaledPhaseVectorField (some (.inl (1, i)))) = _
        simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, (scaledPhaseVectorField_position i).2]
      · change reflectPhase (scaledPhaseVectorField (some (.inl (2, i)))) =
          lieDerivative scaledPhaseVectorField (reflectPhase (X (some (.inl (2, i)))))
        simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, (scaledPhaseVectorField_velocity i).1]
      · change reflectPhase (scaledPhaseVectorField (some (.inl (3, i)))) =
          lieDerivative scaledPhaseVectorField (reflectPhase (X (some (.inl (3, i)))))
        have hV := (scaledPhaseVectorField_velocity i).2
        simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, hV, ← Finset.sum_neg_distrib, ← mul_neg]
        congr 1
        funext j
        ring
    · simp [reflectPhase, reflectPhaseCoordinate, lieDerivative_X, scaledPhaseVectorField_reciprocal]
      ring

omit [Fintype ι] in
private theorem newtonDistance_reflect_y (x y : ι → ℝ) (i j : ι) :
    newtonDistance x (fun k => -y k) i j = newtonDistance x y i j := by
  unfold newtonDistance squaredDistance
  congr 1
  ring

/-- Reflection of a Cartesian axis and its corresponding velocity
leaves the potential Lie jets invariant at arbitrary complex velocities. -/
theorem realShape_reflect_y_potentialLieJet (x y : ι → ℝ) (u v : ι → ℂ) (force U : ℂ) (n : ℕ) :
    aeval (realShapeVelocityPhaseValue x (fun i => -y i) u (fun i => -v i) force)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) =
      aeval (realShapeVelocityPhaseValue x y u v force)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable U) n) := by
  have hEval : aeval (realShapeVelocityPhaseValue x (fun i => -y i) u (fun i => -v i) force) =
      (aeval (realShapeVelocityPhaseValue x y u v force)).comp reflectPhase := by
    apply MvPolynomial.algHom_ext
    intro e
    cases e with
    | none => simp [reflectPhase, reflectPhaseCoordinate, realShapeVelocityPhaseValue]
    | some e =>
      rcases e with ⟨k, i⟩ | ⟨i, j⟩
      · fin_cases k <;> simp [reflectPhase, reflectPhaseCoordinate, realShapeVelocityPhaseValue]
      · simp [reflectPhase, reflectPhaseCoordinate, realShapeVelocityPhaseValue, newtonDistance_reflect_y]
  have hObservable : reflectPhase (scaledPotentialObservable (ι := ι) U) = scaledPotentialObservable U := by
    simp [reflectPhase, reflectPhaseCoordinate, scaledPotentialObservable_coordinates]
  rw [hEval, AlgHom.comp_apply, map_lieJet_of_X _ _ _ reflectPhase_vectorField, hObservable]

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.phaseIdeal.IsPrime]

set_option maxHeartbeats 2100000 in
/-- A lift of a real distance point may reflect the transverse axis.
In either orientation the corresponding centered virial velocity
passes the same potential jet tests in the target coordinates. -/
theorem reducedShape_exists_oriented_real_shape_velocity
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (x y : Fin 4 → ℝ) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hDistinct : ∀ a b, a ≠ b → (x a, y a) ≠ (x b, y b))
    (hx : ∀ a, ev (q.shapeX i j a) = (x a : ℂ))
    (hy : ∀ a, ev (q.shapeY i j a) = ((σ * y a : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance x y e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ v : VelocityIndex (Fin 4) → ℂ,
      (∀ k : Fin 2, ∑ a, v (k, a) = 0) ∧
      (∑ a, ((x a : ℂ) * v (0, a) + (y a : ℂ) * v (1, a))) = 0 ∧
      aeval v kineticForm = (q.potential t₀ : ℂ) ∧
      ∀ n < 58, aeval (realShapeVelocityPhaseValue x y (fun a => v (0, a)) (fun a => v (1, a)) 1)
        (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * (q.potential t₀ : ℂ))) n) = 0 := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := σ) (b := 1)).mp (by simpa using hσ) with h | h
  · exact q.reducedShape_exists_real_shape_velocity ho hc hcenter hij ht₀ hI ev x y hDistinct hx
      (fun a => by simpa only [h, one_mul] using hy a) hw
  · let y' (a : Fin 4) := -y a
    have hDistinct' (a b : Fin 4) (hab : a ≠ b) : (x a, y' a) ≠ (x b, y' b) := by
      intro he
      apply hDistinct a b hab
      simpa only [y', neg_neg] using congrArg (fun p : ℝ × ℝ => (p.1, -p.2)) he
    obtain ⟨v, hC, hR, hK, hJ⟩ := q.reducedShape_exists_real_shape_velocity ho hc hcenter hij ht₀ hI ev x y'
      hDistinct' hx (fun a => by simpa only [h, neg_one_mul, y'] using hy a)
      (fun e => by simpa only [y', newtonDistance_reflect_y] using hw e)
    let v' (e : VelocityIndex (Fin 4)) := if e.1 = 0 then v e else -v e
    have hV₀ (a : Fin 4) : v' (0, a) = v (0, a) := by simp [v']
    have hV₁ (a : Fin 4) : v' (1, a) = -v (1, a) := by simp [v']
    refine ⟨v', ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact (Finset.sum_congr rfl (fun a _ => hV₀ a)).trans (hC 0)
      · simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hV₁, Finset.sum_neg_distrib, hC 1, neg_zero]
    · simpa only [hV₀, hV₁, y', Complex.ofReal_neg, mul_neg, neg_mul] using hR
    · simpa only [kineticForm, kineticFormOver, map_sum, map_add, map_pow, aeval_X, hV₀, hV₁, neg_sq] using hK
    · intro n hn
      rw [show (fun a => v' (0, a)) = fun a => v (0, a) from funext hV₀,
        show (fun a => v' (1, a)) = fun a => -v (1, a) from funext hV₁]
      have hJ' := hJ n hn
      rw [← realShape_reflect_y_potentialLieJet x y' (fun a => v (0, a)) (fun a => v (1, a))] at hJ'
      simpa only [y', neg_neg] using hJ'

end

end SaariVerification.NewtonianTrajectory
