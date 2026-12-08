import SaariVerification.FiniteBoundaryInertial

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  {i j : ι} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 170000 in
set_option maxHeartbeats 2700000 in
/-- Adding the frame angular term to the time derivation gives the
circular acceleration directly in the reduced field, before any rotation
extension is chosen. -/
theorem reducedField_circular_covariant_acceleration (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) (hN : times.Nonempty) (η : ℂ) (hη : η ^ 2 = -1) :
    let F := q.ReducedPhaseFunctionField i j
    let D := q.reducedPhaseFieldDerivation ho hc hN hij
    let ω := algebraMap ℂ F η * q.reducedFieldAngularRate (i := i) (j := j)
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let x (a : ι) := v (.inl (0, a)) + (algebraMap ℂ F η) * v (.inl (1, a))
    let T (z : F) := D z + ω * z
    ∀ a, T (T (x a)) = ∑ b, (x b - x a) * v (.inr (a, b)) ^ 3 := by
  intro F D ω v x T a
  have hRotation : ((1 : F) • D) (1 : F) = (algebraMap ℂ F η *
      (1 * q.reducedFieldAngularRate (i := i) (j := j)) + (-ω)) * 1 := by
    simp only [one_smul, D.map_one_eq_zero, one_mul, mul_one]
    change 0 = ω + (-ω)
    exact (add_neg_cancel ω).symm
  have h := q.reducedField_rotated_circular_dynamics hij ho hc hN η hη 1 (-ω) 1 hRotation a
  let y := v (.inl (2, a)) + (algebraMap ℂ F η) * v (.inl (3, a))
  have hx : D (x a) = y + (-ω) * x a := by
    simpa only [D, ω, x, y, v, one_smul, one_mul] using h.1
  have hy : D y = (∑ b, (x b - x a) * v (.inr (a, b)) ^ 3) + (-ω) * y := by
    simpa only [D, ω, x, y, v, one_smul, one_mul] using h.2
  have hx' : T (x a) = y := by
    change D (x a) + ω * x a = y
    rw [hx]
    ring
  rw [hx']
  change D y + ω * y = _
  rw [hy]
  ring

end

end SaariVerification.NewtonianTrajectory
