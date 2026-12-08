import SaariVerification.ReducedConservation

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] {times : Set ℝ} (q : NewtonianTrajectory ι times)
  {i j : ι}

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6500000 in
/-- The products of the two circular columns and their covariant velocities
give the conserved Cartesian quantities in either circular orientation. -/
theorem reducedField_circular_covariant_invariants (hij : i ≠ j) (ho : IsOpen times)
    (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (η : ℂ) (hη : η ^ 2 = -1) :
    let F := q.ReducedPhaseFunctionField i j
    let D := q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij
    let v := q.reducedFieldCoordinate (i := i) (j := j)
    let e := algebraMap ℂ F η
    let ω := e * q.reducedFieldAngularRate (i := i) (j := j)
    let X (a : ι) := v (.inl (0, a)) + e * v (.inl (1, a))
    let Y (a : ι) := v (.inl (0, a)) - e * v (.inl (1, a))
    let P (a : F) := D a + ω * a
    let M (a : F) := D a + (-ω) * a
    (∑ a, X a * Y a) = algebraMap ℂ F (q.moment t₀ : ℂ) ∧
    (∑ a, (X a * M (Y a) - P (X a) * Y a)) =
      algebraMap ℂ F (-2 * η * (q.angular t₀ : ℂ)) ∧
    (∑ a, P (X a) * M (Y a)) = algebraMap ℂ F (q.potential t₀ : ℂ) := by
  intro F D v e ω X Y P M
  have he : e ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (algebraMap ℂ F) hη
  have hDe : D e = 0 := D.map_algebraMap η
  have hVel (a : ι) :
      P (X a) = v (.inl (2, a)) + e * v (.inl (3, a)) ∧
      M (Y a) = v (.inl (2, a)) - e * v (.inl (3, a)) := by
    obtain ⟨hx, hy⟩ := q.reducedField_kinematics hij ho hc ⟨t₀, ht₀⟩ a
    change D (v (.inl (0, a))) = v (.inl (2, a)) + q.reducedFieldAngularRate * v (.inl (1, a)) at hx
    change D (v (.inl (1, a))) = v (.inl (3, a)) - q.reducedFieldAngularRate * v (.inl (0, a)) at hy
    constructor
    · simp only [P, X, ω, map_add, D.leibniz, smul_eq_mul, hx, hy, hDe, mul_zero, add_zero]
      linear_combination (q.reducedFieldAngularRate * v (.inl (1, a))) * he
    · simp only [M, Y, ω, map_sub, D.leibniz, smul_eq_mul, hx, hy, hDe, mul_zero, add_zero]
      linear_combination (q.reducedFieldAngularRate * v (.inl (1, a))) * he
  obtain ⟨hMoment, hAng, hKin⟩ := q.reducedField_invariants hij ho hc ht₀ hI
  have hNorm (x y : F) : (x + e * y) * (x - e * y) = x ^ 2 + y ^ 2 := by
    linear_combination -(y ^ 2) * he
  refine ⟨?_, ?_, ?_⟩
  · simp only [X, Y, hNorm]
    exact hMoment
  · have hTerm (a : ι) : X a * M (Y a) - P (X a) * Y a =
        (-2 * e) * (v (.inl (0, a)) * v (.inl (3, a)) - v (.inl (1, a)) * v (.inl (2, a))) := by
      rw [(hVel a).1, (hVel a).2]
      dsimp only [X, Y]
      ring
    simp only [hTerm, ← Finset.mul_sum]
    change (∑ a, (v (.inl (0, a)) * v (.inl (3, a)) - v (.inl (1, a)) * v (.inl (2, a)))) = _ at hAng
    rw [hAng, map_mul, map_mul, map_neg, map_ofNat]
  · simp only [(hVel _).1, (hVel _).2, hNorm]
    exact hKin

end

end SaariVerification.NewtonianTrajectory
