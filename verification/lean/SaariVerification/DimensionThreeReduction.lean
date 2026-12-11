import SaariVerification.RectangleAllModesReduction
import SaariVerification.SignedRegularLevelRectangle
import SaariVerification.FixedInertiaRegularLevelComponents

namespace SaariVerification.NewtonianTrajectory

/-- The real-level geometry and the remaining zero-mode exclusion imply
that a nonrigid constant-inertia orbit cannot have dimension three. -/
theorem dimension_three_false_of_regularLevel_and_zeroMode {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hMoment : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬ q.IsRigidRotation)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing)
    (hComponents : let L := regularNoncollinearShapeLevel (q.moment t₀) (q.potential t₀)
      ∀ p ∈ L, ∀ r ∈ L, ∃ e : Equiv.Perm (Fin 4),
        ∃ S ⊆ L, IsPreconnected S ∧ (p.1 ∘ e, p.2 ∘ e) ∈ S ∧ r ∈ S)
    (hZeroMode : ∀ u : ℝ, 0 < u → u < 1 → u ^ 2 + 2 * u - 1 ≠ 0 → ∀ B C Q : ℂ, B ≠ 0 →
      (∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C, 0, Q] : Fin 4 → ℂ)
        (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0) → False) : False := by
  obtain ⟨t, ht, ht₁, hne, w, hTests⟩ := q.rectangle_tests_of_regularLevel_transitive ho hc hcenter ht₀
    hMoment hNonrigid hDim hComponents
  exact RectangleCertificate.rationalRectangle_false_of_nonzero_linear_zeroMode hZeroMode t ht ht₁ hne w
    (fun n hn hn₁ => hTests n hn (hn₁.trans (by decide)))

/-- The dimension-three exclusion reduces to the last rectangle
velocity branch. The connected-level geometry is unconditional. -/
theorem dimension_three_false_of_zeroMode {times : Set ℝ}
    (q : NewtonianTrajectory (Fin 4) times) (ho : IsOpen times) (hc : IsPreconnected times)
    (hcenter : q.IsCentered) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hMoment : ∀ t ∈ times, q.moment t = q.moment t₀) (hNonrigid : ¬ q.IsRigidRotation)
    (hDim : 3 ≤ ringKrullDim q.DistanceCoordinateRing)
    (hZeroMode : ∀ u : ℝ, 0 < u → u < 1 → u ^ 2 + 2 * u - 1 ≠ 0 → ∀ B C Q : ℂ, B ≠ 0 →
      (∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C, 0, Q] : Fin 4 → ℂ)
        (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0) → False) : False := by
  obtain ⟨t, ht, ht₁, hne, w, hTests⟩ := q.rectangle_tests_of_regularLevel_profile_transitive ho hc hcenter ht₀
    hMoment hNonrigid hDim (by
      intro L p hp r hr
      exact regularNoncollinearShapeLevel_profile_transitive (q.moment_positive ht₀) (q.potential_positive ht₀) hp hr)
  exact RectangleCertificate.rationalRectangle_false_of_nonzero_linear_zeroMode hZeroMode t ht ht₁ hne w
    (fun n hn hn₁ => hTests n hn (hn₁.trans (by decide)))

end SaariVerification.NewtonianTrajectory
