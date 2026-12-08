import SaariVerification.ReducedShapeRealPoint
import SaariVerification.ReducedRectangleSymbolicInertia

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.phaseIdeal.IsPrime]

set_option maxHeartbeats 2500000 in
/-- A nonsquare rectangle in the positive signed-distance closure at
the orbit's inertia supplies a common complex zero of the rational
rectangle inertia polynomials through order 59. -/
theorem signedDistance_rectangle_polynomial_tests
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {t₀ : ℝ} (ht₀ : t₀ ∈ times) (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hMoment : inertia (rectangleX a) (rectangleY b) = q.moment t₀)
    (ev : q.SignedDistanceCoordinateRing →ₐ[ℂ] ℂ)
    (he : ∀ e : Fin 4 × Fin 4, ev (q.signedCoordinate e) =
      (newtonDistance (rectangleX a) (rectangleY b) e.1 e.2 : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 := by
  have hEdge : (0 : Fin 4) ≠ 1 := by decide
  have hx : (∑ k, rectangleX a k) = 0 := by simp [rectangleX, Fin.sum_univ_four]
  have hy : (∑ k, rectangleY b k) = 0 := by simp [rectangleY, Fin.sum_univ_four]
  have hFrame : rectangleX a 0 - rectangleX a 1 = newtonDistance (rectangleX a) (rectangleY b) 0 1 := by
    rw [rectangle_cartesian_distances ha hb (0, 1)]
    simp [rectangleX, rectangleReciprocal]
    ring
  obtain ⟨ev', σ, hσ, hX, hY, hW⟩ := q.signedDistance_realShape_point_extends hEdge hcenter hI
    (rectangleX a) (rectangleY b) hx hy hFrame rfl hMoment (rectangle_cartesian_distinct ha hb) ev he
  exact q.reducedShape_rationalRectangle_polynomial_tests_of_orientation ho hc hcenter hEdge ht₀ hI
    ev' a b σ ha hb hab hσ hX hY hW

end

end SaariVerification.NewtonianTrajectory
