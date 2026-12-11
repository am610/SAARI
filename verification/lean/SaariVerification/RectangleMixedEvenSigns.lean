import SaariVerification.RectangleMixedSeventh

namespace SaariVerification.NewtonianTrajectory

open MvPolynomial

/-- At an even order the two spatial reflections and time reversal
give independent sign changes of the three mixed velocity modes. -/
theorem rectangle_mixed_even_test_signs {K : Type*} [Field K] (a b d ρ : K) (n : ℕ) (hn : Even n)
    (B P Q B' P' Q' : K) (hB : B' = B ∨ B' = -B) (hP : P' = P ∨ P' = -P) (hQ : Q' = Q ∨ Q' = -Q) :
    eval (![B', ρ * B', P', Q'] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) =
      eval (![B, ρ * B, P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) := by
  let F := rectangleInertiaPolynomial a b d n
  let I (v c w z : K) := eval (![v, c, w, z] : Fin 4 → K) F
  have hT (v c w z : K) : I (-v) (-c) (-w) (-z) = I v c w z := by
    simpa only [I, F, hn.neg_one_pow, one_mul] using eval_rectangleInertiaPolynomial_timeReversal a b d v c w z n
  have hFlipP (v c w z : K) : I v c (-w) z = I v c w z := by
    have h₁ := (eval_rectangleInertiaPolynomial_reflections a b d v c w z n).1
    simpa only [I, F, neg_neg] using (hT (-v) (-c) w (-z)).trans h₁
  have hFlipQ (v c w z : K) : I v c w (-z) = I v c w z := by
    have h₁ := (eval_rectangleInertiaPolynomial_reflections a b d v c w z n).2
    simpa only [I, F, neg_neg] using (hT (-v) (-c) (-w) z).trans h₁
  have hFlipB (v c w z : K) : I (-v) (-c) w z = I v c w z := by
    have h₁ := (eval_rectangleInertiaPolynomial_reflections a b d v c (-w) z n).2
    simpa only [I, F, neg_neg] using h₁.trans (hFlipP v c w z)
  change I B' (ρ * B') P' Q' = I B (ρ * B) P Q
  rcases hB with rfl | rfl <;> rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
    simp only [mul_neg, hFlipB, hFlipP, hFlipQ]

end SaariVerification.NewtonianTrajectory
