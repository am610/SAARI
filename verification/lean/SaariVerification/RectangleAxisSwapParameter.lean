import SaariVerification.RectangleAxisSwap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SaariVerification.NewtonianTrajectory

/-- Axis exchange and similarity transport the inertia tests between
the two orders of the half sides of a positive nonsquare rectangle. -/
theorem rationalRectangle_tests_axisExchange (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hne : t ^ 2 + 2 * t - 1 ≠ 0) (B C P Q : ℂ) (N : ℕ)
    (hTests : ∀ n, 0 < n → n ≤ N → MvPolynomial.eval (![B, C, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    ∃ u s τ : ℝ, 0 < u ∧ u < 1 ∧ u ^ 2 + 2 * u - 1 ≠ 0 ∧ 0 < s ∧ 0 < τ ∧
      ∀ n, 0 < n → n ≤ N → MvPolynomial.eval
        (![(τ : ℂ) * C, (τ : ℂ) * B, (s : ℂ) * (τ : ℂ) * Q, (s : ℂ) * (τ : ℂ) * P] : Fin 4 → ℂ)
          (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0 := by
  let u := (1 - t) / (1 + t)
  let s := 2 / (1 + t) ^ 2
  let τ := Real.sqrt (s⁻¹ ^ 3)
  have hPos : 0 < (1 + t) := by positivity
  have hu : 0 < u := div_pos (sub_pos.mpr ht₁) hPos
  have hu₁ : u < 1 := (div_lt_one hPos).mpr (by linarith only [ht])
  have hs : 0 < s := by dsimp only [s]; positivity
  have hA : s * (2 * t) = 1 - u ^ 2 := by dsimp only [s, u]; field_simp; ring
  have hB : s * (1 - t ^ 2) = 2 * u := by dsimp only [s, u]; field_simp; ring
  have hD : s * (1 + t ^ 2) = 1 + u ^ 2 := by dsimp only [s, u]; field_simp; ring
  have huNe : u ^ 2 + 2 * u - 1 ≠ 0 := by
    intro he
    have hPair : s * (2 * t) = s * (1 - t ^ 2) := by rw [hA, hB]; linarith only [he]
    have hEq := mul_left_cancel₀ hs.ne' hPair
    exact hne (by linarith only [hEq])
  have hτ : (τ : ℂ) ^ 2 = (s : ℂ)⁻¹ ^ 3 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ s⁻¹ ^ 3 by positivity)
  have hA' : (s : ℂ) * (2 * (t : ℂ)) = 1 - (u : ℂ) ^ 2 := by exact_mod_cast hA
  have hB' : (s : ℂ) * (1 - (t : ℂ) ^ 2) = 2 * (u : ℂ) := by exact_mod_cast hB
  have hD' : (s : ℂ) * (1 + (t : ℂ) ^ 2) = 1 + (u : ℂ) ^ 2 := by exact_mod_cast hD
  refine ⟨u, s, τ, hu, hu₁, huNe, hs, Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro n hn hnN
  have hSwap := eval_rectangleInertiaPolynomial_swap (1 - (t : ℂ) ^ 2) (2 * (t : ℂ)) (1 + (t : ℂ) ^ 2) B C P Q n
  rw [← rationalRectangleInertiaPolynomial, hTests n hn hnN] at hSwap
  have hSimilar := eval_rectangleInertiaPolynomial_similarity (2 * (t : ℂ)) (1 - (t : ℂ) ^ 2)
    (1 + (t : ℂ) ^ 2) (s : ℂ) (τ : ℂ) (Complex.ofReal_ne_zero.mpr hs.ne') hτ (![C, B, Q, P]) n
  rw [hA', hB', hD', hSwap, mul_zero] at hSimilar
  simpa [rectangleSimilarVelocity, rationalRectangleInertiaPolynomial] using hSimilar

/-- On a positive nonsquare geometry, axis exchange takes the `Q = 0`
case to the `P = 0` case. -/
theorem rationalRectangle_zeroQ_to_zeroP (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hne : t ^ 2 + 2 * t - 1 ≠ 0) (B C P : ℂ) (N : ℕ)
    (hTests : ∀ n, 0 < n → n ≤ N → MvPolynomial.eval (![B, C, P, 0] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u ^ 2 + 2 * u - 1 ≠ 0 ∧
      ∃ B' C' Q' : ℂ, ∀ n, 0 < n → n ≤ N → MvPolynomial.eval (![B', C', 0, Q'] : Fin 4 → ℂ)
        (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0 := by
  obtain ⟨u, s, τ, hu, hu₁, huNe, _, _, h⟩ := rationalRectangle_tests_axisExchange t ht ht₁ hne B C P 0 N hTests
  exact ⟨u, hu, hu₁, huNe, (τ : ℂ) * C, (τ : ℂ) * B, (s : ℂ) * (τ : ℂ) * P, by simpa only [mul_zero] using h⟩

end SaariVerification.NewtonianTrajectory
