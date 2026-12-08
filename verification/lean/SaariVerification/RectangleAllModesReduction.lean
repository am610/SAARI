import SaariVerification.RectangleAxisSwapParameter
import SaariVerification.RectangleCheckerboardExclusion
import SaariVerification.RectangleMixedExclusion
import SaariVerification.RectangleZeroPZeroBExclusion

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

/-- At a positive nonsquare rectangle, the already excluded cases reduce
the full inertia test to `P = 0` with `B` nonzero. -/
theorem rationalRectangle_false_of_nonzero_linear_zeroMode
    (hZeroMode : ∀ u : ℝ, 0 < u → u < 1 → u ^ 2 + 2 * u - 1 ≠ 0 → ∀ B C Q : ℂ, B ≠ 0 →
      (∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C, 0, Q] : Fin 4 → ℂ)
        (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0) → False)
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hne : t ^ 2 + 2 * t - 1 ≠ 0) (w : Fin 4 → ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval w
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  classical
  let B := w 0
  let C := w 1
  let P := w 2
  let Q := w 3
  have hw : (![B, C, P, Q] : Fin 4 → ℂ) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw] at hTests
  have hZeroP (u : ℝ) (hu : 0 < u) (hu₁ : u < 1) (hus : u ^ 2 + 2 * u - 1 ≠ 0)
      (b c z : ℂ) (h : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![b, c, 0, z] : Fin 4 → ℂ)
         (rationalRectangleInertiaPolynomial (u : ℂ) n) = 0) : False := by
    by_cases hb : b = 0
    · rw [hb] at h
      exact rationalRectangle_zeroP_zeroB_false u hu hu₁ c z h
    · exact hZeroMode u hu hu₁ hus b c z hb h
  by_cases hP : P = 0
  · rw [hP] at hTests
    exact hZeroP t ht ht₁ hne B C Q hTests
  by_cases hQ : Q = 0
  · rw [hQ] at hTests
    obtain ⟨u, hu, hu₁, hus, b, c, z, h⟩ := rationalRectangle_zeroQ_to_zeroP t ht ht₁ hne B C P 10 hTests
    exact hZeroP u hu hu₁ hus b c z h
  by_cases hB : B = 0
  · by_cases hC : C = 0
    · rw [hB, hC] at hTests
      exact rationalRectangle_checkerboard_false t ht ht₁ hne P Q hTests
    · obtain ⟨u, s, τ, hu, hu₁, hus, hs, hτ, h⟩ :=
        rationalRectangle_tests_axisExchange t ht ht₁ hne B C P Q 10 hTests
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      exact rationalRectangle_mixed_false u hu hu₁ hus _ _ _ _ (mul_ne_zero hτ' hC)
        (mul_ne_zero (mul_ne_zero hs' hτ') hQ) (mul_ne_zero (mul_ne_zero hs' hτ') hP) h
  · exact rationalRectangle_mixed_false t ht ht₁ hne B C P Q hB hP hQ hTests

end SaariVerification.NewtonianTrajectory.RectangleCertificate
