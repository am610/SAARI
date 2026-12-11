import SaariVerification.RectangleCertificateCoefficientRing
import SaariVerification.RectangleCheckerboardParameter
import SaariVerification.RectangleSquaredVelocityAlgebra

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

noncomputable section

abbrev CheckerboardCoefficientRing :=
  SquareExtension (SquareExtension ℤ[X] checkerboardScaledPSquare) (SquareExtension.C checkerboardScaledQSquare)

/-- Include the integer parameter polynomial in the algebra with the
two known squared velocities. -/
def checkerboardEmbed : ℤ[X] →+* CheckerboardCoefficientRing := SquareExtension.C.comp SquareExtension.C

/-- Compute the scaled checkerboard inertia coefficient with integer
parameters and the two quadratic velocity relations. -/
def integerCheckerboardRemainder (n : ℕ) : CheckerboardCoefficientRing :=
  let B := checkerboardEmbed
  let x := rectangleInitialPosition (B (1 - X ^ 2)) (B (2 * X))
  let v := rectangleInitialVelocity (B (1 - X ^ 2)) (B (2 * X)) 0 0
    (SquareExtension.C SquareExtension.root) SquareExtension.root
  let D := B denominator
  let c := scalarsWithForce (integerClearedScalars.map B) (B checkerboardVelocityDenominator ^ 2)
  (computeClearedTable D x v c n).toState.clearedInertiaCoefficient D n

set_option maxHeartbeats 4600000 in
/-- A physical rectangle solution annihilates the corresponding
integer checkerboard recurrence under the root evaluation. -/
theorem integerCheckerboardRemainder_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) (P Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    ∃ g : CheckerboardCoefficientRing →+* ℂ,
      g.comp checkerboardEmbed = eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) ∧
      ∀ n, 0 < n → n ≤ 10 → g (integerCheckerboardRemainder n) = 0 := by
  let u := (t : ℂ)
  let ev := eval₂RingHom (Int.castRingHom ℂ) u
  let τ := ev checkerboardVelocityDenominator
  have h₂₄ (n : ℕ) (hn : n = 2 ∨ n = 4) := hTests n (by omega) (by omega)
  obtain ⟨_, hP, hQ⟩ := rationalRectangle_checkerboard_scaledSquares t ht ht₁ hSquare P Q h₂₄
  let g₁ := SquareExtension.lift ev (τ * P) hP
  let g := SquareExtension.lift g₁ (τ * Q)
    (show (τ * Q) ^ 2 = g₁ (SquareExtension.C checkerboardScaledQSquare) by simpa [g₁] using hQ)
  have hComp : g.comp checkerboardEmbed = ev := by
    apply RingHom.ext
    intro p
    simp [g, g₁, checkerboardEmbed]
  refine ⟨g, hComp, ?_⟩
  intro n hn hn₁
  let a := 1 - u ^ 2
  let b := 2 * u
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b 0 0 P Q
  let v' := rectangleInitialVelocity a b 0 0 (τ * P) (τ * Q)
  let r (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * (1 + u ^ 2)) (i, j)
  let D := ev denominator
  have hMap (p : ℤ[X]) : g (checkerboardEmbed p) = ev p := DFunLike.congr_fun hComp p
  have hEvalX : ev X = u := eval₂_X _ _
  have hA : ev (1 - X ^ 2) = a := by simp [ev, a]
  have hB : ev (2 * X) = b := by simp [ev, b, eval₂_mul]
  have hTwo : ev (2 : ℤ[X]) = 2 := by exact map_ofNat ev 2
  have hX : (fun j i => g (rectangleInitialPosition (checkerboardEmbed (1 - X ^ 2))
      (checkerboardEmbed (2 * X)) j i)) = x := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [rectangleInitialPosition, rectangleX, rectangleY, x, hMap, hA, hB, hEvalX, hTwo, a, b]
  have hV : (fun j i => g (rectangleInitialVelocity (checkerboardEmbed (1 - X ^ 2))
      (checkerboardEmbed (2 * X)) 0 0 (SquareExtension.C SquareExtension.root) SquareExtension.root j i)) = v' := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign, v', hMap, hA, hB, g, g₁]
  have hc : (integerClearedScalars.map checkerboardEmbed).map g = integerClearedScalars.map ev := by
    cases integerClearedScalars
    simp only [RectangleCoefficientScalars.map, hMap]
  have hVScale : v' = fun j i => τ * v j i := by
    funext j i
    fin_cases j <;> simp [v, v', rectangleInitialVelocity, mul_assoc]
  have hR : (compute x v (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n = 0 := by
    have he := hTests n hn hn₁
    rw [rationalRectangleInertiaPolynomial, eval_rectangleInertiaPolynomial] at he
    exact he
  rw [integerCheckerboardRemainder, computeClearedTable_toState, clearedInertiaCoefficient_map,
    computeCleared_map, hMap, hX, hV, scalarsWithForce_map, hc, map_pow, hMap, ← computeClearedTable_toState]
  rw [specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u
    (denominator_ne_zero_of_physical t ht ht₁) n hn₁, hVScale, inertiaCoefficient_compute_timeScale]
  change D ^ (5 * (n - 1)) * (τ ^ n * (compute x v (RectangleCoefficientScalars.ofDistances r) n).inertiaCoefficient n) = 0
  rw [hR, mul_zero, mul_zero]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
