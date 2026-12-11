import SaariVerification.RectangleMixedPolynomialRecurrence
import SaariVerification.RectangleThreeSquareLift
import SaariVerification.RectangleMixedEvenSigns

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState RectangleCoefficientScalars RectangleCertificates

noncomputable section

private theorem scalarsWithForce_twice {R : Type*} [CommRing R] (c : RectangleCoefficientScalars R) (τ β : R) :
    scalarsWithForce (scalarsWithForce c (τ ^ 2)) (β ^ 2) = scalarsWithForce c ((β * τ) ^ 2) := by
  cases c
  simp only [scalarsWithForce, mul_pow, mul_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
private theorem mixedRemainder_atLift_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ P Q : ℂ)
    (hRatio : let u := (t : ℂ); C₀ = (-(1 - u ^ 2) ^ 3 / (2 * u) ^ 3) * B)
    (n : ℕ) (hn₁ : n ≤ 10) (hTest : MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    let τ := e mixedVelocityDenominator
    ∀ (hSqB : (τ * B) ^ 2 = e mixedScaledBSquare) (hSqP : (τ * P) ^ 2 = e mixedScaledPSquare)
      (hSqQ : (τ * Q) ^ 2 = e mixedScaledQSquare),
      threeSquareLift e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ (integerMixedRemainder n) = 0 := by
  intro e τ hSqB hSqP hSqQ
  let u := (t : ℂ)
  let a := 1 - u ^ 2
  let b := 2 * u
  let β := b ^ 3
  let T := β * τ
  let g := threeSquareLift e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ
  let W (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * (1 + u ^ 2)) (i, j)
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b B C₀ P Q
  let D := e denominator
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hRC : β * C₀ = -a ^ 3 * B := by
    change C₀ = (-a ^ 3 / β) * B at hRatio
    rw [hRatio, ← mul_assoc, mul_comm β, div_mul_cancel₀ _ (pow_ne_zero 3 hb)]
  have hV : rectangleInitialVelocity a b (β * (τ * B)) (-a ^ 3 * (τ * B)) (β * (τ * P)) (β * (τ * Q)) =
      fun j i => T * v j i := by
    have he : -a ^ 3 * (τ * B) = T * C₀ := by dsimp only [T]; linear_combination -τ * hRC
    rw [he]
    funext j i
    fin_cases j <;> simp [rectangleInitialVelocity, v, T, mul_add, mul_assoc]
  have hX₀ : e (1 - X ^ 2) = a := by simp [e, a, u]
  have hX₁ : e (2 * X) = b := by simp [e, b, u, eval₂_mul]
  have hReplay := threeSquareRecurrence_lift e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ
    mixedVelocityDenominator denominator (1 - X ^ 2) (2 * X) integerClearedScalars n
  change g (integerMixedRemainder n) = 0
  rw [integerMixedRemainder, integerThreeSquareRemainder, hReplay, hX₀, hX₁]
  change (computeClearedTable D x (rectangleInitialVelocity a b (β * (τ * B)) (-a ^ 3 * (τ * B)) (β * (τ * P)) (β * (τ * Q)))
    (scalarsWithForce (scalarsWithForce (integerClearedScalars.map e) (τ ^ 2)) (β ^ 2)) n).toState.clearedInertiaCoefficient D n = 0
  rw [hV, scalarsWithForce_twice,
    specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u (denominator_ne_zero_of_physical t ht ht₁) n hn₁,
    inertiaCoefficient_compute_timeScale]
  have h0 := hTest
  rw [rationalRectangleInertiaPolynomial, eval_rectangleInertiaPolynomial] at h0
  change (compute x v (ofDistances W) n).inertiaCoefficient n = 0 at h0
  change D ^ (5 * (n - 1)) * (T ^ n * (compute x v (ofDistances W) n).inertiaCoefficient n) = 0
  rw [h0, mul_zero, mul_zero]

/-- The physical mixed constraints annihilate the full recurrence under
the evaluation specified by the actual velocity roots. -/
theorem integerMixedRemainder_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e (polynomialOfCoefficients mixedSingularLeftCoefficients) ≠ 0 ∧
      ∃ g : MixedCoefficientRing →+* ℂ, g.comp mixedEmbed = e ∧
        ∀ n, 0 < n → n ≤ 10 → g (integerMixedRemainder n) = 0 := by
  intro e
  let τ := e mixedVelocityDenominator
  obtain ⟨hD, _, hRatio, hSqB, hSqP, hSqQ⟩ := rationalRectangle_mixed_scaledSquares t ht ht₁ B C₀ P Q hB hP hQ
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  let g := threeSquareLift e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ
  refine ⟨hD, g, RingHom.ext (threeSquareLift_embed e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ), ?_⟩
  intro n hn hn₁
  exact mixedRemainder_atLift_vanishes t ht ht₁ B C₀ P Q hRatio n hn₁ (hTests n hn hn₁) hSqB hSqP hSqQ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- At even order the actual mixed solution annihilates the constant
polynomial coefficient, by averaging the eight velocity signs. -/
theorem integerMixedRemainder_constant_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) (n : ℕ) (hPos : 0 < n) (hSmall : n ≤ 10) (hn : Even n) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e (integerMixedRemainder n).constant.constant.constant = 0 := by
  intro e
  let τ := e mixedVelocityDenominator
  let u := (t : ℂ)
  let ρ := -(1 - u ^ 2) ^ 3 / (2 * u) ^ 3
  obtain ⟨_, _, hRatio, hSqB, hSqP, hSqQ⟩ := rationalRectangle_mixed_scaledSquares t ht ht₁ B C₀ P Q hB hP hQ
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  apply threeSquare_constant_zero_of_eight_evaluations e (τ * B) (τ * P) (τ * Q) hSqB hSqP hSqQ
  intro x y z hx hy hz hX hY hZ
  have hSigned (v w : ℂ) (h : w = τ * v ∨ w = -(τ * v)) : ∃ v', (v' = v ∨ v' = -v) ∧ w = τ * v' := by
    rcases h with h | h
    · exact ⟨v, Or.inl rfl, h⟩
    · exact ⟨-v, Or.inr rfl, by simpa only [mul_neg] using h⟩
  obtain ⟨B', hStyleB, rfl⟩ := hSigned B x hx
  obtain ⟨P', hStyleP, rfl⟩ := hSigned P y hy
  obtain ⟨Q', hStyleQ, rfl⟩ := hSigned Q z hz
  apply mixedRemainder_atLift_vanishes t ht ht₁ B' (ρ * B') P' Q' rfl n hSmall _ hX hY hZ
  have h := rectangle_mixed_even_test_signs (1 - u ^ 2) (2 * u) (1 + u ^ 2) ρ n hn B P Q B' P' Q'
    hStyleB hStyleP hStyleQ
  change C₀ = ρ * B at hRatio
  rw [← hRatio] at h
  exact h.trans (hTests n hPos hSmall)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
