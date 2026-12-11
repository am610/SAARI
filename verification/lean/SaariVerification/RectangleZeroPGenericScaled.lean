import SaariVerification.RectangleZeroPGenericElimination
import SaariVerification.RectangleZeroPRatioEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState RectangleCoefficientScalars

noncomputable section

/-- Multiplying the rescaled time by a square root of the Cramer
denominator clears the generic squared velocities in the recurrence. -/
def zeroPGenericScaledQSquare : RectangleVelocityRatioRing :=
  C zeroPRatioScaledPotential * zeroPGenericDenominator -
    (C (2 * X : ℤ[X]) ^ 2 + C (1 - X ^ 2 : ℤ[X]) ^ 2 * X ^ 2) * zeroPGenericNumerator

abbrev GenericZeroPRing := TwoSquareRing zeroPGenericNumerator zeroPGenericScaledQSquare

def zeroPGenericScaledRemainder (n : ℕ) : GenericZeroPRing :=
  let E : RectangleVelocityRatioRing →+* GenericZeroPRing := twoSquareEmbed _ _
  let A : RectangleParameterRing →+* GenericZeroPRing := E.comp C
  let a := A (1 - X ^ 2)
  let b := A (2 * X)
  let D := A denominator
  let vB := SquareExtension.C SquareExtension.root
  let vQ := SquareExtension.root
  let c := scalarsWithForce (integerClearedScalars.map A) (D ^ 2 * E zeroPGenericDenominator)
  (computeClearedTable D (rectangleInitialPosition a b)
    (rectangleInitialVelocity a b vB (E X * vB) 0 vQ) c n).toState.clearedInertiaCoefficient D n

def zeroPGenericScaledEvenRemainder (n : ℕ) : RectangleVelocityRatioRing :=
  (zeroPGenericScaledRemainder n).constant.constant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
/-- The scaled generic remainders vanish at every physical solution,
including when the Cramer numerator is zero. -/
theorem zeroPGenericScaledRemainder_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ)
    (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) (n : ℕ) (hn : 0 < n) (hn₁ : n ≤ 10) :
    let u := (t : ℂ)
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    (zeroPGenericScaledEvenRemainder n).eval₂ e (C₀ / B) = 0 := by
  intro u e
  let D := e denominator
  let r := C₀ / B
  let f := eval₂RingHom e r
  let δ := f zeroPGenericDenominator
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq δ (by decide : 0 < 2)
  let τ := D * σ
  have hτ : τ ^ 2 = D ^ 2 * δ := by dsimp only [τ]; rw [mul_pow, hσ]
  have hX : e X = u := eval₂_X _ _
  have hDen : δ = 16 * u * zeroPRatioQuadratic.eval₂ e r := by
    simp only [δ, f, zeroPGenericDenominator, coe_eval₂RingHom, eval₂_C, eval₂_mul, eval₂_ofNat, map_mul, map_ofNat, hX]
  have hNum : f zeroPGenericNumerator = D ^ 2 * ((u + 1) ^ 2 * (u ^ 2 + 1) *
      e (polynomialOfCoefficients pZeroCriticalParameterCoefficients)) := by
    simp only [f, zeroPGenericNumerator, coe_eval₂RingHom, eval₂_C, map_mul, map_pow, map_add, map_one, hX, D]
    ring
  have hCramer := zeroPRatioQuadratic_cramer t ht ht₁ B C₀ Q hB
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  change 16 * u * zeroPRatioQuadratic.eval₂ e r * B ^ 2 =
    (u + 1) ^ 2 * (u ^ 2 + 1) * e (polynomialOfCoefficients pZeroCriticalParameterCoefficients) at hCramer
  have hBSquare : f zeroPGenericNumerator = (τ * B) ^ 2 := by
    rw [hNum, ← hCramer, ← hDen, mul_pow, hτ]
    ring
  have hQ := zeroPRatioQSquare_specialize t ht ht₁ B C₀ Q hB
    (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  change zeroPRatioQSquare.eval₂ f ((D * B) ^ 2) = (D * Q) ^ 2 at hQ
  rw [zeroPRatioQSquare_eval_over] at hQ
  have hQSquare : f zeroPGenericScaledQSquare = (τ * Q) ^ 2 := by
    let A := e (1 - X ^ 2)
    let b := e (2 * X)
    have hQrep : f zeroPGenericScaledQSquare =
        e zeroPRatioScaledPotential * δ - (b ^ 2 + A ^ 2 * r ^ 2) * f zeroPGenericNumerator := by
      simp only [zeroPGenericScaledQSquare, map_sub, map_mul, map_add, map_pow, f, A, b, δ,
        coe_eval₂RingHom, eval₂_C, eval₂_X]
    rw [hQrep, hBSquare, mul_pow, hτ, mul_pow, hτ]
    linear_combination δ * hQ
  change f (zeroPGenericScaledRemainder n).constant.constant = 0
  apply twoSquare_constant_zero_of_four_evaluations f
    (p := zeroPGenericNumerator) (q := zeroPGenericScaledQSquare)
    (τ * B) (τ * Q) hBSquare.symm hQSquare.symm (zeroPGenericScaledRemainder n)
  intro v w hv hw hvSq hwSq g₁
  let g := SquareExtension.lift g₁ w (show w ^ 2 = g₁ (SquareExtension.C zeroPGenericScaledQSquare)
    by simpa [g₁] using hwSq)
  change g (zeroPGenericScaledRemainder n) = 0
  obtain ⟨B', hB', hv'⟩ : ∃ B', (B' = B ∨ B' = -B) ∧ v = τ * B' := by
    rcases hv with h | h
    · exact ⟨B, Or.inl rfl, h⟩
    · exact ⟨-B, Or.inr rfl, by simpa only [mul_neg] using h⟩
  obtain ⟨Q', hQ', hw'⟩ : ∃ Q', (Q' = Q ∨ Q' = -Q) ∧ w = τ * Q' := by
    rcases hw with h | h
    · exact ⟨Q, Or.inl rfl, h⟩
    · exact ⟨-Q, Or.inr rfl, by simpa only [mul_neg] using h⟩
  let E : RectangleVelocityRatioRing →+* GenericZeroPRing := twoSquareEmbed _ _
  let A : RectangleParameterRing →+* GenericZeroPRing := E.comp C
  let a := 1 - u ^ 2
  let b := 2 * u
  let d := 1 + u ^ 2
  let x := rectangleInitialPosition a b
  let W (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j)
  let v₀ := rectangleInitialVelocity a b B' (r * B') 0 Q'
  have hRatio : r * B = C₀ := div_mul_cancel₀ C₀ hB
  have hE (p : RectangleVelocityRatioRing) : g (E p) = f p := by
    change g (SquareExtension.C (SquareExtension.C p)) = f p
    dsimp only [g, g₁]
    rw [SquareExtension.lift_C, SquareExtension.lift_C]
  have hMap (p : RectangleParameterRing) : g (A p) = e p := by
    change g (E (C p)) = e p
    rw [hE]
    exact eval₂_C _ _
  have ha : g (A (1 - X ^ 2)) = a := by rw [hMap]; simp [e, a]
  have hb : g (A (2 * X)) = b := by rw [hMap]; simp [e, b, eval₂_mul]
  have hPosition : (fun j i => g (rectangleInitialPosition (A (1 - X ^ 2)) (A (2 * X)) j i)) = x := by
    rw [rectangleInitialPosition_map, ha, hb]
  have hRB : g (SquareExtension.C SquareExtension.root) = τ * B' := by
    simp only [g, g₁, SquareExtension.lift_C, SquareExtension.lift_root, hv']
  have hRQ : g SquareExtension.root = τ * Q' := by simp only [g, SquareExtension.lift_root, hw']
  have hR : f X = r := eval₂_X _ _
  have hVelocity : (fun j i => g (rectangleInitialVelocity (A (1 - X ^ 2)) (A (2 * X))
      (SquareExtension.C SquareExtension.root) (E X * SquareExtension.C SquareExtension.root)
      0 SquareExtension.root j i)) = fun j i => τ * v₀ j i := by
    rw [rectangleInitialVelocity_map, ha, hb, map_mul, hE, hR, hRB, map_zero, hRQ]
    funext j i
    fin_cases j <;> simp [rectangleInitialVelocity, v₀, mul_add] <;> ring
  have hScalars : (integerClearedScalars.map A).map g = integerClearedScalars.map e := by
    change integerClearedScalars.map (g.comp A) = _
    rw [show g.comp A = e from RingHom.ext hMap]
  have hTest₀ : MvPolynomial.eval (![B', r * B', 0, Q'] : Fin 4 → ℂ) (rectangleInertiaPolynomial a b d n) = 0 := by
    have hBase : MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ) (rectangleInertiaPolynomial a b d n) = 0 :=
      hTests n hn hn₁
    obtain ⟨h₁, h₂, h₃⟩ := rectangle_zeroP_test_signs a b d B C₀ Q n hBase
    rcases hB' with rfl | rfl <;> rcases hQ' with rfl | rfl
    · simpa only [hRatio] using hBase
    · simpa only [hRatio] using h₂
    · simpa only [mul_neg, hRatio] using h₁
    · simpa only [mul_neg, hRatio] using h₃
  rw [eval_rectangleInertiaPolynomial] at hTest₀
  change (compute x v₀ (ofDistances W) n).inertiaCoefficient n = 0 at hTest₀
  have hForce : g (A denominator ^ 2 * E zeroPGenericDenominator) = τ ^ 2 := by
    rw [map_mul, map_pow, hMap, hE, hτ]
  rw [zeroPGenericScaledRemainder, clearedTableInertia_map]
  dsimp only [A, E] at hPosition hVelocity hMap hScalars hForce
  simp only [scalarsWithForce_map, hPosition, hVelocity, hMap, hScalars, hForce]
  rw [specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u
    (denominator_ne_zero_of_physical t ht ht₁) n hn₁, inertiaCoefficient_compute_timeScale]
  change D ^ (5 * (n - 1)) * (τ ^ n * (compute x v₀ (ofDistances W) n).inertiaCoefficient n) = 0
  rw [hTest₀, mul_zero, mul_zero]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
