import SaariVerification.RectangleZeroPRatioRecurrence
import SaariVerification.RectangleInitialDataMap
import SaariVerification.RectangleClearedTableMap

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
/-- A physical zero-mode solution annihilates the constant component of
the denominator-cleared recurrence in the ratio and squared-mode chart. -/
theorem zeroPRatioEvenRemainder_vanishes (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) (n : ℕ) (hn : 0 < n) (hn₁ : n ≤ 10) :
    let u := (t : ℂ)
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    let D := e denominator
    let r := C₀ / B
    let f := eval₂RingHom (eval₂RingHom e r) ((D * B) ^ 2)
    f (zeroPRatioEvenRemainder n) = 0 := by
  intro u e D r f
  have hQSquare : f zeroPRatioQSquare = (D * Q) ^ 2 :=
    zeroPRatioQSquare_specialize t ht ht₁ B C₀ Q hB (fun n hn hn₇ => hTests n hn (hn₇.trans (by decide)))
  have hBSquare : f X = (D * B) ^ 2 := eval₂_X _ _
  have hGeom (p : RectangleParameterRing) : f (zeroPRatioGeometry p) = e p := by
    simp [f, zeroPRatioGeometry]
  have hR : f zeroPRatioVariable = r := by simp [f, zeroPRatioVariable]
  let a := 1 - u ^ 2
  let b := 2 * u
  let d := 1 + u ^ 2
  let x := rectangleInitialPosition a b
  let W (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j)
  have hRatio : r * B = C₀ := div_mul_cancel₀ C₀ hB
  change f (zeroPRatioRemainder n).constant.constant = 0
  apply twoSquare_constant_zero_of_four_evaluations f
    (p := (X : RectangleSquaredLinearRing)) (q := zeroPRatioQSquare)
    (D * B) (D * Q) hBSquare.symm hQSquare.symm (zeroPRatioRemainder n)
  intro v w hv hw hvSq hwSq g₁
  let g := SquareExtension.lift g₁ w (show w ^ 2 = g₁ (SquareExtension.C zeroPRatioQSquare) by simpa [g₁] using hwSq)
  change g (zeroPRatioRemainder n) = 0
  obtain ⟨B', hB', hv'⟩ : ∃ B', (B' = B ∨ B' = -B) ∧ v = D * B' := by
    rcases hv with h | h
    · exact ⟨B, Or.inl rfl, h⟩
    · exact ⟨-B, Or.inr rfl, by simpa only [mul_neg] using h⟩
  obtain ⟨Q', hQ', hw'⟩ : ∃ Q', (Q' = Q ∨ Q' = -Q) ∧ w = D * Q' := by
    rcases hw with h | h
    · exact ⟨Q, Or.inl rfl, h⟩
    · exact ⟨-Q, Or.inr rfl, by simpa only [mul_neg] using h⟩
  let E : RectangleSquaredLinearRing →+* ZeroPRatioCoefficientRing := twoSquareEmbed _ _
  let A := E.comp zeroPRatioGeometry
  have hE (p : RectangleSquaredLinearRing) : g (E p) = f p := by
    change g (SquareExtension.C (SquareExtension.C p)) = f p
    dsimp only [g, g₁]
    rw [SquareExtension.lift_C, SquareExtension.lift_C]
  have hMap (p : RectangleParameterRing) : g (A p) = e p := (hE (zeroPRatioGeometry p)).trans (hGeom p)
  have hA : g (A (1 - X ^ 2)) = a := by rw [hMap]; simp [e, a]
  have hB₁ : g (A (2 * X)) = b := by rw [hMap]; simp [e, b, eval₂_mul]
  have hU' : (fun j i => g (rectangleInitialPosition (A (1 - X ^ 2)) (A (2 * X)) j i)) = x := by
    rw [rectangleInitialPosition_map, hA, hB₁]
  have hRB : g (SquareExtension.C SquareExtension.root) = D * B' := by
    simp only [g, g₁, SquareExtension.lift_C, SquareExtension.lift_root, hv']
  have hRQ : g SquareExtension.root = D * Q' := by simp only [g, SquareExtension.lift_root, hw']
  let v₀ := rectangleInitialVelocity a b B' (r * B') 0 Q'
  have hV' : (fun j i => g (rectangleInitialVelocity (A (1 - X ^ 2)) (A (2 * X))
      (SquareExtension.C SquareExtension.root) (E zeroPRatioVariable * SquareExtension.C SquareExtension.root)
      0 SquareExtension.root j i)) = fun j i => D * v₀ j i := by
    rw [rectangleInitialVelocity_map, hA, hB₁, map_mul, hE, hR, hRB, hRQ, map_zero]
    funext j i
    fin_cases j <;> simp [rectangleInitialVelocity, v₀, mul_add] <;> ring
  have hC : (integerClearedScalars.map A).map g = integerClearedScalars.map e := by
    have he : g.comp A = e := RingHom.ext hMap
    change integerClearedScalars.map (g.comp A) = _
    rw [he]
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
  rw [zeroPRatioRemainder, clearedTableInertia_map]
  dsimp only [A, E] at hU' hV' hMap hC
  simp only [scalarsWithForce_map, hU', hV', hMap, hC, map_pow]
  rw [specialize_integerClearedInertiaWithForce (Int.castRingHom ℂ) u (denominator_ne_zero_of_physical t ht ht₁) n hn₁,
    inertiaCoefficient_compute_timeScale]
  change D ^ (5 * (n - 1)) * (D ^ n * (compute x v₀ (ofDistances W) n).inertiaCoefficient n) = 0
  rw [hTest₀, mul_zero, mul_zero]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
