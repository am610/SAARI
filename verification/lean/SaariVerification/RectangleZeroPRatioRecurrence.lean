import SaariVerification.RectangleZeroModeEvenProjection
import SaariVerification.RectangleRationalInertiaRows

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

noncomputable section

abbrev RectangleParameterRing := ℤ[X]
abbrev RectangleVelocityRatioRing := RectangleParameterRing[X]
abbrev RectangleSquaredLinearRing := RectangleVelocityRatioRing[X]

/-- Embed the geometric parameter before adjoining the ratio and squared mode. -/
def zeroPRatioGeometry : RectangleParameterRing →+* RectangleSquaredLinearRing := C.comp C

def zeroPRatioVariable : RectangleSquaredLinearRing := C (X : RectangleVelocityRatioRing)

private def horizontalLength : RectangleParameterRing := 2 * (1 - X ^ 2)
private def verticalLength : RectangleParameterRing := 2 * (2 * X)
private def diagonalLength : RectangleParameterRing := 2 * (1 + X ^ 2)

/-- The order-two contribution independent of velocity after scaling time
by the recurrence denominator. -/
def zeroPRatioScaledPotential : RectangleParameterRing :=
  (Nat.factorial 11 / 2 : ℕ) * horizontalLength * verticalLength * diagonalLength *
    ((Nat.factorial 11 : RectangleParameterRing) *
      (verticalLength * diagonalLength + horizontalLength * diagonalLength + horizontalLength * verticalLength))

def zeroPRatioQSquare : RectangleSquaredLinearRing :=
  let a := zeroPRatioGeometry (1 - X ^ 2)
  let b := zeroPRatioGeometry (2 * X)
  zeroPRatioGeometry zeroPRatioScaledPotential - (b ^ 2 + a ^ 2 * zeroPRatioVariable ^ 2) * X

theorem zeroPRatioQSquare_eval_over {R : Type*} [CommRing R] (e : RectangleParameterRing →+* R) (r x : R) :
    eval₂ (eval₂RingHom e r) x zeroPRatioQSquare =
      e zeroPRatioScaledPotential - ((e (2 * X)) ^ 2 + (e (1 - X ^ 2)) ^ 2 * r ^ 2) * x := by
  change eval₂ (eval₂RingHom e r) x
    (C (C zeroPRatioScaledPotential) - ((C (C (2 * X))) ^ 2 + (C (C (1 - X ^ 2))) ^ 2 * (C X) ^ 2) * X) = _
  simp only [eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom]

theorem zeroPRatioQSquare_eval (e : RectangleParameterRing →+* ℂ) (r x : ℂ) :
    eval₂ (eval₂RingHom e r) x zeroPRatioQSquare =
      e zeroPRatioScaledPotential - ((e (2 * X)) ^ 2 + (e (1 - X ^ 2)) ^ 2 * r ^ 2) * x :=
  zeroPRatioQSquare_eval_over e r x

end

def zeroPRatioQSquareAt {R : Type*} [CommRing R] (u r x : R) : R :=
  let a := 1 - u ^ 2
  let b := 2 * u
  let h := 2 * a
  let k := 2 * b
  let g := 2 * (1 + u ^ 2)
  (Nat.factorial 11 / 2 : ℕ) * h * k * g * ((Nat.factorial 11 : R) * (k * g + h * g + h * k)) -
    (b ^ 2 + a ^ 2 * r ^ 2) * x

noncomputable section

theorem zeroPRatioQSquareAt_eq {R : Type*} [CommRing R] (u r x : R) :
    let e := eval₂RingHom (Int.castRingHom R) u
    let f := eval₂RingHom (eval₂RingHom e r) x
    f zeroPRatioQSquare = zeroPRatioQSquareAt u r x := by
  intro e f
  change zeroPRatioQSquare.eval₂ (eval₂RingHom e r) x = _
  rw [zeroPRatioQSquare_eval_over]
  simp [e, zeroPRatioQSquareAt, zeroPRatioScaledPotential, horizontalLength, verticalLength, diagonalLength, eval₂_mul]

abbrev ZeroPRatioCoefficientRing := TwoSquareRing (X : RectangleSquaredLinearRing) zeroPRatioQSquare

/-- The univariate polynomial input for the critical determinant case.
The outer variable stands for the square of the rescaled linear mode. -/
def zeroPRatioRemainder (n : ℕ) : ZeroPRatioCoefficientRing :=
  let E : RectangleSquaredLinearRing →+* ZeroPRatioCoefficientRing := twoSquareEmbed _ _
  let A := E.comp zeroPRatioGeometry
  let a := A (1 - X ^ 2)
  let b := A (2 * X)
  let D := A denominator
  let vB := SquareExtension.C SquareExtension.root
  let vQ := SquareExtension.root
  let c := scalarsWithForce (integerClearedScalars.map A) (D ^ 2)
  (computeClearedTable D (rectangleInitialPosition a b)
    (rectangleInitialVelocity a b vB (E zeroPRatioVariable * vB) 0 vQ) c n).toState.clearedInertiaCoefficient D n

def zeroPRatioEvenRemainder (n : ℕ) : RectangleSquaredLinearRing :=
  (zeroPRatioRemainder n).constant.constant

private theorem eval₂_scaledPotential (u : ℂ) (hA : 2 * (1 - u ^ 2) ≠ 0) (hB : 2 * (2 * u) ≠ 0)
    (hD : 2 * (1 + u ^ 2) ≠ 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    e zeroPRatioScaledPotential = e denominator ^ 2 *
      (((2 * (1 - u ^ 2))⁻¹ + (2 * (2 * u))⁻¹ + (2 * (1 + u ^ 2))⁻¹) / 2) := by
  intro e
  let a := 2 * (1 - u ^ 2)
  let b := 2 * (2 * u)
  let d := 2 * (1 + u ^ 2)
  have hDen : e denominator = (Nat.factorial 11 : ℂ) * a * b * d :=
    eval₂_denominator (Int.castRingHom ℂ) u
  have hPart : e zeroPRatioScaledPotential = (Nat.factorial 11 : ℂ) / 2 * a * b * d *
      ((Nat.factorial 11 : ℂ) * (b * d + a * d + a * b)) := by
    simp only [e, zeroPRatioScaledPotential, horizontalLength, verticalLength, diagonalLength, a, b, d,
      map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, map_natCast, coe_eval₂RingHom, eval₂_X]
    norm_num [Nat.factorial_succ]
  have hAB : a * b * d * (a⁻¹ + b⁻¹ + d⁻¹) = b * d + a * d + a * b := by
    calc
      _ = (a * a⁻¹) * (b * d) + (b * b⁻¹) * (a * d) + (d * d⁻¹) * (a * b) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hA, mul_inv_cancel₀ hB, mul_inv_cancel₀ hD]; ring
  rw [hPart, hDen, ← hAB]
  change (Nat.factorial 11 : ℂ) / 2 * a * b * d *
    ((Nat.factorial 11 : ℂ) * (a * b * d * (a⁻¹ + b⁻¹ + d⁻¹))) =
      ((Nat.factorial 11 : ℂ) * a * b * d) ^ 2 * ((a⁻¹ + b⁻¹ + d⁻¹) / 2)
  ring

set_option maxHeartbeats 2000000 in
/-- The two defining squared modes specialize to the actual velocities
in the zero-mode chart after rescaling time by the common denominator. -/
theorem zeroPRatioQSquare_specialize (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let u := (t : ℂ)
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    let D := e denominator
    let r := C₀ / B
    let g := eval₂RingHom (eval₂RingHom e r) ((D * B) ^ 2)
    g zeroPRatioQSquare = (D * Q) ^ 2 := by
  intro u e D r g
  let a := 1 - u ^ 2
  let b := 2 * u
  let l := (2 * a)⁻¹ + (2 * b)⁻¹ + (2 * (1 + u ^ 2))⁻¹
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hp : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hd : 1 + u ^ 2 ≠ 0 := by dsimp only [u]; exact_mod_cast (show 1 + t ^ 2 ≠ 0 by positivity)
  have ha : a ≠ 0 := by rw [show a = -(u - 1) * (u + 1) by dsimp [a]; ring]; exact mul_ne_zero (neg_ne_zero.mpr hm) hp
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) h₀
  obtain ⟨hEnergy, _, _⟩ := rationalRectangle_inertia_rows t ht ht₁ B C₀ 0 Q hTests
  change b ^ 2 * B ^ 2 + a ^ 2 * C₀ ^ 2 + (0 : ℂ) ^ 2 + Q ^ 2 = l / 2 at hEnergy
  have hRatio : C₀ = r * B := (div_mul_cancel₀ C₀ hB).symm
  rw [hRatio] at hEnergy
  have hEvalA : e (1 - X ^ 2) = a := by simp [e, a]
  have hEvalB : e (2 * X) = b := by simp [e, b, eval₂_mul]
  have hScaled : e zeroPRatioScaledPotential = D ^ 2 * (l / 2) := eval₂_scaledPotential u
    (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) hb) (mul_ne_zero (by norm_num) hd)
  change eval₂ (eval₂RingHom e r) ((D * B) ^ 2) zeroPRatioQSquare = _
  rw [zeroPRatioQSquare_eval, hEvalA, hEvalB, hScaled]
  linear_combination -D ^ 2 * hEnergy

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
