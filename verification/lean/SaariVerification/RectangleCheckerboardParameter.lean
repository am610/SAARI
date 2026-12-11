import SaariVerification.RectangleCheckerboardVelocity
import SaariVerification.RectangleCriticalCramer

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

private theorem rationalRectangle_length_identities (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    let a := 1 - t ^ 2
    let b := 2 * t
    0 < a ∧ 0 < b ∧ Real.sqrt (a ^ 2 + b ^ 2) = 1 + t ^ 2 := by
  intro a b
  refine ⟨?_, by dsimp [b]; positivity, ?_⟩
  · have h : 0 < (1 - t) * (1 + t) := mul_pos (sub_pos.mpr ht₁) (by positivity)
    dsimp only [a]
    nlinarith only [h]
  · rw [show a ^ 2 + b ^ 2 = (1 + t ^ 2) ^ 2 by dsimp [a, b]; ring, Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 4800000 in
/-- At a nonsquare physical parameter, the two squared checkerboard
modes are determined by the degree-twelve Cramer numerators. -/
theorem rationalRectangle_checkerboard_cramer (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) (P Q : ℂ)
    (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let u := (t : ℂ)
    let h := (2 * (1 - u ^ 2))⁻¹
    let k := (2 * (2 * u))⁻¹
    let det := 384 * (k ^ 3 - h ^ 3)
    (P ^ 2 * det * (4 * u ^ 4 * (u - 1) ^ 3 * (u + 1) * (u ^ 2 + 1) ^ 4) =
      (polynomialOfCoefficients pZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) u) ∧
    (Q ^ 2 * det * (u ^ 3 * (u - 1) ^ 4 * (u + 1) ^ 4 * (u ^ 2 + 1) ^ 4) =
      -(polynomialOfCoefficients qZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) u) := by
  intro u h k det
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t
  let g := (2 * (1 + u ^ 2))⁻¹
  let S := (h + k + g) / 2
  let E := (a : ℂ) ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + (b : ℂ) ^ 2 * (k ^ 3 + g ^ 3) ^ 2
  obtain ⟨ha, hb, hd⟩ := rationalRectangle_length_identities t ht ht₁
  have hab : a ≠ b := by
    intro he
    exact hSquare (by dsimp only [a, b] at he; linarith)
  have hA : (a : ℂ) = 1 - u ^ 2 := by simp [a, u]
  have hB : (b : ℂ) = 2 * u := by simp [b, u]
  have hDiag : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = 1 + u ^ 2 := by
    change Real.sqrt (a ^ 2 + b ^ 2) = 1 + t ^ 2 at hd
    dsimp only [u]
    exact_mod_cast hd
  have hI (n : ℕ) : rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n =
      rationalRectangleInertiaPolynomial u n := by rw [hA, hB, hDiag, rationalRectangleInertiaPolynomial]
  have hSolved := rectangle_checkerboard_squares a b ha hb hab P Q (fun n hn => by rw [hI]; exact hTests n hn)
  dsimp only at hSolved
  rw [hA, hB, hDiag] at hSolved
  have hK : k ^ 3 ≠ h ^ 3 := by
    intro hEqual
    have hEqual' : ((2 * (b : ℂ))⁻¹) ^ 3 = ((2 * (a : ℂ))⁻¹) ^ 3 := by
      rw [hA, hB]
      exact hEqual
    have he : ((2 * b)⁻¹) ^ 3 = ((2 * a)⁻¹) ^ 3 := by
      exact_mod_cast hEqual'
    have hInv := (Odd.pow_injective (R := ℝ) (n := 3) (by decide)) he
    exact hab (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (inv_injective hInv.symm))
  have hD : 3 * (k ^ 3 - h ^ 3) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hK)
  have hPSquare : P ^ 2 = (2 * E + (2 * k ^ 3 - h ^ 3) * S) / (3 * (k ^ 3 - h ^ 3)) := by
    simpa only [E, S, hA, hB, h, k, g] using hSolved.1
  have hQSquare : Q ^ 2 = (-2 * E - (2 * h ^ 3 - k ^ 3) * S) / (3 * (k ^ 3 - h ^ 3)) := by
    simpa only [E, S, hA, hB, h, k, g] using hSolved.2
  have hPDet : P ^ 2 * det = rectangleCramerNumerator (a : ℂ) (b : ℂ) h k g k h := by
    rw [hPSquare]
    dsimp only [det, S, E, rectangleCramerNumerator]
    field_simp [hD, sub_ne_zero.mpr hK]
    ring
  have hQDet : Q ^ 2 * det = -rectangleCramerNumerator (a : ℂ) (b : ℂ) h k g h k := by
    rw [hQSquare]
    dsimp only [det, S, E, rectangleCramerNumerator]
    field_simp [hD, sub_ne_zero.mpr hK]
    ring
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hDg : u ^ 2 + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hFour : (4 : ℂ) ≠ 0 := by norm_num
  have hDenP : 4 * u ^ 4 * (u - 1) ^ 3 * (u + 1) * (u ^ 2 + 1) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hFour (pow_ne_zero 4 h₀))
      (pow_ne_zero 3 hMinus)) hPlus) (pow_ne_zero 4 hDg)
  have hDenQ : u ^ 3 * (u - 1) ^ 4 * (u + 1) ^ 4 * (u ^ 2 + 1) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₀) (pow_ne_zero 4 hMinus))
      (pow_ne_zero 4 hPlus)) (pow_ne_zero 4 hDg)
  obtain ⟨hPNum, hQNum⟩ := rationalRectangle_criticalCramerNumerators u h₀ hMinus hPlus hDg
  constructor
  · rw [hPDet, hA, hB, hPNum, div_mul_cancel₀ _ hDenP]
  · rw [hQDet, hA, hB, hQNum, neg_mul, div_mul_cancel₀ _ hDenQ]

/-- The nonsquare factor in the rectangle aspect-ratio parameter. -/
def rectangleSquareFactor : ℤ[X] := X ^ 2 + 2 * X - 1

/-- The quartic shape factor in the rectangle determinants. -/
def rectangleQuarticFactor : ℤ[X] := X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 1

/-- A common denominator for both squared checkerboard velocities. -/
def checkerboardVelocityDenominator : ℤ[X] :=
  24 * X * rectangleSquareFactor * rectangleQuarticFactor * (X ^ 2 + 1) ^ 4 * (X - 1) * (X + 1)

/-- The squared horizontal mode after rescaling time by the common denominator. -/
def checkerboardScaledPSquare : ℤ[X] := checkerboardVelocityDenominator *
  (polynomialOfCoefficients pZeroCriticalParameterCoefficients * (X - 1) * (X + 1) ^ 3)

/-- The squared vertical mode after rescaling time by the common denominator. -/
def checkerboardScaledQSquare : ℤ[X] := checkerboardVelocityDenominator *
  (- (4 * X * polynomialOfCoefficients qZeroCriticalParameterCoefficients))

set_option maxHeartbeats 3300000 in
/-- Both squared modes become integer polynomials after the same
nonzero time rescaling at a physical nonsquare rectangle. -/
theorem rationalRectangle_checkerboard_scaledSquares (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (hSquare : t ^ 2 + 2 * t - 1 ≠ 0) (P Q : ℂ)
    (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![0, 0, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let ev := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    let τ := ev checkerboardVelocityDenominator
    τ ≠ 0 ∧ (τ * P) ^ 2 = ev checkerboardScaledPSquare ∧ (τ * Q) ^ 2 = ev checkerboardScaledQSquare := by
  intro ev τ
  let u := (t : ℂ)
  let S := u ^ 2 + 2 * u - 1
  let K := u ^ 4 - 2 * u ^ 3 + 2 * u ^ 2 + 2 * u + 1
  let h := (2 * (1 - u ^ 2))⁻¹
  let k := (2 * (2 * u))⁻¹
  let det := 384 * (k ^ 3 - h ^ 3)
  let z := u ^ 3 * (u - 1) ^ 3 * (u + 1) ^ 3
  let dp := 4 * u ^ 4 * (u - 1) ^ 3 * (u + 1) * (u ^ 2 + 1) ^ 4
  let dq := u ^ 3 * (u - 1) ^ 4 * (u + 1) ^ 4 * (u ^ 2 + 1) ^ 4
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : u ^ 2 + 1 ≠ 0 := by
    dsimp only [u]
    exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hS : S ≠ 0 := by
    dsimp only [S, u]
    exact_mod_cast hSquare
  have hK : K ≠ 0 := by
    have he : t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 = (t ^ 2 - t) ^ 2 + (t + 1) ^ 2 := by ring
    have hPos : 0 < t ^ 4 - 2 * t ^ 3 + 2 * t ^ 2 + 2 * t + 1 := by rw [he]; positivity
    dsimp only [K, u]
    exact_mod_cast hPos.ne'
  have hτ : τ = 24 * u * S * K * (u ^ 2 + 1) ^ 4 * (u - 1) * (u + 1) := by
    simp [τ, ev, checkerboardVelocityDenominator, rectangleSquareFactor, rectangleQuarticFactor,
      eval₂_mul, eval₂_pow, eval₂_add, eval₂_sub, u, S, K]
  have hτ₀ : τ ≠ 0 := by
    rw [hτ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) h₀) hS) hK) (pow_ne_zero 4 hD)) hMinus) hPlus
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₀) (pow_ne_zero 3 hMinus)) (pow_ne_zero 3 hPlus)
  have hDet : det * z = 6 * S * K := by
    dsimp only [det, z, h, k, S, K]
    rw [show 1 - u ^ 2 = -(u - 1) * (u + 1) by ring]
    simp only [mul_inv, inv_neg, mul_pow]
    field_simp [h₀, hMinus, hPlus]
    ring
  obtain ⟨hP, hQ⟩ := rationalRectangle_checkerboard_cramer t ht ht₁ hSquare P Q hTests
  have hP₁ : (P ^ 2 * det * dp) * z = ev (polynomialOfCoefficients pZeroCriticalParameterCoefficients) * z :=
    congrArg (· * z) hP
  have hQ₁ : (Q ^ 2 * det * dq) * z = -(ev (polynomialOfCoefficients qZeroCriticalParameterCoefficients)) * z :=
    congrArg (· * z) hQ
  have hScaleP : τ * z = det * z * dp * (u - 1) * (u + 1) ^ 3 := by
    rw [hτ, hDet]
    dsimp only [z, dp]
    ring
  have hScaleQ : τ * z = det * z * dq * (4 * u) := by
    rw [hτ, hDet]
    dsimp only [z, dq]
    ring
  have hProductP : P ^ 2 * τ = ev (polynomialOfCoefficients pZeroCriticalParameterCoefficients) * (u - 1) * (u + 1) ^ 3 := by
    apply mul_right_cancel₀ hz
    linear_combination P ^ 2 * hScaleP + (u - 1) * (u + 1) ^ 3 * hP₁
  have hProductQ : Q ^ 2 * τ = -(4 * u * ev (polynomialOfCoefficients qZeroCriticalParameterCoefficients)) := by
    apply mul_right_cancel₀ hz
    linear_combination Q ^ 2 * hScaleQ + (4 * u) * hQ₁
  refine ⟨hτ₀, ?_, ?_⟩
  · have hX : ev X = u := eval₂_X _ _
    simp only [checkerboardScaledPSquare, map_mul, map_pow, map_sub, map_add, map_one, hX]
    change (τ * P) ^ 2 = τ * (ev (polynomialOfCoefficients pZeroCriticalParameterCoefficients) * (u - 1) * (u + 1) ^ 3)
    rw [← hProductP]
    ring
  · have hX : ev X = u := eval₂_X _ _
    simp only [checkerboardScaledQSquare, map_mul, map_neg, map_ofNat, hX]
    change (τ * Q) ^ 2 = τ * -(4 * u * ev (polynomialOfCoefficients qZeroCriticalParameterCoefficients))
    rw [← hProductQ]
    ring

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
