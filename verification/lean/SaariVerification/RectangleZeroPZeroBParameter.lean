import SaariVerification.RectangleZeroModeRows
import SaariVerification.SignedPolynomialEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

def zeroPZeroBDeterminantFactor : ℤ[X] :=
  X ^ 8 + 2 * X ^ 7 + 8 * X ^ 6 + 18 * X ^ 5 + 38 * X ^ 4 + 18 * X ^ 3 + 8 * X ^ 2 + 2 * X + 1

def zeroPZeroBQNumeratorCoefficients : List ℤ :=
  [-1, 2, -6, 10, -14, -30, -238, 842, -480, 278, -274, 174, -18, 6, 6, -2, 1]

def zeroPZeroBVelocityDenominator : ℤ[X] :=
  16 * X * (X - 1) ^ 7 * (X + 1) ^ 3 * (X ^ 2 + 1) * zeroPZeroBDeterminantFactor

def zeroPZeroBScaledCSquare : ℤ[X] := zeroPZeroBVelocityDenominator *
  ((X ^ 2 + 1) ^ 2 * polynomialOfCoefficients pZeroCriticalParameterCoefficients)

def zeroPZeroBScaledQSquare : ℤ[X] := zeroPZeroBVelocityDenominator *
  (-((X - 1) ^ 2 * (X + 1) ^ 2 * polynomialOfCoefficients zeroPZeroBQNumeratorCoefficients))

/-- The nonconstant determinant factor has positive coefficients and
is nonzero at every positive rectangle parameter. -/
theorem zeroPZeroBDeterminantFactor_ne_zero (t : ℝ) (ht : 0 < t) :
    eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) zeroPZeroBDeterminantFactor ≠ 0 := by
  simp only [zeroPZeroBDeterminantFactor, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_one, eval₂_ofNat]
  have h : t ^ 8 + 2 * t ^ 7 + 8 * t ^ 6 + 18 * t ^ 5 + 38 * t ^ 4 +
      18 * t ^ 3 + 8 * t ^ 2 + 2 * t + 1 ≠ 0 := by positivity
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one] using Complex.ofReal_ne_zero.mpr h

set_option maxHeartbeats 3000000 in
private theorem zeroPZeroB_determinant (u : ℂ) (h₀ : u ≠ 0) (hD : u ^ 2 + 1 ≠ 0) :
    -128 * rectangleZeroPQuadratic (1 - u ^ 2) (2 * u) (2 * (1 - u ^ 2))⁻¹
      (2 * (2 * u))⁻¹ (2 * (1 + u ^ 2))⁻¹ 0 1 * (u ^ 3 * (u ^ 2 + 1) ^ 5) =
    4 * (u - 1) ^ 4 * (u + 1) ^ 2 * eval₂RingHom (Int.castRingHom ℂ) u zeroPZeroBDeterminantFactor := by
  let D := 1 + u ^ 2
  let g := (2 * D)⁻¹
  let k := (2 * (2 * u))⁻¹
  have hD' : D ≠ 0 := by dsimp [D]; rwa [add_comm]
  have hg (n : ℕ) : g ^ n * D ^ n = ((2 : ℂ)⁻¹) ^ n := by
    rw [← mul_pow]
    congr 1
    dsimp only [g]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hD', mul_one]
  have hg₃ : g ^ 3 * D ^ 5 = ((2 : ℂ)⁻¹) ^ 3 * D ^ 2 := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, ← mul_assoc, hg]
  have hk : k ^ 3 * u ^ 3 = ((4 : ℂ)⁻¹) ^ 3 := by
    rw [← mul_pow]
    congr 1
    dsimp only [k]
    rw [show 2 * (2 * u) = 4 * u by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h₀, mul_one]
  have hReduce : rectangleZeroPQuadratic (1 - u ^ 2) (2 * u) (2 * (1 - u ^ 2))⁻¹ k g 0 1 =
      (1 - u ^ 2) ^ 2 * (12 * g ^ 5 * (2 * u) ^ 2 - g ^ 3 - 2 * k ^ 3) := by
    simp only [rectangleZeroPQuadratic, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      zero_add, one_pow, mul_one]
    ring
  change -128 * rectangleZeroPQuadratic _ _ _ k g 0 1 * (u ^ 3 * (u ^ 2 + 1) ^ 5) = _
  rw [hReduce, add_comm (u ^ 2) 1]
  change -128 * _ * (u ^ 3 * D ^ 5) = _
  calc
    _ = -128 * (1 - u ^ 2) ^ 2 *
        (12 * (g ^ 5 * D ^ 5) * (2 * u) ^ 2 * u ^ 3 - (g ^ 3 * D ^ 5) * u ^ 3 -
          2 * (k ^ 3 * u ^ 3) * D ^ 5) := by ring
    _ = _ := by
      rw [hg, hg₃, hk]
      simp only [D, zeroPZeroBDeterminantFactor, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_pow,
        eval₂_X, eval₂_one, eval₂_ofNat]
      ring

set_option maxHeartbeats 3500000 in
private theorem zeroPZeroB_energy_numerator (u H : ℂ) (h₀ : u ≠ 0) (hMinus : u - 1 ≠ 0)
    (hPlus : u + 1 ≠ 0) (hD : u ^ 2 + 1 ≠ 0) (hH : H =
      (polynomialOfCoefficients pZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) u) :
    let E := eval₂RingHom (Int.castRingHom ℂ) u
    let τ := E zeroPZeroBVelocityDenominator
    τ * ((2 * (1 - u ^ 2))⁻¹ + (2 * (2 * u))⁻¹ + (2 * (1 + u ^ 2))⁻¹) / 2 -
      (1 - u ^ 2) ^ 2 * ((u ^ 2 + 1) ^ 2 * H) =
      -((u - 1) ^ 2 * (u + 1) ^ 2 * E (polynomialOfCoefficients zeroPZeroBQNumeratorCoefficients)) := by
  intro E τ
  let L := u * (u - 1) * (u + 1) * (1 + u ^ 2)
  let A := 16 * (u - 1) ^ 6 * (u + 1) ^ 2 * E zeroPZeroBDeterminantFactor
  let h := (2 * (1 - u ^ 2))⁻¹
  let k := (2 * (2 * u))⁻¹
  let g := (2 * (1 + u ^ 2))⁻¹
  have hPair : 1 - u ^ 2 = -(u - 1) * (u + 1) := by ring
  have hA₀ : 2 * (1 - u ^ 2) ≠ 0 := by
    rw [hPair]; exact mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.mpr hMinus) hPlus)
  have hB₀ : 2 * (2 * u) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h₀)
  have hD₀ : 2 * (1 + u ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (by rwa [add_comm])
  have hh : h * L = -(1 / 2 : ℂ) * u * (1 + u ^ 2) := by
    apply mul_left_cancel₀ hA₀
    rw [← mul_assoc, show 2 * (1 - u ^ 2) * h = 1 from mul_inv_cancel₀ hA₀, one_mul]
    dsimp only [L]
    ring
  have hk : k * L = (1 / 4 : ℂ) * (u - 1) * (u + 1) * (1 + u ^ 2) := by
    apply mul_left_cancel₀ hB₀
    rw [← mul_assoc, show 2 * (2 * u) * k = 1 from mul_inv_cancel₀ hB₀, one_mul]
    dsimp only [L]
    ring
  have hg : g * L = (1 / 2 : ℂ) * u * (u - 1) * (u + 1) := by
    apply mul_left_cancel₀ hD₀
    rw [← mul_assoc, show 2 * (1 + u ^ 2) * g = 1 from mul_inv_cancel₀ hD₀, one_mul]
    dsimp only [L]
    ring
  have hτ : τ = A * L := by
    simp only [E, τ, A, L, zeroPZeroBVelocityDenominator, coe_eval₂RingHom, eval₂_mul, eval₂_sub,
      eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat]
    ring
  change τ * (h + k + g) / 2 - (1 - u ^ 2) ^ 2 * ((u ^ 2 + 1) ^ 2 * H) = _
  rw [hτ, show A * L * (h + k + g) = A * (h * L + k * L + g * L) by ring, hh, hk, hg, hH]
  simp only [E, A, zeroPZeroBDeterminantFactor, coe_eval₂RingHom,
    eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat,
    zeroPZeroBQNumeratorCoefficients, pZeroCriticalParameterCoefficients, polynomialOfCoefficients,
    List.cons_append, List.nil_append, eval₂_zero, eval₂_C, Int.coe_castRingHom]
  ring

set_option maxHeartbeats 4000000 in
/-- The two remaining squared velocities in the `B = P = 0` chart
become integer polynomials after one nonzero time rescaling. -/
theorem rationalRectangle_zeroPZeroB_scaledSquares (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (C Q : ℂ)
    (hTests : ∀ n, n = 2 ∨ n = 4 → MvPolynomial.eval (![0, C, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let ev := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    let τ := ev zeroPZeroBVelocityDenominator
    τ ≠ 0 ∧ (τ * C) ^ 2 = ev zeroPZeroBScaledCSquare ∧ (τ * Q) ^ 2 = ev zeroPZeroBScaledQSquare := by
  intro ev τ
  let u := (t : ℂ)
  let a := 1 - u ^ 2
  let b := 2 * u
  let h := (2 * a)⁻¹
  let k := (2 * b)⁻¹
  let g := (2 * (1 + u ^ 2))⁻¹
  let T := ev zeroPZeroBDeterminantFactor
  let H := ev (polynomialOfCoefficients pZeroCriticalParameterCoefficients)
  let D := u ^ 2 + 1
  let z := u ^ 3 * D ^ 5
  let dp := 4 * u ^ 4 * (u - 1) ^ 3 * (u + 1) * D ^ 4
  let det := -128 * rectangleZeroPQuadratic a b h k g 0 1
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : D ≠ 0 := by dsimp only [D, u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hT : T ≠ 0 := zeroPZeroBDeterminantFactor_ne_zero t ht
  have hx : ev X = u := eval₂_X _ _
  have hτ : τ = 16 * u * (u - 1) ^ 7 * (u + 1) ^ 3 * D * T := by
    simp only [τ, zeroPZeroBVelocityDenominator, map_mul, map_ofNat, map_pow, map_sub, map_one, map_add, hx, D, T]
  have hτ₀ : τ ≠ 0 := by
    rw [hτ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) h₀) (pow_ne_zero 7 hMinus)) (pow_ne_zero 3 hPlus)) hD) hT
  have hDet : det * z = 4 * (u - 1) ^ 4 * (u + 1) ^ 2 * T :=
    zeroPZeroB_determinant u h₀ hD
  have hdP : dp ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (pow_ne_zero 4 h₀)) (pow_ne_zero 3 hMinus)) hPlus) (pow_ne_zero 4 hD)
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero 3 h₀) (pow_ne_zero 5 hD)
  let a₀ : ℝ := 1 - t ^ 2
  let b₀ : ℝ := 2 * t
  have ha₀ : 0 < a₀ := by
    have he : 0 < (1 - t) * (1 + t) := mul_pos (sub_pos.mpr ht₁) (by positivity)
    dsimp only [a₀]
    nlinarith only [he]
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have ha : (a₀ : ℂ) = a := by simp [a₀, a, u]
  have hb : (b₀ : ℂ) = b := by simp [b₀, b, u]
  have hd : (Real.sqrt (a₀ ^ 2 + b₀ ^ 2) : ℂ) = 1 + u ^ 2 := by
    have hd₀ : Real.sqrt (a₀ ^ 2 + b₀ ^ 2) = 1 + t ^ 2 := by
      rw [show a₀ ^ 2 + b₀ ^ 2 = (1 + t ^ 2) ^ 2 by dsimp [a₀, b₀]; ring, Real.sqrt_sq (by positivity)]
    rw [hd₀]
    simp [u]
  have hTests' (n : ℕ) (hn : n = 2 ∨ n = 4) : MvPolynomial.eval (![0, C, 0, Q] : Fin 4 → ℂ)
      (rectangleInertiaPolynomial (a₀ : ℂ) (b₀ : ℂ) (Real.sqrt (a₀ ^ 2 + b₀ ^ 2) : ℂ) n) = 0 := by
    rw [ha, hb, hd]
    exact hTests n hn
  obtain ⟨hEnergy, hRow⟩ := rectangle_zeroP_rows a₀ b₀ ha₀ hb₀ 0 C Q hTests'
  rw [ha, hb, hd] at hEnergy hRow
  change Q ^ 2 = (h + k + g) / 2 - b ^ 2 * 0 ^ 2 - a ^ 2 * C ^ 2 at hEnergy
  change rectangleZeroPQuadratic a b h k g 0 C = -rectangleCramerNumerator a b h k g k h / 128 at hRow
  have hDetC : det * C ^ 2 = rectangleCramerNumerator a b h k g k h := by
    dsimp only [det]
    unfold rectangleZeroPQuadratic at hRow ⊢
    linear_combination -128 * hRow
  have hNumer := (rationalRectangle_criticalCramerNumerators u h₀ hMinus hPlus hD).1
  change rectangleCramerNumerator a b h k g k h = H / dp at hNumer
  have hCross : det * C ^ 2 * dp = H := (eq_div_iff hdP).mp (hDetC.trans hNumer)
  have hScale : τ * z = det * z * dp * D ^ 2 := by rw [hτ, hDet]; dsimp only [z, dp]; ring
  have hC : τ * C ^ 2 = D ^ 2 * H := by
    apply mul_right_cancel₀ hz
    linear_combination C ^ 2 * hScale + D ^ 2 * z * hCross
  have hQ : τ * Q ^ 2 = -((u - 1) ^ 2 * (u + 1) ^ 2 * ev (polynomialOfCoefficients zeroPZeroBQNumeratorCoefficients)) := by
    calc
      _ = τ * (h + k + g) / 2 - a ^ 2 * (D ^ 2 * H) := by
        linear_combination τ * hEnergy - a ^ 2 * hC
      _ = _ := zeroPZeroB_energy_numerator u H h₀ hMinus hPlus hD rfl
  refine ⟨hτ₀, ?_, ?_⟩
  · simp only [zeroPZeroBScaledCSquare, map_mul, map_add, map_pow, map_one, hx]
    change (τ * C) ^ 2 = τ * (D ^ 2 * H)
    rw [← hC]
    ring
  · simp only [zeroPZeroBScaledQSquare, map_mul, map_neg, map_sub, map_add, map_pow, map_one, hx]
    rw [← hQ]
    ring

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
