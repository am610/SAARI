import SaariVerification.RectangleMixedLinearSystem
import SaariVerification.RectangleZeroModeRows
import SaariVerification.RectangleZeroPZeroBParameter

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates MixedMatrix

noncomputable section

def zeroPRatioFirst : ℤ[X] := polynomialOfCoefficients pZeroRatioLeadingCoefficients

def zeroPRatioMiddle : ℤ[X] := -96 * X ^ 5 * (X - 1) ^ 5 * (X + 1) ^ 5

def zeroPRatioLast : ℤ[X] :=
  polynomialOfCoefficients [0, 0, -6, 0, -12, 48, 12, -144, 36, 672, 0, -352, -36, 304, -12, -16, 12, 0, 6]

def zeroPRatioQuadratic : ℤ[X][X] := C zeroPRatioFirst * X ^ 2 + C zeroPRatioMiddle * X + C zeroPRatioLast

private def ratioFactor : ℤ[X] := -32 * X ^ 2 * (X - 1) ^ 2 * (X + 1) ^ 2

private def clearedFirst : ℤ[X] := a ^ 2 * (12 * G ^ 5 * b ^ 2 - (G ^ 3 + 2 * K ^ 3) * L ^ 2)
private def clearedMiddle : ℤ[X] := 24 * G ^ 5 * a ^ 2 * b ^ 2
private def clearedLast : ℤ[X] := b ^ 2 * (12 * G ^ 5 * a ^ 2 - (G ^ 3 + 3 * K ^ 3 - H ^ 3) * L ^ 2)

set_option maxHeartbeats 2200000 in
private theorem zeroPRatioQuadratic_factors : clearedFirst = ratioFactor * zeroPRatioFirst ∧
    clearedMiddle = ratioFactor * zeroPRatioMiddle ∧ clearedLast = ratioFactor * zeroPRatioLast := by
  constructor
  · simp only [clearedFirst, ratioFactor, zeroPRatioFirst, pZeroRatioLeadingCoefficients, polynomialOfCoefficients,
      List.cons_append, List.nil_append, Polynomial.C_eq_intCast, a, b, G, K, L, d]
    norm_num [Polynomial.C_eq_intCast]
    ring
  constructor
  · simp only [clearedMiddle, ratioFactor, zeroPRatioMiddle, a, b, G]
    ring
  · simp only [clearedLast, ratioFactor, zeroPRatioLast, polynomialOfCoefficients, Polynomial.C_eq_intCast, a, b, G, K, H, L, d]
    norm_num [Polynomial.C_eq_intCast]
    ring

set_option maxHeartbeats 1900000 in
theorem zeroPRatioFirst_factor : zeroPRatioFirst = (X - 1) ^ 7 * (X + 1) ^ 5 * zeroPZeroBDeterminantFactor := by
  simp only [zeroPRatioFirst, pZeroRatioLeadingCoefficients, polynomialOfCoefficients, List.cons_append,
    List.nil_append, Polynomial.C_eq_intCast, zeroPZeroBDeterminantFactor]
  norm_num [Polynomial.C_eq_intCast]
  ring

theorem zeroPRatioFirst_physical_ne_zero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) zeroPRatioFirst ≠ 0 := by
  have hm : (t : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hp : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (show t + 1 ≠ 0 by positivity)
  simp only [zeroPRatioFirst_factor, map_mul, map_pow, map_sub, map_add, map_one,
    show eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) X = (t : ℂ) from eval₂_X _ _]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hp)) (zeroPZeroBDeterminantFactor_ne_zero t ht)

set_option maxHeartbeats 2800000 in
private theorem zeroPRatioQuadratic_eval (u r : ℂ) (h₀ : u ≠ 0) (hm : u - 1 ≠ 0) (hp : u + 1 ≠ 0)
    (hd : u ^ 2 + 1 ≠ 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    let l := e L
    e ratioFactor * zeroPRatioQuadratic.eval₂ e r = l ^ 5 * rectangleZeroPQuadratic (1 - u ^ 2) (2 * u)
      (2 * (1 - u ^ 2))⁻¹ (2 * (2 * u))⁻¹ (2 * (1 + u ^ 2))⁻¹ 1 r := by
  intro e l
  let a₁ := 1 - u ^ 2
  let b₁ := 2 * u
  let h := (2 * a₁)⁻¹
  let k := (2 * b₁)⁻¹
  let g := (2 * (1 + u ^ 2))⁻¹
  have hX : e X = u := eval₂_X _ _
  have hl : l = 4 * u * (u - 1) * (u + 1) * (u ^ 2 + 1) := by
    simp only [l, L, d, map_mul, map_ofNat, map_sub, map_add, map_pow, map_one, hX]
  obtain ⟨hH, hK, hG⟩ := rationalRectangle_reciprocal_numerators u h₀ hm hp hd
  have hh : e H = l * h := by rw [hl, hH]; simp only [H, d, map_mul, map_neg, map_add, map_pow, map_ofNat, map_one, hX]
  have hk : e K = l * k := by rw [hl, hK]; simp only [K, d, map_mul, map_sub, map_add, map_pow, map_one, hX]
  have hg : e G = l * g := by rw [hl, hG]; simp only [G, map_mul, map_sub, map_add, map_ofNat, map_one, hX]
  have ha : e a = a₁ := by simp only [a, a₁, map_sub, map_pow, map_one, hX]
  have hb : e b = b₁ := by simp only [b, b₁, map_mul, map_ofNat, hX]
  obtain ⟨hFirst, hMiddle, hLast⟩ := zeroPRatioQuadratic_factors
  have hEval : zeroPRatioQuadratic.eval₂ e r = e zeroPRatioFirst * r ^ 2 + e zeroPRatioMiddle * r + e zeroPRatioLast := by
    simp only [zeroPRatioQuadratic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  rw [hEval, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  simp only [← e.map_mul, ← hFirst, ← hMiddle, ← hLast]
  change e clearedFirst * r ^ 2 + e clearedMiddle * r + e clearedLast = l ^ 5 * rectangleZeroPQuadratic a₁ b₁ h k g 1 r
  have hL : e L = l := rfl
  simp only [clearedFirst, clearedMiddle, clearedLast, map_mul, map_sub, map_add, map_pow, map_ofNat,
    hh, hk, hg, ha, hb, hL]
  unfold rectangleZeroPQuadratic
  ring

set_option maxHeartbeats 2200000 in
/-- The polynomial coefficient of the squared linear mode and its Cramer
numerator after substituting the velocity ratio. -/
theorem zeroPRatioQuadratic_cramer (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let u := (t : ℂ)
    let e := eval₂RingHom (Int.castRingHom ℂ) u
    16 * u * zeroPRatioQuadratic.eval₂ e (C₀ / B) * B ^ 2 =
      (u + 1) ^ 2 * (u ^ 2 + 1) * e (polynomialOfCoefficients pZeroCriticalParameterCoefficients) := by
  intro u e
  let a := 1 - u ^ 2
  let b := 2 * u
  let h := (2 * a)⁻¹
  let k := (2 * b)⁻¹
  let g := (2 * (1 + u ^ 2))⁻¹
  let r := C₀ / B
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hp : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hd : u ^ 2 + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  let N := e (polynomialOfCoefficients pZeroCriticalParameterCoefficients)
  let S := 4 * u ^ 4 * (u - 1) ^ 3 * (u + 1) * (u ^ 2 + 1) ^ 4
  have hS : S ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 4 h₀)) (pow_ne_zero 3 hm)) hp) (pow_ne_zero 4 hd)
  have hCramer : rectangleCramerNumerator a b h k g k h = N / S :=
    (rationalRectangle_criticalCramerNumerators u h₀ hm hp hd).1
  obtain ⟨h₂, h₄, _⟩ := rationalRectangle_inertia_rows t ht ht₁ B C₀ 0 Q hTests
  change b ^ 2 * B ^ 2 + a ^ 2 * C₀ ^ 2 + (0 : ℂ) ^ 2 + Q ^ 2 = (h + k + g) / 2 at h₂
  change b ^ 2 * (12 * g ^ 5 * a ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 + 24 * g ^ 5 * a ^ 2 * b ^ 2 * B * C₀ +
      a ^ 2 * (12 * g ^ 5 * b ^ 2 - g ^ 3 - h ^ 3) * C₀ ^ 2 + (2 * h ^ 3 - k ^ 3) * (0 : ℂ) ^ 2 +
      (2 * k ^ 3 - h ^ 3) * Q ^ 2 = -2 * (a ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b ^ 2 * (k ^ 3 + g ^ 3) ^ 2) at h₄
  have hRatio : C₀ = r * B := (div_mul_cancel₀ C₀ hB).symm
  rw [hRatio] at h₂ h₄
  let Δ := rectangleZeroPQuadratic a b h k g 1 r
  have hD : 128 * Δ * B ^ 2 * S = -N := by
    apply (eq_div_iff hS).mp
    rw [neg_div, ← hCramer]
    unfold Δ rectangleZeroPQuadratic rectangleCramerNumerator
    linear_combination 128 * (h₄ - (2 * k ^ 3 - h ^ 3) * h₂)
  let q := zeroPRatioQuadratic.eval₂ e r
  have hEval := zeroPRatioQuadratic_eval u r h₀ hm hp hd
  change e ratioFactor * q = (e L) ^ 5 * Δ at hEval
  have hCross : 128 * S * e ratioFactor * q * B ^ 2 = -(e L) ^ 5 * N := by
    calc
      _ = (e L) ^ 5 * (128 * Δ * B ^ 2 * S) := by
        linear_combination (128 * S * B ^ 2) * hEval
      _ = _ := by rw [hD]; ring
  have hX : e X = u := eval₂_X _ _
  simp only [ratioFactor, L, d, map_mul, map_neg, map_pow, map_ofNat, map_sub, map_add, map_one, hX] at hCross
  let common := -1024 * u ^ 5 * (u - 1) ^ 5 * (u + 1) ^ 3 * (u ^ 2 + 1) ^ 4
  have hCommon : common ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 5 h₀)) (pow_ne_zero 5 hm)) (pow_ne_zero 3 hp)) (pow_ne_zero 4 hd)
  change 16 * u * q * B ^ 2 = (u + 1) ^ 2 * (u ^ 2 + 1) * N
  apply mul_left_cancel₀ hCommon
  dsimp only [common, S] at hCross ⊢
  linear_combination hCross

theorem zeroPRatioQuadratic_vanishes_at_critical (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hCritical : (polynomialOfCoefficients pZeroCriticalParameterCoefficients).eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    zeroPRatioQuadratic.eval₂ (eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) (C₀ / B) = 0 := by
  have h₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h := zeroPRatioQuadratic_cramer t ht ht₁ B C₀ Q hB hTests
  simp only [hCritical, coe_eval₂RingHom, mul_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hB))).resolve_left
    (mul_ne_zero (by norm_num) h₀)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
