import SaariVerification.RectangleZeroPZeroBRemainders

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private noncomputable abbrev M := CoefficientMagnitude.integerPolynomial

private theorem mul_size {p q : ℤ[X]} {a b : ℕ} (hp : M.size p ≤ a) (hq : M.size q ≤ b) :
    M.size (p * q) ≤ a * b := (M.mul p q).trans (Nat.mul_le_mul hp hq)

private theorem pow_size {p : ℤ[X]} {a : ℕ} (hp : M.size p ≤ a) (n : ℕ) :
    M.size (p ^ n) ≤ a ^ n := (M.pow_le p n).trans (Nat.pow_le_pow_left hp n)

private theorem X_size : M.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X

private theorem lower_size : M.size ((X : ℤ[X]) - 1) ≤ 2 := (M.sub_le _ _).trans (Nat.add_le_add X_size M.one)

private theorem upper_size : M.size ((X : ℤ[X]) + 1) ≤ 2 := (M.add _ _).trans (Nat.add_le_add X_size M.one)

private theorem diagonal_size : M.size ((X : ℤ[X]) ^ 2 + 1) ≤ 2 :=
  (M.add _ _).trans (Nat.add_le_add (pow_size X_size 2) M.one)

private theorem determinant_size : M.size zeroPZeroBDeterminantFactor ≤ 96 := by
  let coeffs : List ℤ := [1, 2, 8, 18, 38, 18, 8, 2, 1]
  have h : zeroPZeroBDeterminantFactor = polynomialOfCoefficients coeffs := by
    simp only [coeffs, zeroPZeroBDeterminantFactor, polynomialOfCoefficients]
    simp only [map_ofNat, map_one]
    ring
  rw [h]
  exact (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)

private theorem timeScale_size : M.size zeroPZeroBVelocityDenominator ≤ 3145728 := by
  unfold zeroPZeroBVelocityDenominator
  have h₁ := mul_size (M.natCast_le 16) X_size
  have h₂ := mul_size h₁ (pow_size lower_size 7)
  have h₃ := mul_size h₂ (pow_size upper_size 3)
  have h₄ := mul_size h₃ diagonal_size
  exact mul_size h₄ determinant_size

theorem zeroPZeroBVelocityDenominator_size : coefficientAbsSum zeroPZeroBVelocityDenominator ≤ 2 ^ 22 :=
  timeScale_size.trans (by decide)

theorem zeroPZeroBCSquare_size : coefficientAbsSum zeroPZeroBScaledCSquare ≤ (2 ^ 16) ^ 2 := by
  unfold zeroPZeroBScaledCSquare
  have hp : M.size (polynomialOfCoefficients pZeroCriticalParameterCoefficients) ≤ 200 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  exact (mul_size timeScale_size (mul_size (pow_size diagonal_size 2) hp)).trans (by decide)

theorem zeroPZeroBQSquare_size : coefficientAbsSum zeroPZeroBScaledQSquare ≤ (2 ^ 19) ^ 2 := by
  unfold zeroPZeroBScaledQSquare
  have hq : M.size (polynomialOfCoefficients zeroPZeroBQNumeratorCoefficients) ≤ 2400 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  apply (M.mul _ _).trans
  rw [M.neg]
  have h := mul_size (mul_size (pow_size lower_size 2) (pow_size upper_size 2)) hq
  exact (Nat.mul_le_mul timeScale_size h).trans (by decide)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem zeroPZeroBExpectedSixth_size :
    coefficientAbsSum (zeroPZeroBSixthFactor * polynomialOfCoefficients zeroPZeroBLeftCoefficients) ≤ 2 ^ 909 := by
  have hScale : M.size (C zeroPZeroBSixthScale) ≤ 2 ^ 736 := by
    change coefficientAbsSum (C _) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [zeroPZeroBSixthScale]
  have hList : M.size (polynomialOfCoefficients zeroPZeroBLeftCoefficients) ≤ 2 ^ 33 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  unfold zeroPZeroBSixthFactor
  have h₁ := mul_size hScale (pow_size X_size 24)
  have h₂ := mul_size h₁ (pow_size lower_size 52)
  have h₃ := mul_size h₂ (pow_size upper_size 36)
  have h₄ := mul_size h₃ (pow_size diagonal_size 24)
  have h₅ := mul_size h₄ (pow_size determinant_size 4)
  exact (mul_size h₅ hList).trans (by norm_num)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem zeroPZeroBExpectedEighth_size :
    coefficientAbsSum (zeroPZeroBEighthFactor * polynomialOfCoefficients zeroPZeroBRightCoefficients) ≤ 2 ^ 1264 := by
  have hScale : M.size (C zeroPZeroBEighthScale) ≤ 2 ^ 1026 := by
    change coefficientAbsSum (C _) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [zeroPZeroBEighthScale]
  have hList : M.size (polynomialOfCoefficients zeroPZeroBRightCoefficients) ≤ 2 ^ 48 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  unfold zeroPZeroBEighthFactor
  have h₁ := mul_size hScale (pow_size X_size 33)
  have h₂ := mul_size h₁ (pow_size lower_size 73)
  have h₃ := mul_size h₂ (pow_size upper_size 49)
  have h₄ := mul_size h₃ (pow_size diagonal_size 33)
  have h₅ := mul_size h₄ (pow_size determinant_size 5)
  exact (mul_size h₅ hList).trans (by norm_num)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
