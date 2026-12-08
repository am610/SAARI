import SaariVerification.RectangleMixedRemainderValues
import SaariVerification.RectangleCheckerboardParameterBounds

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

private theorem determinant_size : M.size (polynomialOfCoefficients mixedSingularLeftCoefficients) ≤ 2 ^ 21 :=
  (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)

theorem mixedVelocityDenominator_size : coefficientAbsSum mixedVelocityDenominator ≤ 2 ^ 39 := by
  unfold mixedVelocityDenominator
  have h₁ := mul_size (M.natCast_le 400) X_size
  have h₂ := mul_size h₁ lower_size
  have h₃ := mul_size h₂ upper_size
  have h₄ := mul_size h₃ (pow_size diagonal_size 7)
  exact (mul_size h₄ determinant_size).trans (by decide)

theorem mixedBSquare_size : coefficientAbsSum mixedScaledBSquare ≤ (2 ^ 35) ^ 2 := by
  unfold mixedScaledBSquare mixedBScaleNumerator
  have hB : M.size (polynomialOfCoefficients mixedSingularRightCoefficients) ≤ 2 ^ 20 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  have h₁ := mul_size (M.natCast_le 64) (pow_size X_size 6)
  have h₂ := mul_size h₁ (pow_size diagonal_size 5)
  exact (mul_size mixedVelocityDenominator_size (mul_size h₂ hB)).trans (by decide)

theorem mixedPSquare_size : coefficientAbsSum mixedScaledPSquare ≤ (2 ^ 37) ^ 2 := by
  unfold mixedScaledPSquare mixedPScaleNumerator
  have hP : M.size (polynomialOfCoefficients mixedCramerPNumeratorCoefficients) ≤ 2 ^ 29 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  have h₁ := mul_size (mul_size (M.natCast_le 2) rectangleSquareFactor_size) rectangleQuarticFactor_size
  exact (mul_size mixedVelocityDenominator_size (mul_size h₁ hP)).trans (by decide)

theorem mixedQSquare_size : coefficientAbsSum mixedScaledQSquare ≤ (2 ^ 37) ^ 2 := by
  unfold mixedScaledQSquare mixedQScaleNumerator
  have hQ : M.size (polynomialOfCoefficients mixedCramerQNumeratorCoefficients) ≤ 2 ^ 30 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  have h₁ := mul_size rectangleSquareFactor_size rectangleQuarticFactor_size
  exact (mul_size mixedVelocityDenominator_size (mul_size h₁ hQ)).trans (by decide)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
theorem mixedExpectedSixth_size :
    coefficientAbsSum (mixedSixthFactor * polynomialOfCoefficients mixedRemainderLeftCoefficients) ≤ 2 ^ 1040 := by
  have hScale : M.size (C mixedSixthScale) ≤ 2 ^ 773 := by
    change coefficientAbsSum (C _) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [mixedSixthScale]
  have hList : M.size (polynomialOfCoefficients mixedRemainderLeftCoefficients) ≤ 2 ^ 69 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  unfold mixedSixthFactor
  have h₁ := mul_size hScale (pow_size X_size 42)
  have h₂ := mul_size h₁ (pow_size lower_size 24)
  have h₃ := mul_size h₂ (pow_size upper_size 24)
  have h₄ := mul_size h₃ (pow_size diagonal_size 53)
  have h₅ := mul_size h₄ (pow_size determinant_size 4)
  have h₆ := mul_size h₅ (pow_size rectangleSquareFactor_size 2)
  have h₇ := mul_size h₆ (pow_size rectangleQuarticFactor_size 2)
  exact (mul_size h₇ hList).trans (by norm_num)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
theorem mixedExpectedEighth_size :
    coefficientAbsSum (mixedEighthFactor * polynomialOfCoefficients mixedRemainderRightCoefficients) ≤ 2 ^ 1440 := by
  have hScale : M.size (C mixedEighthScale) ≤ 2 ^ 1076 := by
    change coefficientAbsSum (C _) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [mixedEighthScale]
  have hList : M.size (polynomialOfCoefficients mixedRemainderRightCoefficients) ≤ 2 ^ 106 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  unfold mixedEighthFactor
  have h₁ := mul_size hScale (pow_size X_size 57)
  have h₂ := mul_size h₁ (pow_size lower_size 33)
  have h₃ := mul_size h₂ (pow_size upper_size 33)
  have h₄ := mul_size h₃ (pow_size diagonal_size 70)
  have h₅ := mul_size h₄ (pow_size determinant_size 5)
  have h₆ := mul_size h₅ (pow_size rectangleSquareFactor_size 2)
  have h₇ := mul_size h₆ (pow_size rectangleQuarticFactor_size 2)
  exact (mul_size h₇ hList).trans (by norm_num)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
