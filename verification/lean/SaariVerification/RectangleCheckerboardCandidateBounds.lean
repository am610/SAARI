import SaariVerification.RectangleCheckerboardParameterBounds
import SaariVerification.RectangleCheckerboardRemainders

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private noncomputable abbrev M := CoefficientMagnitude.integerPolynomial

private theorem bound_mul {p q : ℤ[X]} {a b : ℕ} (hp : M.size p ≤ a) (hq : M.size q ≤ b) :
    M.size (p * q) ≤ a * b := (M.mul p q).trans (Nat.mul_le_mul hp hq)

private theorem bound_pow {p : ℤ[X]} {a : ℕ} (hp : M.size p ≤ a) (n : ℕ) :
    M.size (p ^ n) ≤ a ^ n := (M.pow_le p n).trans (Nat.pow_le_pow_left hp n)

private theorem x_size : M.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X

private theorem lower_size : M.size ((X : ℤ[X]) - 1) ≤ 2 := (M.sub_le _ _).trans (Nat.add_le_add x_size M.one)

private theorem upper_size : M.size ((X : ℤ[X]) + 1) ≤ 2 := (M.add _ _).trans (Nat.add_le_add x_size M.one)

private theorem diagonal_size : M.size ((X : ℤ[X]) ^ 2 + 1) ≤ 2 :=
  (M.add _ _).trans (Nat.add_le_add (bound_pow x_size 2) M.one)

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem checkerboardExpectedSixth_size :
    coefficientAbsSum (checkerboardSixthFactor * polynomialOfCoefficients checkerboardSixthCoefficients) ≤ 2 ^ 878 := by
  let z : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 25 * 24 ^ 6 / (384 * 720)
  have hScale : M.size (C z) ≤ 2 ^ 742 := by
    change coefficientAbsSum (C z) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [z]
  have hList : M.size (polynomialOfCoefficients checkerboardSixthCoefficients) ≤ 2 ^ 23 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  change M.size (C z * X ^ 25 * (X - 1) ^ 25 * (X + 1) ^ 27 * (X ^ 2 + 1) ^ 41 *
    rectangleSquareFactor ^ 4 * rectangleQuarticFactor ^ 4 * polynomialOfCoefficients checkerboardSixthCoefficients) ≤ _
  have h₁ := bound_mul hScale (bound_pow x_size 25)
  have h₂ := bound_mul h₁ (bound_pow lower_size 25)
  have h₃ := bound_mul h₂ (bound_pow upper_size 27)
  have h₄ := bound_mul h₃ (bound_pow diagonal_size 41)
  have h₅ := bound_mul h₄ (bound_pow rectangleSquareFactor_size 4)
  have h₆ := bound_mul h₅ (bound_pow rectangleQuarticFactor_size 4)
  exact (bound_mul h₆ hList).trans (by norm_num)

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem checkerboardExpectedEighth_size :
    coefficientAbsSum (checkerboardEighthFactor * polynomialOfCoefficients checkerboardEighthCoefficients) ≤ 2 ^ 1222 := by
  let z : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 35 * 24 ^ 8 / (12288 * 40320)
  have hScale : M.size (C z) ≤ 2 ^ 1033 := by
    change coefficientAbsSum (C z) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [z]
  have hList : M.size (polynomialOfCoefficients checkerboardEighthCoefficients) ≤ 2 ^ 37 :=
    (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  change M.size (C z * X ^ 34 * (X - 1) ^ 34 * (X + 1) ^ 36 * (X ^ 2 + 1) ^ 55 *
    rectangleSquareFactor ^ 6 * rectangleQuarticFactor ^ 5 * polynomialOfCoefficients checkerboardEighthCoefficients) ≤ _
  have h₁ := bound_mul hScale (bound_pow x_size 34)
  have h₂ := bound_mul h₁ (bound_pow lower_size 34)
  have h₃ := bound_mul h₂ (bound_pow upper_size 36)
  have h₄ := bound_mul h₃ (bound_pow diagonal_size 55)
  have h₅ := bound_mul h₄ (bound_pow rectangleSquareFactor_size 6)
  have h₆ := bound_mul h₅ (bound_pow rectangleQuarticFactor_size 5)
  exact (bound_mul h₆ hList).trans (by norm_num)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
