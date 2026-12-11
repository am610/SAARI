import SaariVerification.CoefficientMagnitude
import SaariVerification.RectangleCheckerboardParameter

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private noncomputable abbrev M := CoefficientMagnitude.integerPolynomial

private theorem X_size : M.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X

private theorem pow_size (p : ℤ[X]) (b n : ℕ) (hp : M.size p ≤ b) : M.size (p ^ n) ≤ b ^ n := by
  calc
    M.size (p ^ n) ≤ M.size p ^ n := M.pow_le p n
    _ ≤ b ^ n := Nat.pow_le_pow_left hp n

theorem rectangleSquareFactor_size : M.size rectangleSquareFactor ≤ 4 := by
  unfold rectangleSquareFactor
  refine (M.sub_le _ _).trans ?_
  exact Nat.add_le_add ((M.add _ _).trans (Nat.add_le_add
    (pow_size X 1 2 X_size)
    ((M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 2) X_size)))) M.one

theorem rectangleQuarticFactor_size : M.size rectangleQuarticFactor ≤ 8 := by
  have hPow (n : ℕ) : M.size ((X : ℤ[X]) ^ n) ≤ 1 := by
    simpa only [one_pow] using pow_size X 1 n X_size
  have hTwoPow (n : ℕ) : M.size (2 * (X : ℤ[X]) ^ n) ≤ 2 :=
    (M.mul _ _).trans (by simpa using Nat.mul_le_mul (M.natCast_le 2) (hPow n))
  unfold rectangleQuarticFactor
  refine (M.add _ _).trans (Nat.add_le_add ?_ M.one)
  refine (M.add _ _).trans (Nat.add_le_add ?_ ((M.mul _ _).trans (by simpa using Nat.mul_le_mul (M.natCast_le 2) X_size)))
  refine (M.add _ _).trans (Nat.add_le_add ?_ (hTwoPow 2))
  exact (M.sub_le _ _).trans (Nat.add_le_add (hPow 4) (hTwoPow 3))

private theorem diagonal_size : M.size ((X : ℤ[X]) ^ 2 + 1) ≤ 2 :=
  (M.add _ _).trans (Nat.add_le_add (pow_size X 1 2 X_size) M.one)

private theorem lower_size : M.size ((X : ℤ[X]) - 1) ≤ 2 := (M.sub_le _ _).trans (Nat.add_le_add X_size M.one)

private theorem upper_size : M.size ((X : ℤ[X]) + 1) ≤ 2 := (M.add _ _).trans (Nat.add_le_add X_size M.one)

theorem checkerboardVelocityDenominator_size : M.size checkerboardVelocityDenominator ≤ 49152 := by
  have hDiag : M.size (((X : ℤ[X]) ^ 2 + 1) ^ 4) ≤ 2 ^ 4 :=
    pow_size (X ^ 2 + 1) 2 4 diagonal_size
  unfold checkerboardVelocityDenominator
  have hA := (M.mul _ _).trans (Nat.mul_le_mul (M.natCast_le 24) X_size)
  have hB := (M.mul _ _).trans (Nat.mul_le_mul hA rectangleSquareFactor_size)
  have hC := (M.mul _ _).trans (Nat.mul_le_mul hB rectangleQuarticFactor_size)
  have hE := (M.mul _ _).trans (Nat.mul_le_mul hC hDiag)
  have hF := (M.mul _ _).trans (Nat.mul_le_mul hE lower_size)
  exact (M.mul _ _).trans (Nat.mul_le_mul hF upper_size)

theorem checkerboardScaledPSquare_size : M.size checkerboardScaledPSquare ≤ (2 ^ 14 : ℕ) ^ 2 := by
  unfold checkerboardScaledPSquare
  have hCoeffs : M.size (polynomialOfCoefficients pZeroCriticalParameterCoefficients) ≤ 200 := by
    exact (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  have hA := (M.mul _ _).trans (Nat.mul_le_mul hCoeffs lower_size)
  have hB : M.size (((X : ℤ[X]) + 1) ^ 3) ≤ 2 ^ 3 :=
    pow_size (X + 1) 2 3 upper_size
  have hC := (M.mul _ _).trans (Nat.mul_le_mul hA hB)
  exact (M.mul _ _).trans ((Nat.mul_le_mul checkerboardVelocityDenominator_size hC).trans (by decide))

theorem checkerboardScaledQSquare_size : M.size checkerboardScaledQSquare ≤ (2 ^ 13 : ℕ) ^ 2 := by
  unfold checkerboardScaledQSquare
  have hCoeffs : M.size (polynomialOfCoefficients qZeroCriticalParameterCoefficients) ≤ 248 := by
    exact (coefficientAbsSum_polynomialOfCoefficients_le _).trans (by decide)
  have hRaw : M.size (4 * X * polynomialOfCoefficients qZeroCriticalParameterCoefficients) ≤ 4 * 248 :=
    (M.mul _ _).trans (Nat.mul_le_mul ((M.mul _ _).trans (by simpa using Nat.mul_le_mul (M.natCast_le 4) X_size)) hCoeffs)
  apply (M.mul _ _).trans
  rw [M.neg]
  exact (Nat.mul_le_mul checkerboardVelocityDenominator_size hRaw).trans (by decide)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
