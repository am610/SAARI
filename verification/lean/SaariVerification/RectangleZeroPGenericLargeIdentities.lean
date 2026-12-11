import SaariVerification.RectangleZeroPGenericLargeData

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates CoefficientList GenericLargeWitness

private def subtractOneRows (rows : List (List ℤ)) : List (List ℤ) :=
  intAdd [-1] (rows.headD []) :: rows.tail

private theorem subtractOneRows_eq (rows : List (List ℤ)) :
    bivariateOfCoefficientRows (subtractOneRows rows) = bivariateOfCoefficientRows rows - 1 := by
  cases rows with
  | nil =>
    norm_num [subtractOneRows, intAdd, CoefficientList.add, bivariateOfCoefficientRows, polynomialOfCoefficients]
  | cons row rows =>
    change C (polynomialOfCoefficients (intAdd [-1] row)) + X * bivariateOfCoefficientRows rows =
      (C (polynomialOfCoefficients row) + X * bivariateOfCoefficientRows rows) - 1
    rw [polynomialOfCoefficients_intAdd, C_add]
    have h : polynomialOfCoefficients ([-1] : List ℤ) = -1 := by norm_num [polynomialOfCoefficients]
    rw [h, map_neg, map_one]
    ring

private theorem constantRows (a : List ℤ) :
    bivariateOfCoefficientRows [a] = C (polynomialOfCoefficients a) := by
  simp [bivariateOfCoefficientRows, polynomialOfCoefficients]

private def largeReplayBase : ℤ := 2 ^ 240

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 12000 in
private theorem jointProduct :
    bivariateOfCoefficientRows sixthMultiplier * pZeroGenericSixthPolynomial +
      bivariateOfCoefficientRows tenthMultiplier * pZeroGenericTenthPolynomial =
        bivariateOfCoefficientRows jointTerminal :=
  bivariate_two_product_eq_of_replay sixthMultiplier pZeroGenericSixthRows
    tenthMultiplier pZeroGenericTenthRows jointTerminal 7 4 3 8 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    largeReplayBase (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 12000 in
private theorem jointLift :
    C pZeroLargeParameterPolynomial * bivariateOfCoefficientRows jointDivisor +
      101 * bivariateOfCoefficientRows jointQuotient = bivariateOfCoefficientRows jointTerminal - 1 := by
  have h := bivariate_two_product_eq_of_replay [pZeroLargeParameterCoefficients] jointDivisor
    [[101]] jointQuotient (subtractOneRows jointTerminal) 0 11 0 11 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    largeReplayBase (by decide) (by decide +kernel) (by decide +kernel)
  rw [subtractOneRows_eq, constantRows, constantRows, ← pZeroLargeParameterPolynomial_eq] at h
  have h101 : C (polynomialOfCoefficients ([101] : List ℤ)) = (101 : ℤ[X][X]) := by
    norm_num [polynomialOfCoefficients]
    exact map_ofNat (C : ℤ[X] →+* ℤ[X][X]) 101
  rwa [h101] at h

/-- This exact identity becomes Bézout's identity modulo the degree-347
parameter polynomial and the prime 101. -/
theorem zeroP_generic_large_bezout_lift :
    bivariateOfCoefficientRows sixthMultiplier * pZeroGenericSixthPolynomial +
      bivariateOfCoefficientRows tenthMultiplier * pZeroGenericTenthPolynomial =
        1 + C pZeroLargeParameterPolynomial * bivariateOfCoefficientRows jointDivisor +
          101 * bivariateOfCoefficientRows jointQuotient := by
  rw [jointProduct]
  linear_combination -jointLift

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 12000 in
private theorem leadingProduct :
    polynomialOfCoefficients (leadingInverse.headD []) * (pZeroGenericSixthPolynomial.coeff 4) =
      polynomialOfCoefficients (leadingTerminal.headD []) := by
  have h := bivariate_two_product_eq_of_replay leadingInverse [pZeroGenericSixthRows.getD 4 []]
    [] [] leadingTerminal 0 0 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    largeReplayBase (by decide) (by decide +kernel) (by decide +kernel)
  change bivariateOfCoefficientRows [leadingInverse.headD []] *
      bivariateOfCoefficientRows [pZeroGenericSixthRows.getD 4 []] +
      bivariateOfCoefficientRows [] * bivariateOfCoefficientRows [] =
        bivariateOfCoefficientRows [leadingTerminal.headD []] at h
  rw [constantRows, constantRows, constantRows,
    show bivariateOfCoefficientRows ([] : List (List ℤ)) = 0 from rfl, zero_mul, add_zero, ← C_mul] at h
  rw [pZeroGenericSixthPolynomial, coeff_bivariateOfCoefficientRows]
  exact C_injective h

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 12000 in
private theorem leadingLift :
    pZeroLargeParameterPolynomial * polynomialOfCoefficients (leadingDivisor.headD []) +
      101 * polynomialOfCoefficients (leadingQuotient.headD []) =
        polynomialOfCoefficients (leadingTerminal.headD []) - 1 := by
  have h := bivariate_two_product_eq_of_replay [pZeroLargeParameterCoefficients] leadingDivisor
    [[101]] leadingQuotient (subtractOneRows leadingTerminal) 0 0 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    largeReplayBase (by decide) (by decide +kernel) (by decide +kernel)
  rw [subtractOneRows_eq] at h
  change bivariateOfCoefficientRows [pZeroLargeParameterCoefficients] *
      bivariateOfCoefficientRows [leadingDivisor.headD []] +
      bivariateOfCoefficientRows [[101]] * bivariateOfCoefficientRows [leadingQuotient.headD []] =
        bivariateOfCoefficientRows [leadingTerminal.headD []] - 1 at h
  simp only [constantRows, ← pZeroLargeParameterPolynomial_eq, ← C_mul, ← C_add, ← C_1, ← C_sub] at h
  have h101 : polynomialOfCoefficients ([101] : List ℤ) = (101 : ℤ[X]) := by
    norm_num [polynomialOfCoefficients]
  rw [h101] at h
  exact C_injective h

/-- The coefficient of the fourth ratio power is a unit in the
prime-101 parameter quotient. -/
theorem zeroP_generic_large_leading_lift :
    polynomialOfCoefficients (leadingInverse.headD []) * (pZeroGenericSixthPolynomial.coeff 4) =
      1 + pZeroLargeParameterPolynomial * polynomialOfCoefficients (leadingDivisor.headD []) +
        101 * polynomialOfCoefficients (leadingQuotient.headD []) := by
  rw [leadingProduct]
  linear_combination -leadingLift

end SaariVerification.NewtonianTrajectory.RectangleCertificate
