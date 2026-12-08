import SaariVerification.RectangleMixedSamplePolynomials
import SaariVerification.RectangleMixedSampleRecurrence
import SaariVerification.RectangleRecurrenceBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates RectangleCoefficientState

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

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem mixedSeventhSampleExpected_size (i : Fin 4) : coefficientAbsSum (mixedSeventhSampleExpected i) ≤ 2 ^ 981 := by
  have hScale : M.size (C mixedSeventhSampleScale) ≤ 2 ^ 882 := by
    change coefficientAbsSum (C _) ≤ _
    rw [coefficientAbsSum_C]
    norm_num [mixedSeventhSampleScale]
  have hList : M.size (polynomialOfCoefficients (mixedSeventhSampleCoefficients i)) ≤ 2 ^ 20 := by
    apply (coefficientAbsSum_polynomialOfCoefficients_le _).trans
    fin_cases i <;> decide
  unfold mixedSeventhSampleExpected mixedSeventhSampleFactor
  have h₁ := mul_size hScale (pow_size X_size 42)
  have h₂ := mul_size h₁ (pow_size lower_size 27)
  have h₃ := mul_size h₂ (pow_size upper_size 27)
  have h₄ := mul_size h₃ (pow_size diagonal_size 25)
  exact (mul_size h₄ hList).trans (by norm_num)

def mixedSampleScalarBounds : ScalarMagnitudeBounds := ⟨2 ^ 32, 2 ^ 32, 2 ^ 96, 2 ^ 92, 2 ^ 64⟩

def mixedSampleInertiaBound : ℕ :=
  inertiaMagnitudeBound mixedSampleScalarBounds.denominator (computeMagnitudeBounds mixedSampleScalarBounds 2 64 7) 7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem mixedSeventhSampleIntegerPolynomial_size (i : Fin 4) :
    coefficientAbsSum (mixedSeventhSampleIntegerPolynomial i) ≤ mixedSampleInertiaBound := by
  let a : ℤ[X] := 1 - X ^ 2
  let b : ℤ[X] := 2 * X
  let β := b ^ 3
  let B : ℤ[X] := mixedSampleB i
  let P : ℤ[X] := mixedSampleP i
  let Q : ℤ[X] := mixedSampleQ i
  let v := rectangleInitialVelocity a b (β * B) (-a ^ 3 * B) (β * P) (β * Q)
  let c := scalarsWithForce integerClearedScalars (β ^ 2)
  have ha : M.size a ≤ 2 := (M.sub_le _ _).trans (Nat.add_le_add M.one (pow_size X_size 2))
  have hb : M.size b ≤ 2 := mul_size (M.natCast_le 2) X_size
  have hβ : M.size β ≤ 8 := pow_size hb 3
  have hB : M.size B ≤ 2 := by
    change coefficientAbsSum (C (mixedSampleB i)) ≤ _
    rw [coefficientAbsSum_C]
    fin_cases i <;> decide
  have hP : M.size P ≤ 2 := by
    change coefficientAbsSum (C (mixedSampleP i)) ≤ _
    rw [coefficientAbsSum_C]
    fin_cases i <;> decide
  have hQ : M.size Q ≤ 2 := by
    change coefficientAbsSum (C (mixedSampleQ i)) ≤ _
    rw [coefficientAbsSum_C]
    fin_cases i <;> decide
  have hx (j : Fin 4) : M.size (rectangleX a j) ≤ 2 := by fin_cases j <;> simp [rectangleX, M.neg, ha]
  have hy (j : Fin 4) : M.size (rectangleY b j) ≤ 2 := by fin_cases j <;> simp [rectangleY, M.neg, hb]
  have he (j : Fin 4) : M.size (rectangleSign j) ≤ 1 := by fin_cases j <;> simp [rectangleSign, M.neg, M.one]
  have hPos (j : Fin 2) (k : Fin 4) : M.size (rectangleInitialPosition a b j k) ≤ 2 := by
    fin_cases j <;> first | exact hx k | exact hy k
  have hVel (j : Fin 2) (k : Fin 4) : M.size (v j k) ≤ 64 := by
    fin_cases j
    · change M.size ((β * B) * rectangleY b k + (β * P) * rectangleSign k) ≤ _
      exact (M.add _ _).trans ((Nat.add_le_add (mul_size (mul_size hβ hB) (hy k))
        (mul_size (mul_size hβ hP) (he k))).trans (by decide))
    · change M.size ((-a ^ 3 * B) * rectangleX a k + (β * Q) * rectangleSign k) ≤ _
      have hNeg : M.size (-a ^ 3) ≤ 8 := by rw [M.neg]; exact pow_size ha 3
      exact (M.add _ _).trans ((Nat.add_le_add (mul_size (mul_size hNeg hB) (hx k))
        (mul_size (mul_size hβ hQ) (he k))).trans (by decide))
  obtain ⟨hDen, hHalf, hInitial, hCube, hStep⟩ := integerClearedScalars_size
  have hInitial' (i j : Fin 4) : M.size (c.initialInverseCube i j) ≤ mixedSampleScalarBounds.initialCube :=
    (mul_size (pow_size hβ 2) (hInitial i j)).trans (by decide)
  change M.size ((computeClearedTable denominator (rectangleInitialPosition a b) v c 7).toState.clearedInertiaCoefficient
    denominator 7) ≤ _
  rw [computeClearedTable_toState]
  exact clearedInertiaCoefficient_magnitude_le M mixedSampleScalarBounds denominator _ v c 2 64 hDen hPos hVel
    hInitial' hHalf hCube hStep 7

end SaariVerification.NewtonianTrajectory.RectangleCertificate
