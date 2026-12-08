import SaariVerification.FiniteTriangleJetCalculator

namespace SaariVerification.TriangleJetCoefficients

open scoped BigOperators

private theorem cubeCoeffZero {R : Type*} [CommRing R] (a : ℕ → R) :
    powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff a a) a 0 = a 0 ^ 3 := by
  simp only [powerSeriesConvolutionCoeff, zero_add, Finset.sum_range_one, Nat.sub_zero]
  ring

private theorem cubeCoeffOne {R : Type*} [CommRing R] (a : ℕ → R) :
    powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff a a) a 1 =
      3 * a 0 ^ 2 * a 1 := by
  simp only [powerSeriesConvolutionCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, zero_add]
  ring

private theorem cubeCoeffTwo {R : Type*} [CommRing R] (a : ℕ → R) :
    powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff a a) a 2 =
      3 * a 0 ^ 2 * a 2 + 3 * a 0 * a 1 ^ 2 := by
  simp only [powerSeriesConvolutionCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero, zero_add]
  ring

/-- Inner degree-two force using the expanded coefficients of the reciprocal cubes. -/
def thirdInnerForce {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (v : Fin 3 → ℕ → R) (i : Fin 3) : R :=
  triangleWeightedForce (fun e => 3 * P.r e 0 ^ 2 * P.r e 2 + 3 * P.r e 0 * P.r e 1 ^ 2) (fun a => v a 0) i +
    triangleWeightedForce (fun e => 3 * P.r e 0 ^ 2 * P.r e 1) (fun a => v a 1) i +
    triangleWeightedForce (fun e => P.r e 0 ^ 3) (fun a => v a 2) i

private def recurrenceInnerForceTwo {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (v : Fin 3 → ℕ → R) (i : Fin 3) : R :=
  ∑ l ∈ Finset.range 3, triangleWeightedForce
    (fun e => powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff (P.r e) (P.r e)) (P.r e) (2 - l))
    (fun a => v a l) i

private theorem recurrenceInnerForceTwo_eq {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (v : Fin 3 → ℕ → R) (i : Fin 3) : recurrenceInnerForceTwo P v i = thirdInnerForce P v i := by
  simp only [recurrenceInnerForceTwo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
    zero_add, cubeCoeffZero, cubeCoeffOne, cubeCoeffTwo, thirdInnerForce]

/-- Exterior degree-one force on the minus column. -/
def thirdExteriorForce {R : Type*} [CommRing R] (P : TriangleJetCoefficients R) (i : Fin 3) : R :=
  (4 * P.wMinus 0) * (3 * P.e i 0 ^ 2 * P.e i 1) + (4 * P.wMinus 1) * P.e i 0 ^ 3

private def recurrenceExteriorForceOne {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (i : Fin 3) : R :=
  powerSeriesConvolutionCoeff (fun k => 4 * P.wMinus k - if 2 ≤ k then P.y i (k - 2) else 0)
    (powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff (P.e i) (P.e i)) (P.e i)) 1

private theorem recurrenceExteriorForceOne_eq {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (i : Fin 3) : recurrenceExteriorForceOne P i = thirdExteriorForce P i := by
  change (∑ l ∈ Finset.range 2, (4 * P.wMinus l - if 2 ≤ l then P.y i (l - 2) else 0) *
    powerSeriesConvolutionCoeff (powerSeriesConvolutionCoeff (P.e i) (P.e i)) (P.e i) (1 - l)) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, zero_add,
    show ¬ 2 ≤ (0 : ℕ) by decide, show ¬ 2 ≤ (1 : ℕ) by decide, if_false, sub_zero,
    cubeCoeffZero, cubeCoeffOne, thirdExteriorForce]

theorem stepWith_third_x {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (i : Fin 3) :
    (stepWith C S P 2).x i 3 = thirdInnerForce P P.x i * C.plus 3 := by
  change (recurrenceInnerForceTwo P P.x i + 0) * C.plus 3 = _
  rw [add_zero, recurrenceInnerForceTwo_eq]

theorem stepWith_third_y {R : Type*} [CommRing R] (C : TriangleJetScalars R) (S : TriangleJetSeed R)
    (P : TriangleJetCoefficients R) (i : Fin 3) :
    (stepWith C S P 2).y i 3 =
      (thirdInnerForce P P.y i + (thirdExteriorForce P i - (∑ k, thirdExteriorForce P k) * C.third)) *
        C.minus 3 := by
  change (recurrenceInnerForceTwo P P.y i +
    (recurrenceExteriorForceOne P i - (∑ k, recurrenceExteriorForceOne P k) * C.third)) * C.minus 3 = _
  simp only [recurrenceInnerForceTwo_eq, recurrenceExteriorForceOne_eq]

end SaariVerification.TriangleJetCoefficients
