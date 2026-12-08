import SaariVerification.FiniteTriangleJetCalculator

namespace SaariVerification.TriangleJetCoefficients

open scoped BigOperators

/-- Coefficient of the product of the two inner position differences. -/
def innerSquaredCoeff {R : Type*} [CommRing R] (P : TriangleJetCoefficients R) (i : Fin 3) (j : ℕ) : R :=
  powerSeriesConvolutionCoeff (fun k => triangleCircularDifferences (fun a => P.x a k) i)
    (fun k => triangleCircularDifferences (fun a => P.y a k) i) j

/-- Separate the third inner reciprocal into four polynomial products. -/
theorem innerReciprocalStepWith_third {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (P Q : TriangleJetCoefficients R) (i : Fin 3) :
    innerReciprocalStepWith C P Q 2 i =
      (-C.half * P.r i 0) * (innerSquaredCoeff Q i 0 * (P.r i 1 * P.r i 2 + P.r i 2 * P.r i 1)) +
      (-C.half * P.r i 0) * (innerSquaredCoeff Q i 3 * (P.r i 0 * P.r i 0)) +
      (-C.half * P.r i 0) * (innerSquaredCoeff Q i 1 *
        (P.r i 0 * P.r i 2 + P.r i 1 * P.r i 1 + P.r i 2 * P.r i 0)) +
      (-C.half * P.r i 0) * (innerSquaredCoeff Q i 2 * (P.r i 0 * P.r i 1 + P.r i 1 * P.r i 0)) := by
  change -C.half * P.r i 0 *
    (innerSquaredCoeff Q i 0 * (∑ k ∈ Finset.range 2, P.r i (k + 1) * P.r i (2 - k)) +
      innerSquaredCoeff Q i 3 * P.r i 0 ^ 2 +
      ∑ k ∈ Finset.range 2,
        innerSquaredCoeff Q i (k + 1) * powerSeriesConvolutionCoeff (P.r i) (P.r i) (2 - k)) = _
  simp only [powerSeriesConvolutionCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub, pow_two]
  ring

end SaariVerification.TriangleJetCoefficients
