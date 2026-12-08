import SaariVerification.FiniteTriangleJetCalculator

namespace SaariVerification.TriangleJetCoefficients

open scoped BigOperators

/-- Coefficient of the product of the exterior plus and minus positions. -/
def exteriorSquaredCoeff {R : Type*} [CommRing R] (P : TriangleJetCoefficients R)
    (i : Fin 3) (j : ℕ) : R :=
  powerSeriesConvolutionCoeff (fun k => 4 * P.wPlus k - P.x i k)
    (fun k => 4 * P.wMinus k - if 2 ≤ k then P.y i (k - 2) else 0) j

/-- Separate the second exterior reciprocal into the three contributions
of the squared position coefficients. -/
theorem exteriorReciprocalStepWith_second {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (P Q : TriangleJetCoefficients R) (i : Fin 3) :
    exteriorReciprocalStepWith C P Q 1 i =
      (-C.half * P.e i 0) * (exteriorSquaredCoeff Q i 0 * (P.e i 1 * P.e i 1)) +
      (-C.half * P.e i 0) * (exteriorSquaredCoeff Q i 2 * (P.e i 0 * P.e i 0)) +
      (-C.half * P.e i 0) * (exteriorSquaredCoeff Q i 1 *
        (P.e i 0 * P.e i 1 + P.e i 1 * P.e i 0)) := by
  change -C.half * P.e i 0 *
    (exteriorSquaredCoeff Q i 0 * (∑ k ∈ Finset.range 1, P.e i (k + 1) * P.e i (1 - k)) +
      exteriorSquaredCoeff Q i 2 * P.e i 0 ^ 2 +
      ∑ k ∈ Finset.range 1,
        exteriorSquaredCoeff Q i (k + 1) * powerSeriesConvolutionCoeff (P.e i) (P.e i) (1 - k)) = _
  simp only [Finset.sum_range_one, zero_add, Nat.sub_zero, powerSeriesConvolutionCoeff,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, pow_two]
  ring

end SaariVerification.TriangleJetCoefficients
