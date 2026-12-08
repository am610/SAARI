import SaariVerification.FiniteTriangleGoldenPackedSecondPotential
import SaariVerification.FiniteTriangleGoldenPackedSecondClearChecked

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open scoped SparseJet

/-- The checked golden normalization evaluates to the physical second
potential after clearing the scale and slope denominators. -/
theorem evaluate_normalizedSecondPotential {K : Type*} [Field K] [CharZero K]
    (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) (hh : h ≠ 0) :
    let x := triangleColumnFromDifferences (1 : K) φ
    TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - φ, φ - 2] q →
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom q) h) ℓ)
          (goldenSecondPotentialNormalizationPolynomial φ true) =
        h ^ 7 * goldenConicDenominator (1 / 3 : K) φ q ^ 14 *
          (TriangleJetCoefficients.calculate
            (TriangleJetSeed.ofConic x x ![1, 1 - φ, φ - 2] q h ℓ) 3).potentialCoeff 2 := by
  intro x hGeom
  have hφ' : φ ^ 2 = φ + 1 := by linear_combination hφ
  have hd : goldenConicDenominator (1 / 3 : K) φ q ≠ 0 :=
    (goldenConic_parameters φ q hφ hGeom).2.2.2.2
  rw [← goldenSecondPotentialNormalizationPolynomial_eq φ hφ',
    ← evaluatePhysical_normalizedPackedSecondPotential φ q h ℓ hφ,
    ← clearedRecordedPotential_eq_normalized,
    evaluatePhysical_clearedRecordedPotential φ q h ℓ hφ hh hd,
    evaluatePhysical_recordedSecondPotential φ q h ℓ hφ hGeom]

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
