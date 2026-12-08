import SaariVerification.FiniteTriangleGoldenPackedPotentialPrefixThroughTwo
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge0
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge1
import SaariVerification.FiniteTriangleGoldenPackedPotentialInner3Edge2
import SaariVerification.FiniteTriangleGoldenPackedSpecialization
namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open TriangleJetCoefficients
open scoped SparseJet

set_option maxRecDepth 55000
set_option maxHeartbeats 46000000

theorem secondPotential_eq_recorded :
    (calculateWith scalars seed 3).potentialCoeff 2 = recordedPotential := by
  rw [← potentialCoeff_stepWith_eq_of_prefix scalars seed coefficients 2 agreesThroughTwo]
  change (checkedStep 2).potentialCoeff 2 = _
  have hE (i : Fin 3) : (checkedStep 2).e i 2 = coefficients.e i 2 := rfl
  simp only [potentialCoeff, Nat.reduceAdd, Fin.sum_univ_three, inner3_0_checked, inner3_1_checked,
    inner3_2_checked, hE]
  decide +kernel

theorem evaluatePhysical_recordedSecondPotential {K : Type*} [Field K] [CharZero K]
    (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    let x := triangleColumnFromDifferences (1 : K) φ
    TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - φ, φ - 2] q →
      evaluatePhysical φ q h ℓ hφ recordedPotential =
        (TriangleJetCoefficients.calculate
          (TriangleJetSeed.ofConic x x ![1, 1 - φ, φ - 2] q h ℓ) 3).potentialCoeff 2 := by
  intro x hGeom
  rw [← secondPotential_eq_recorded]
  exact evaluatePhysical_potentialCoeff φ q h ℓ hφ 2 hGeom

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
