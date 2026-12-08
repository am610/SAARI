import SaariVerification.FiniteTriangleGoldenPhysicalOrder3
import SaariVerification.FiniteTriangleGoldenPhysicalOrder4
import SaariVerification.FiniteTriangleGoldenPhysicalOrder5

namespace SaariVerification

open TriangleCoefficient GoldenNumeratorSlopeChecks.BoundedGrid

theorem terminalGoldenRecordedJetAgreement : TerminalRecordedJetAgreement false := by
  intro i
  fin_cases i
  · exact terminalGoldenSecondAgreement
  · exact order3_agreement
  · exact order4_agreement
  · exact order5_agreement

/-- At every admissible golden seed at least one physical potential jet
of orders two through five is nonzero. -/
theorem goldenPhysicalJets_no_common_zero {K : Type} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i : Fin 4, (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
      (i.val+3)).potentialCoeff (i.val+2) = 0) → False := by
  intro p hg jets
  apply FiniteTriangleGoldenRecordedJet.no_common_root a q h w ha hh hg
  exact fun i => terminalGoldenRecordedJetAgreement i K a q h w ha hh hg (jets i)

end SaariVerification
