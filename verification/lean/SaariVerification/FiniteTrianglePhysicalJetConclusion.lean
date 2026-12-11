import SaariVerification.FiniteTriangleIndependentOnlyReduction
import SaariVerification.FiniteTriangleIndependentIntegerOrder2
import SaariVerification.FiniteTriangleIndependentIntegerOrder3
import SaariVerification.FiniteTriangleIndependentIntegerOrder4
import SaariVerification.FiniteTriangleIndependentIntegerOrder5

namespace SaariVerification
open TriangleCoefficient IndependentPhysicalShape.IntegerGrid

theorem terminalIndependentRecordedJetAgreement : TerminalRecordedJetAgreement true := by
  intro i
  fin_cases i
  · exact order2_agreement
  · exact order3_agreement
  · exact order4_agreement
  · exact order5_agreement

theorem independentPhysicalJets_no_common_zero {K : Type} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns true a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i : Fin 4, (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
      (i.val+3)).potentialCoeff (i.val+2) = 0) → False := by
  intro p hg jets
  apply FiniteTriangleIndependentRecordedJet.no_common_root a q h w ha hh hg
  exact fun i => terminalIndependentRecordedJetAgreement i K a q h w ha hh hg (jets i)

/-- A collision-free centered planar Newtonian trajectory of four equal unit
masses with constant moment of inertia on an open connected time interval
is a rigid rotation. -/
theorem planarFourBodySaari : PlanarFourBodySaari :=
  planarFourBodySaari_of_independent_physical_agreement terminalIndependentRecordedJetAgreement

end SaariVerification
