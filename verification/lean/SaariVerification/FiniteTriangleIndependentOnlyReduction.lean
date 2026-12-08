import SaariVerification.FiniteTriangleRecordedJetReduction
import SaariVerification.FiniteTriangleGoldenPhysicalExclusion

namespace SaariVerification

/-- Identification of the four physical jets on the independent profile
now suffices for the full equal-mass planar four-body trajectory statement. -/
theorem planarFourBodySaari_of_independent_physical_agreement
    (independent : TerminalRecordedJetAgreement true) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_recorded_jet_agreement
  intro mode
  cases mode
  · exact terminalGoldenRecordedJetAgreement
  · exact independent

end SaariVerification
