import SaariVerification.SaariRemainingFiniteReplay
import SaariVerification.TrueTriplePositiveEighth
import SaariVerification.TrueTriplePositiveZeroQChecked12
import SaariVerification.TrueTriplePositiveZeroQChecked15
import SaariVerification.TrueTriplePositiveZeroPChecked12
import SaariVerification.TrueTriplePositiveZeroPChecked15
import SaariVerification.TrueTriplePositiveZeroPChecked18

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

theorem positive_replay_certified : PositiveReplayChecks :=
  ⟨positiveEighth_checked, positiveZeroQ12_checked, positiveZeroQ15_checked,
    positiveZeroP12_checked, positiveZeroP15_checked, positiveZeroP18_checked⟩

/-- The two sign profiles exclude every normalized true triple. -/
theorem normalized_true_triple_obstruction_certified : NormalizedTrueTripleJetObstruction :=
  normalized_true_triple_obstruction_of_uniform_replay positive_replay_certified

end SaariVerification.TrueTripleCoefficientTable.Symbolic

namespace SaariVerification

theorem planarFourBodySaari_of_noncubic_triangle_jets (h : NoncubicTriangleJetObstruction) :
    PlanarFourBodySaari :=
  planarFourBodySaari_of_uniform_replay_and_noncubic_jets
    TrueTripleCoefficientTable.Symbolic.positive_replay_certified h

/-- The remaining physical obstruction can use the canonical golden
labels and the normalized independent profiles. -/
theorem planarFourBodySaari_of_canonical_noncubic_triangle_jets (h : CanonicalNoncubicTriangleJetObstruction) :
    PlanarFourBodySaari :=
  planarFourBodySaari_of_finite_closed_chart (finiteClosedChartObstruction_of_canonical_triangle_jets h
    TrueTripleCoefficientTable.Symbolic.normalized_true_triple_obstruction_certified)

end SaariVerification
