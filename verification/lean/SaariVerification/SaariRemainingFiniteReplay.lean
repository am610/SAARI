import SaariVerification.SaariTwoTriangleReduction
import SaariVerification.TrueTripleOneNegativeCertification

namespace SaariVerification

open TrueTripleCoefficientTable.Symbolic

/-- The remaining all-positive symbolic identities and the noncubic
triangle jet obstruction imply planar Saari for four equal masses. -/
theorem planarFourBodySaari_of_uniform_replay_and_noncubic_jets
    (hUniform : PositiveReplayChecks) (hNoncubic : NoncubicTriangleJetObstruction) : PlanarFourBodySaari :=
  planarFourBodySaari_of_triangle_jets hNoncubic (normalized_true_triple_obstruction_of_uniform_replay hUniform)

end SaariVerification
