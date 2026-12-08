import SaariVerification.FiniteTriangleGoldenPackedJetRing

namespace SaariVerification.GoldenConicPolynomials.PackedJet

open scoped SparseJet

noncomputable def seed : TriangleJetSeed ReplayRing :=
  goldenConicRecordedSeedReplay liftSlope scaleVar invScaleVar invDenVar angleVar

end SaariVerification.GoldenConicPolynomials.PackedJet
