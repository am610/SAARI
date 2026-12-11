import SaariVerification.FiniteTriangleGoldenSecondPlusRecorded

namespace SaariVerification.GoldenConicPolynomials

open ComputablePolynomial (C)

private def liftSlope : Slope →+* InverseSlopeProduct := C.comp (C.comp (C.comp C))

private def conicReplaySeed : TriangleJetSeed InverseSlopeProduct :=
  goldenConicSeedReplay rationalReplay (C (C (C (C (C phi))))) (C (C (C (C slope))))
    (C (C (C scale))) (C inverseScale) inverseSlopeProduct (C (C angle))

def recordedSeed : TriangleJetSeed InverseSlopeProduct :=
  { conicReplaySeed with
    x₂ := recordedSecondPlusReplay liftSlope
      (C (C (C scale))) (C inverseScale) inverseSlopeProduct (C (C angle)) }

set_option maxHeartbeats 5000000 in
private theorem recordedSeed_eq : recordedSeed = conicReplaySeed := by
  have h : conicReplaySeed.x₂ = recordedSeed.x₂ := by
    funext i
    exact goldenConicSeedReplay_secondPlus_eq_recorded liftSlope
      (C (C (C scale))) (C inverseScale) inverseSlopeProduct (C (C angle)) i
  change { conicReplaySeed with x₂ := recordedSeed.x₂ } = conicReplaySeed
  rw [← h]

/-- Replay individual rows using the checked return value of the
second-plus initialization. -/
def recordedJetRows (j : ℕ) : TriangleJetCoefficients InverseSlopeProduct :=
  TriangleJetCoefficients.calculateWith ((TriangleJetScalars.ofField ℚ).map rationalReplay) recordedSeed j

set_option maxHeartbeats 5000000 in
theorem replay_eq_recordedJetRows (j : ℕ) : replay j = (recordedJetRows (j + 1)).potentialCoeff j := by
  unfold replay goldenConicPotentialReplay recordedJetRows
  rw [TriangleJetCoefficients.potentialCoeff_replayWith_ring_eq, recordedSeed_eq]
  rfl

end SaariVerification.GoldenConicPolynomials
