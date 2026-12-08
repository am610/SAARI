import SaariVerification.FiniteTrueTripleTwoProfiles
import SaariVerification.TrueTripleMixedReplay
import SaariVerification.TrueTriplePositiveUniformReplay

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

/-- The four replay identities for the one-negative profile. -/
structure OneNegativeReplayChecks : Prop where
  eighth : inertia ![1, 1, -1] 8 = rational (6 / 7) * p * q - rational (2 / 105) * root * x
  tenth : inertia ![1, 1, -1] 10 = oneNegative10
  eleventh : inertia ![1, 1, -1] 11 = rational (8 / 825) * root * spin * y
  twelfth : inertia ![1, 1, -1] 12 = oneNegative12

/-- The six replay identities for the all-positive profile, including
the specializations in which one of the free modes vanishes. -/
structure PositiveReplayChecks : Prop where
  eighth : inertia ![1, 1, 1] 8 = rational (6 / 7) * p * q
  zeroSecondTwelfth : (zeroSecondSeed ![1, 1, 1]).replayInertia rational 12 = positiveZeroQ12
  zeroSecondFifteenth : (zeroSecondSeed ![1, 1, 1]).replayInertia rational 15 = positiveZeroQ15
  zeroFirstTwelfth : (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 12 = positiveZeroP12
  zeroFirstFifteenth : (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 15 = positiveZeroP15
  zeroFirstEighteenth : (zeroFirstSolvedSeed ![1, 1, 1]).replayInertia rational 18 = positiveZeroP18

/-- The normalized true-triple obstruction follows from these ten
identities in the explicit symbolic arithmetic ring. -/
theorem normalized_true_triple_obstruction_of_symbolic_replay
    (hMixed : OneNegativeReplayChecks) (hUniform : PositiveReplayChecks) : NormalizedTrueTripleJetObstruction := by
  apply normalized_true_triple_obstruction_of_two_replays
  intro K _ _ A hω hI hUnit hSigns hSix hJets
  rcases hSigns with hP | hM
  · exact positive_profile_false A hω hUnit hI hP hSix hJets hUniform.eighth hUniform.zeroSecondTwelfth
      hUniform.zeroSecondFifteenth hUniform.zeroFirstTwelfth hUniform.zeroFirstFifteenth hUniform.zeroFirstEighteenth
  · exact oneNegative_profile_false A hω hUnit hI hM hSix hJets hMixed.eighth hMixed.eleventh hMixed.tenth hMixed.twelfth

end SaariVerification.TrueTripleCoefficientTable.Symbolic
