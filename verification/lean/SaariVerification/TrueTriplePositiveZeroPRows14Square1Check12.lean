import SaariVerification.TrueTriplePositiveZeroPRows14SquareData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerSquare14_1_checked12 (n : ℕ) (hlo : 12 ≤ n) (hhi : n ≤ 13) :
    powerSeriesConvolutionCoeff (edgeWith (ofRows prior14).x 1) (edgeWith (ofRows prior14).y 1) n = innerSquare14_1 n := by
  interval_cases n <;> decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
