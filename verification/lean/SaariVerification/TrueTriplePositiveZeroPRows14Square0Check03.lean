import SaariVerification.TrueTriplePositiveZeroPRows14SquareData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerSquare14_0_checked03 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 5) :
    powerSeriesConvolutionCoeff (edgeWith (ofRows prior14).x 0) (edgeWith (ofRows prior14).y 0) n = innerSquare14_0 n := by
  interval_cases n <;> decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
