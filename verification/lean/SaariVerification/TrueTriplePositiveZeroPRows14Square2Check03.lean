import SaariVerification.TrueTriplePositiveZeroPRows14SquareData

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem innerSquare14_2_checked03 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 5) :
    powerSeriesConvolutionCoeff (edgeWith (ofRows prior14).x 2) (edgeWith (ofRows prior14).y 2) n = innerSquare14_2 n := by
  interval_cases n <;> decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
