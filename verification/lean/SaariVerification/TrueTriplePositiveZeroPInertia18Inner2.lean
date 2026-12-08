import SaariVerification.TrueTriplePositiveZeroPInertia18Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem innerInertia18_2_checked :
    powerSeriesConvolutionCoeff (inertiaFinalTable.x 2) (inertiaFinalTable.y 2) 14 =
      innerInertia18_2 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
