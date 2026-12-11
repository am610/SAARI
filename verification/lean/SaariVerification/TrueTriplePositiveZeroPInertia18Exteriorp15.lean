import SaariVerification.TrueTriplePositiveZeroPInertia18Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem exterior18p15_checked :
    outsidePositionWith (initial.scalars rational) inertiaPrefixTable inertiaPrefixTable.p
      inertiaPrefixTable.x (initial.resonance rational).p₃ 14 = exterior18p 15 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
