import SaariVerification.TrueTriplePositiveZeroPInertia18Data

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP

noncomputable section

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem exterior18q17_checked :
    outsidePositionWith (initial.scalars rational) inertiaPrefixTable inertiaPrefixTable.q
      inertiaPrefixTable.y (initial.resonance rational).q₃ 16 = exterior18q 17 := by
  decide +kernel

end

end SaariVerification.TrueTripleCoefficientTable.Symbolic.PositiveZeroP
