import SaariVerification.FiniteTriangleGoldenNumeratorSlopeChecks

namespace SaariVerification.GoldenNumeratorSlopeChecks

set_option maxRecDepth 64000
set_option maxHeartbeats 32000000

theorem order3_scale1 (t : Fin 7) :
    physicalValue 1 0 t = numeratorValue 1 0 t := by
  fin_cases t <;> decide +kernel

end SaariVerification.GoldenNumeratorSlopeChecks
