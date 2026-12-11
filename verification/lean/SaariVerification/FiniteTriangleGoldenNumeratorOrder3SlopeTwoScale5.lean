import SaariVerification.FiniteTriangleGoldenNumeratorSlopeChecks

namespace SaariVerification.GoldenNumeratorSlopeChecks

set_option maxRecDepth 64000
set_option maxHeartbeats 32000000

theorem order3_scale5 (t : Fin 7) :
    physicalValue 1 4 t = numeratorValue 1 4 t := by
  fin_cases t <;> decide +kernel

end SaariVerification.GoldenNumeratorSlopeChecks
