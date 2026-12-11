import SaariVerification.FiniteTriangleIndependentScale1Angle0JetConvolutionInput

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def storedInnerCube0 : Fin 3 → Frac := ![entry 0 0 [[1],[],[],[],[],[],[],[],[],[],[],[]],
entry 0 0 [[],[],[],[1],[],[],[],[],[],[],[],[]],
entry 0 0 [[-1],[-3],[-3],[-1],[],[],[],[],[],[],[],[]]]
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
