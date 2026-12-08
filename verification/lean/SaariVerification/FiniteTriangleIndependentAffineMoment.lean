import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def dataMoment : Fin 3 → A := ![(DenseMonicQuotient.ofFn (h := relation) ![(104 : ℚ),(1448/3 : ℚ),(2132/3 : ℚ),(128/3 : ℚ),(-672 : ℚ),(-480 : ℚ),(-664 : ℚ),(-544 : ℚ),(284 : ℚ),(2056/3 : ℚ),(1132/3 : ℚ),(208/3 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(116 : ℚ),(1616/3 : ℚ),(2216/3 : ℚ),(-16/3 : ℚ),(-696 : ℚ),(-528 : ℚ),(-736 : ℚ),(-544 : ℚ),(344 : ℚ),(2176/3 : ℚ),(1156/3 : ℚ),(208/3 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-220 : ℚ),(-3064/3 : ℚ),(-4348/3 : ℚ),(-112/3 : ℚ),(1368 : ℚ),(1008 : ℚ),(1400 : ℚ),(1088 : ℚ),(-628 : ℚ),(-4232/3 : ℚ),(-2288/3 : ℚ),(-416/3 : ℚ)])]

theorem exactMoment (i : Fin 3) : affineMoment i = dataMoment i := by
  fin_cases i <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
