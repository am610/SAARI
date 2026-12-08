import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def dataBaseline : Fin 3 → A := ![(DenseMonicQuotient.ofFn (h := relation) ![(329/6 : ℚ),(2089/6 : ℚ),(1885/3 : ℚ),(739/2 : ℚ),(-1439/6 : ℚ),(-908/3 : ℚ),(-1660/3 : ℚ),(-4081/6 : ℚ),(-431/2 : ℚ),(199 : ℚ),(1031/6 : ℚ),(221/6 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(373/3 : ℚ),(1220/3 : ℚ),(1201/3 : ℚ),(-391/2 : ℚ),(-1651/3 : ℚ),(-2455/6 : ℚ),(-3155/6 : ℚ),(-1543/6 : ℚ),(703/2 : ℚ),(1013/2 : ℚ),(700/3 : ℚ),(221/6 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-1075/6 : ℚ),(-4529/6 : ℚ),(-3086/3 : ℚ),(-174 : ℚ),(4741/6 : ℚ),(4271/6 : ℚ),(6475/6 : ℚ),(2812/3 : ℚ),(-136 : ℚ),(-1411/2 : ℚ),(-2431/6 : ℚ),(-221/3 : ℚ)])]

theorem exactBaseline (i : Fin 3) : affineBaseline i = dataBaseline i := by
  fin_cases i <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
