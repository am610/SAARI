import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def dataForce1 : Fin 3 → A := ![(DenseMonicQuotient.ofFn (h := relation) ![(-1031/108 : ℚ),(-1499/54 : ℚ),(-1499/108 : ℚ),(2701/108 : ℚ),(1445/108 : ℚ),(2107/108 : ℚ),(2975/108 : ℚ),(-38/27 : ℚ),(-2663/108 : ℚ),(-875/54 : ℚ),(-175/54 : ℚ),(0 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(2473/108 : ℚ),(2387/27 : ℚ),(12913/108 : ℚ),(265/27 : ℚ),(-13069/108 : ℚ),(-4933/54 : ℚ),(-6395/54 : ℚ),(-10055/108 : ℚ),(2813/54 : ℚ),(13169/108 : ℚ),(1816/27 : ℚ),(149/12 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-721/54 : ℚ),(-3275/54 : ℚ),(-5707/54 : ℚ),(-3761/108 : ℚ),(2906/27 : ℚ),(7759/108 : ℚ),(9815/108 : ℚ),(10207/108 : ℚ),(-2963/108 : ℚ),(-11419/108 : ℚ),(-3457/54 : ℚ),(-149/12 : ℚ)])]

theorem exactForce1 (i : Fin 3) : affineForce 1 i = dataForce1 i := by
  fin_cases i <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
