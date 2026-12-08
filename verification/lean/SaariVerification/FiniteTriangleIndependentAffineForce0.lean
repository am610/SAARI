import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def dataForce0 : Fin 3 → A := ![(DenseMonicQuotient.ofFn (h := relation) ![(-695/27 : ℚ),(-11827/108 : ℚ),(-14147/108 : ℚ),(181/27 : ℚ),(3443/27 : ℚ),(11029/108 : ℚ),(14825/108 : ℚ),(10129/108 : ℚ),(-1820/27 : ℚ),(-3571/27 : ℚ),(-7487/108 : ℚ),(-149/12 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-1031/108 : ℚ),(-1499/54 : ℚ),(-1499/108 : ℚ),(2701/108 : ℚ),(1445/108 : ℚ),(2107/108 : ℚ),(2975/108 : ℚ),(-38/27 : ℚ),(-2663/108 : ℚ),(-875/54 : ℚ),(-175/54 : ℚ),(0 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(3811/108 : ℚ),(14825/108 : ℚ),(7823/54 : ℚ),(-3425/108 : ℚ),(-15217/108 : ℚ),(-3284/27 : ℚ),(-4450/27 : ℚ),(-9977/108 : ℚ),(9943/108 : ℚ),(8017/54 : ℚ),(7837/108 : ℚ),(149/12 : ℚ)])]

theorem exactForce0 (i : Fin 3) : affineForce 0 i = dataForce0 i := by
  fin_cases i <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
