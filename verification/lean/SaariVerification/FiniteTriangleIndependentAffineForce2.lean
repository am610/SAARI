import SaariVerification.FiniteTriangleIndependentAffineSeed

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def dataForce2 : Fin 3 → A := ![(DenseMonicQuotient.ofFn (h := relation) ![(3811/108 : ℚ),(14825/108 : ℚ),(7823/54 : ℚ),(-3425/108 : ℚ),(-15217/108 : ℚ),(-3284/27 : ℚ),(-4450/27 : ℚ),(-9977/108 : ℚ),(9943/108 : ℚ),(8017/54 : ℚ),(7837/108 : ℚ),(149/12 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-721/54 : ℚ),(-3275/54 : ℚ),(-5707/54 : ℚ),(-3761/108 : ℚ),(2906/27 : ℚ),(7759/108 : ℚ),(9815/108 : ℚ),(10207/108 : ℚ),(-2963/108 : ℚ),(-11419/108 : ℚ),(-3457/54 : ℚ),(-149/12 : ℚ)]),
  (DenseMonicQuotient.ofFn (h := relation) ![(-2369/108 : ℚ),(-8275/108 : ℚ),(-1058/27 : ℚ),(3593/54 : ℚ),(3593/108 : ℚ),(5377/108 : ℚ),(7985/108 : ℚ),(-115/54 : ℚ),(-1745/27 : ℚ),(-4615/108 : ℚ),(-923/108 : ℚ),(0 : ℚ)])]

theorem exactForce2 (i : Fin 3) : affineForce 2 i = dataForce2 i := by
  fin_cases i <;> decide +kernel

end SaariVerification.IndependentPhysicalShape.IntegerGrid
