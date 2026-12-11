import SaariVerification.FiniteTriangleGoldenExactAngular3Quadratic3
import SaariVerification.FiniteTriangleGoldenExactAngular3Quadratic4
import SaariVerification.FiniteTriangleGoldenExactAngular3Quadratic5

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g3_quadratic_orders {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (n : ℕ) (hn : n ≤ 8) :
    let a : Fin 7 := ⟨i.val+3, by omega⟩
    finiteTriangleScaleBoundaryFactor (φ-1) z a ^
      triangleAngularBoundaryOrder false a 0 n ∣ (g3 φ).coeff n := by
  fin_cases i
  · exact g3_quadratic_3 φ z hφ n hn
  · exact g3_quadratic_4 φ z hφ n hn
  · exact g3_quadratic_5 φ z hφ n hn

end SaariVerification.FiniteTriangleGoldenExactAngular
