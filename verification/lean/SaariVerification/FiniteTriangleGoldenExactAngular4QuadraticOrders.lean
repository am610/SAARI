import SaariVerification.FiniteTriangleGoldenExactAngular4Quadratic3
import SaariVerification.FiniteTriangleGoldenExactAngular4Quadratic4
import SaariVerification.FiniteTriangleGoldenExactAngular4Quadratic5

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

theorem g4_quadratic_orders {K : Type*} [Field K] (φ z : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (i : Fin 3) (n : ℕ) (hn : n ≤ 14) :
    let a : Fin 7 := ⟨i.val+3, by omega⟩
    finiteTriangleScaleBoundaryFactor (φ-1) z a ^
      triangleAngularBoundaryOrder false a 1 n ∣ (g4 φ).coeff n := by
  fin_cases i
  · exact g4_quadratic_3 φ z hφ n hn
  · exact g4_quadratic_4 φ z hφ n hn
  · exact g4_quadratic_5 φ z hφ n hn

end SaariVerification.FiniteTriangleGoldenExactAngular
