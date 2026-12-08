import SaariVerification.FiniteTriangleIndependentScaleReplay5FactoredAssembly
import SaariVerification.FiniteTriangleIndependentScaleReplay5BoundaryProduct
import SaariVerification.FiniteTriangleIndependentCanonicalBoundaryReplay

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem modular_scale_resultant :
    (polynomialSylvesterMatrix (pair1.reduce 113) (pair0.reduce 113) 8 14).det =
      scalar boundaryResidue * scalar FiniteTriangleIndependentFinalCoprime.right := by
  rw [polynomialSylvester_det_swap _ _ 14 8 (by decide), first_determinant_eq_recorded]
  norm_num
  exact boundary_product

local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem modular_scale_resultant_canonical :
    (polynomialSylvesterMatrix (pair1.reduce 113) (pair0.reduce 113) 8 14).det =
      finiteTriangleScaleBoundary (79 : Residue) 102 * scalar FiniteTriangleIndependentFinalCoprime.right := by
  rw [modular_scale_resultant, FiniteTriangleIndependentScaleReplay4.right_boundary_eq_canonical]

end SaariVerification.FiniteTriangleIndependentScaleReplay5
