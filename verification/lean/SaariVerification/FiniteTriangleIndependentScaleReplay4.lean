import SaariVerification.FiniteTriangleIndependentScaleReplay4FactoredAssembly
import SaariVerification.FiniteTriangleIndependentScaleReplay4BoundaryProduct
import SaariVerification.FiniteTriangleIndependentCanonicalBoundaryReplay

namespace SaariVerification.FiniteTriangleIndependentScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem modular_scale_resultant :
    (polynomialSylvesterMatrix (pair1.reduce 113) (pair0.reduce 113) 8 14).det =
      scalar boundaryResidue * scalar FiniteTriangleIndependentFinalCoprime.left := by
  rw [polynomialSylvester_det_swap _ _ 14 8 (by decide), first_determinant_eq_recorded]
  norm_num
  exact boundary_product

local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem modular_scale_resultant_canonical :
    (polynomialSylvesterMatrix (pair1.reduce 113) (pair0.reduce 113) 8 14).det =
      finiteTriangleScaleBoundary (79 : Residue) 102 * scalar FiniteTriangleIndependentFinalCoprime.left := by
  rw [modular_scale_resultant, boundary_eq_canonical]

end SaariVerification.FiniteTriangleIndependentScaleReplay4
