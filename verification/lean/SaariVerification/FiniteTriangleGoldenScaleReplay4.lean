import SaariVerification.FiniteTriangleGoldenScaleReplay4FactoredAssembly
import SaariVerification.FiniteTriangleGoldenScaleReplay4BoundaryProduct
import SaariVerification.FiniteTriangleGoldenCanonicalBoundaryReplay

namespace SaariVerification.FiniteTriangleGoldenScaleReplay4

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

theorem modular_scale_resultant :
    (polynomialSylvesterMatrix (pair1.reduce 89) (pair0.reduce 89) 8 14).det =
      scalar boundaryResidue * scalar FiniteTriangleGoldenFinalCoprime.left := by
  rw [polynomialSylvester_det_swap _ _ 14 8 (by decide), first_determinant_eq_recorded]
  norm_num
  exact boundary_product

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

theorem modular_scale_resultant_canonical :
    (polynomialSylvesterMatrix (pair1.reduce 89) (pair0.reduce 89) 8 14).det =
      finiteTriangleScaleBoundary (9 : Residue) 33 * scalar FiniteTriangleGoldenFinalCoprime.left := by
  rw [modular_scale_resultant, boundary_eq_canonical]

end SaariVerification.FiniteTriangleGoldenScaleReplay4
