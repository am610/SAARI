import SaariVerification.FiniteTriangleIndependentScaleReplay5SharedFactors
import SaariVerification.FiniteTriangleIndependentScaleReplay5Data7

namespace SaariVerification.FiniteTriangleIndependentScaleReplay5

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

noncomputable def leading7Exponents (i : Fin 13) : ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0][i.val]

private noncomputable def rhs : BivariateIdentityExpr := (.mul (.rows [[1]]) (.pow (.rows [sharedFactorCoefficients 11]) 1))
private noncomputable def carry : BivariateIdentityExpr := .blocks [[]]

theorem factored_leading7 :
    scalar leading7 = C (1 : Residue) * factorPowerProduct sharedFactor leading7Exponents := by
  have he := reduce_eq_of_packed 113 (.rows [leading7]) rhs carry 1 262144
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have hRight : rhs.reduce 113 = C (C (1 : Residue) * factorPowerProduct sharedFactor leading7Exponents) := by
    simp only [rhs, reduce_pow, reduce_mul, reduce_rows_singleton, ← map_pow, ← map_mul]
    congr 1
    simp [factorPowerProduct, leading7Exponents, Fin.prod_univ_succ, sharedFactor, scalar, polynomialOfCoefficients,
      map_ofNat, mul_assoc]
  rw [hRight, reduce_rows_singleton] at he
  exact C_injective he

end SaariVerification.FiniteTriangleIndependentScaleReplay5
