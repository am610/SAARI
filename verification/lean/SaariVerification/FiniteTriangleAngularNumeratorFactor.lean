import SaariVerification.FiniteTriangleAngularChartGeometry
import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification

open Polynomial TriangleCoefficient

/-- The slope factor removed once from the (2,3) jet numerator resultant and
twice from the (2,4) and (2,5) numerator resultants in the exact replay. -/
noncomputable def triangleJetAngularBoundary {K : Type*} [Field K] (t z q : K) : K :=
  let e : Fin 7 → ℕ := ![2,2,0,8,8,8,1]
  ∏ i : Fin 7, (finiteTriangleScaleBoundaryFactor t z i).eval q ^ e i

theorem triangleJetAngularFactor_ne_zero {K : Type*} [Field K] (t z q : K)
    (h : (finiteTriangleScaleBoundary t z).eval q ≠ 0) (i : Fin 7) :
    (finiteTriangleScaleBoundaryFactor t z i).eval q ≠ 0 := by
  have hall : ∏ i : Fin 7, (finiteTriangleScaleBoundaryFactor t z i).eval q ^
      finiteTriangleScaleBoundaryExponent i ≠ 0 := by
    simpa only [finiteTriangleScaleBoundary_eq_prod, Polynomial.eval_prod, eval_pow] using h
  intro hi
  have pos : finiteTriangleScaleBoundaryExponent i ≠ 0 := by fin_cases i <;> decide
  exact hall (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_pow pos]))

theorem triangleJetAngularBoundary_ne_zero {K : Type*} [Field K] (t z q : K)
    (h : (finiteTriangleScaleBoundary t z).eval q ≠ 0) :
    triangleJetAngularBoundary t z q ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (triangleJetAngularFactor_ne_zero t z q h i)

theorem terminalJetAngularBoundary_ne_zero {K : Type*} [Field K] [CharZero K] (m : Bool) (a q : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0) :
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      triangleJetAngularBoundary (triangleChartTNum m a / triangleChartDen m a)
        (triangleChartZNum m a / triangleChartDen m a) q ≠ 0 := by
  intro p hg
  obtain ⟨ht, hz⟩ := terminal_boundary_parameters m a q ha hg
  have hb := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q 1 one_ne_zero hg
  apply triangleJetAngularBoundary_ne_zero
  rw [← ht, ← hz]
  exact hb

end SaariVerification
