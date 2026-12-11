import SaariVerification.FiniteTriangleAngularCertificate
import SaariVerification.FiniteTriangleGoldenExactAngular3LinearFactors
import SaariVerification.FiniteTriangleGoldenExactAngular4LinearFactors
import SaariVerification.FiniteTriangleGoldenExactAngular5LinearFactors
import SaariVerification.FiniteTriangleIndependentExactAngular3LinearFactors
import SaariVerification.FiniteTriangleIndependentExactAngular4LinearFactors
import SaariVerification.FiniteTriangleIndependentExactAngular5LinearFactors

import SaariVerification.FiniteTriangleGoldenExactAngular3Shift
import SaariVerification.FiniteTriangleGoldenExactAngular4Shift
import SaariVerification.FiniteTriangleGoldenExactAngular5Shift

namespace SaariVerification

open Polynomial

private theorem linear_orders {K : Type*} [Field K] (m : Bool) (α t z : K) (one : Bool)
    (i : Fin 3) (n : ℕ) (hn : n ≤ triangleAngularScaleDegree i) :
    let a : Fin 7 := if one then 1 else 0
    finiteTriangleScaleBoundaryFactor t z a ^ triangleAngularBoundaryOrder m a i n ∣
      (terminalExactAngular m α i).coeff n := by
  intro a
  have he : finiteTriangleScaleBoundaryFactor t z a = (if one then X - 1 else X) := by
    cases one <;> rfl
  rw [he]
  cases m <;> fin_cases i
  · exact FiniteTriangleGoldenExactAngular.g3_linear_factors α one n hn
  · exact FiniteTriangleGoldenExactAngular.g4_linear_factors α one n hn
  · exact FiniteTriangleGoldenExactAngular.g5_linear_factors α one n hn
  · exact FiniteTriangleIndependentExactAngular.g3_linear_factors α one n hn
  · exact FiniteTriangleIndependentExactAngular.g4_linear_factors α one n hn
  · exact FiniteTriangleIndependentExactAngular.g5_linear_factors α one n hn

theorem triangleGoldenAngular_parameters {K : Type*} [Field K] [CharZero K] (α : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) α = 0) :
    α ^ 2 - α - 1 = 0 ∧ triangleChartTNum false α / triangleChartDen false α = α - 1 := by
  have hφ : α ^ 2 - α - 1 = 0 := by
    change (polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).eval₂ (Int.castRingHom K) α = 0 at ha
    rw [← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients] at ha
    simp only [List.map_cons, List.map_nil, map_neg, map_one, hornerCoefficients, mul_zero, add_zero] at ha
    linear_combination ha
  have h1 : α + 1 ≠ 0 := by
    intro he
    have hf : α = -1 := by linear_combination he
    rw [hf] at hφ
    norm_num at hφ
  have ht : triangleChartTNum false α / triangleChartDen false α = α - 1 := by
    change 3*α/(3*(α+1)) = α-1
    field_simp [h1]
    linear_combination -3*hφ
  exact ⟨hφ, ht⟩

private theorem golden_shift_orders {K : Type*} [Field K] [CharZero K] (α z : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) α = 0)
    (i : Fin 3) (n : ℕ) (hn : n ≤ triangleAngularScaleDegree i) :
    finiteTriangleScaleBoundaryFactor (triangleChartTNum false α / triangleChartDen false α) z 2 ^
      triangleAngularBoundaryOrder false 2 i n ∣ (terminalExactAngular false α i).coeff n := by
  obtain ⟨hφ, ht⟩ := triangleGoldenAngular_parameters α ha
  rw [ht]
  fin_cases i
  · exact FiniteTriangleGoldenExactAngular.g3_shift_order α hφ n hn
  · exact FiniteTriangleGoldenExactAngular.g4_shift_order α hφ n hn
  · exact FiniteTriangleGoldenExactAngular.g5_shift_order α hφ n hn

/-- The golden profile still needs its four nonlinear factors. The independent
profile also needs the third linear factor. -/
def TerminalAngularShapeOrders (m : Bool) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (α : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) α = 0 →
    let d := triangleChartDen m α
    let t := triangleChartTNum m α / d
    let z := triangleChartZNum m α / d
    ∀ a : Fin 7, (if m then 2 else 3) ≤ a.val → ∀ i n, n ≤ triangleAngularScaleDegree i →
      finiteTriangleScaleBoundaryFactor t z a ^ triangleAngularBoundaryOrder m a i n ∣
        (terminalExactAngular m α i).coeff n

theorem terminalAngularBoundaryOrders_of_shapeOrders (m : Bool)
    (hs : TerminalAngularShapeOrders m) : TerminalAngularBoundaryOrders m := by
  intro K _ _ α hα d t z a i n hn
  by_cases ha : 2 ≤ a.val
  · by_cases hremain : (if m then 2 else 3) ≤ a.val
    · exact hs K α hα a hremain i n hn
    · cases m
      · have he : a = 2 := Fin.ext (by simp at hremain; omega)
        subst a
        exact golden_shift_orders α z hα i n hn
      · exact False.elim (hremain ha)
  · have h01 : a = 0 ∨ a = 1 := by
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h01 with rfl | rfl
    · exact linear_orders m α t z false i n hn
    · exact linear_orders m α t z true i n hn

theorem planarFourBodySaari_of_angular_shape_orders_and_factorizations
    (orders : ∀ m, TerminalAngularShapeOrders m)
    (factors : ∀ m, TerminalAngularFactorization m) : PlanarFourBodySaari :=
  planarFourBodySaari_of_exact_angular_certificates (fun m => terminalAngularBoundaryOrders_of_shapeOrders m (orders m)) factors

end SaariVerification
