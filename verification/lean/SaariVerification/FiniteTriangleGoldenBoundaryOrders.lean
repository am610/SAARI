import SaariVerification.FiniteTriangleAngularRemainingFactors
import SaariVerification.FiniteTriangleGoldenExactAngular3QuadraticOrders
import SaariVerification.FiniteTriangleGoldenExactAngular3QuarticOrders
import SaariVerification.FiniteTriangleGoldenExactAngular4QuadraticOrders
import SaariVerification.FiniteTriangleGoldenExactAngular4QuarticOrders
import SaariVerification.FiniteTriangleGoldenExactAngular5QuadraticOrders
import SaariVerification.FiniteTriangleGoldenExactAngular5QuarticOrders

namespace SaariVerification

theorem terminalAngularGoldenBoundaryOrders : TerminalAngularBoundaryOrders false := by
  apply terminalAngularBoundaryOrders_of_shapeOrders
  intro K _ _ α ha d t z a hfloor i n hn
  obtain ⟨hφ, ht⟩ := triangleGoldenAngular_parameters α ha
  by_cases h6 : a = 6
  · subst a
    fin_cases i
    · exact FiniteTriangleGoldenExactAngular.g3_quartic_orders α ha n hn
    · exact FiniteTriangleGoldenExactAngular.g4_quartic_orders α ha n hn
    · exact FiniteTriangleGoldenExactAngular.g5_quartic_orders α ha n hn
  · let b : Fin 3 := ⟨a.val - 3, by
      have hne : a.val ≠ 6 := fun h => h6 (Fin.ext h)
      have hlt := a.isLt
      omega⟩
    have eq : (⟨b.val+3, by omega⟩ : Fin 7) = a := by
      apply Fin.ext
      change a.val - 3 + 3 = a.val
      change 3 ≤ a.val at hfloor
      omega
    rw [← eq]
    change finiteTriangleScaleBoundaryFactor (triangleChartTNum false α / triangleChartDen false α) z _ ^ _ ∣ _
    rw [ht]
    fin_cases i
    · exact FiniteTriangleGoldenExactAngular.g3_quadratic_orders α z hφ b n hn
    · exact FiniteTriangleGoldenExactAngular.g4_quadratic_orders α z hφ b n hn
    · exact FiniteTriangleGoldenExactAngular.g5_quadratic_orders α z hφ b n hn

end SaariVerification
