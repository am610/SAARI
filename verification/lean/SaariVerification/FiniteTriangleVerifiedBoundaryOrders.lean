import SaariVerification.FiniteTriangleGoldenBoundaryOrders
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor2Orders
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor3Orders
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor4Orders
import SaariVerification.FiniteTriangleIndependentExactAngular3Factor5Orders
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor2Orders
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor3Orders
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor4Orders
import SaariVerification.FiniteTriangleIndependentExactAngular4Factor5Orders
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor2Orders
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor3Orders
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor4Orders
import SaariVerification.FiniteTriangleIndependentExactAngular5Factor5Orders
import SaariVerification.FiniteTriangleIndependentExactAngular3QuarticOrders
import SaariVerification.FiniteTriangleIndependentExactAngular4QuarticOrders
import SaariVerification.FiniteTriangleIndependentExactAngular5QuarticOrders

namespace SaariVerification

theorem terminalAngularIndependentBoundaryOrders : TerminalAngularBoundaryOrders true := by
  apply terminalAngularBoundaryOrders_of_shapeOrders
  intro K _ _ α ha d t z a hfloor i n hn
  change 2 ≤ a.val at hfloor
  have hx : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
    have hv := a.isLt
    rcases (show a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 by omega) with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> fin_cases i
  · exact FiniteTriangleIndependentExactAngular.g3_factor2_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g4_factor2_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g5_factor2_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g3_factor3_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g4_factor3_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g5_factor3_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g3_factor4_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g4_factor4_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g5_factor4_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g3_factor5_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g4_factor5_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g5_factor5_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g3_quartic_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g4_quartic_orders α ha n hn
  · exact FiniteTriangleIndependentExactAngular.g5_quartic_orders α ha n hn

theorem terminalAngularBoundaryOrders (m : Bool) : TerminalAngularBoundaryOrders m := by
  cases m
  · exact terminalAngularGoldenBoundaryOrders
  · exact terminalAngularIndependentBoundaryOrders

/-- Only the characteristic-zero identifications of the three physical angular
determinants in each profile enter the trajectory theorem as hypotheses. -/
theorem planarFourBodySaari_of_angular_factorizations
    (factors : ∀ m, TerminalAngularFactorization m) : PlanarFourBodySaari :=
  planarFourBodySaari_of_exact_angular_certificates terminalAngularBoundaryOrders factors

end SaariVerification
