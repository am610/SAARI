import SaariVerification.FiniteTriangleIndependentRecordedJetRoots
import SaariVerification.FiniteTriangleVerifiedBoundaryOrders

namespace SaariVerification.FiniteTriangleIndependentRecordedJet

open Polynomial TriangleCoefficient

/-- The four recorded jet numerators have no common zero on the admissible chart. -/
theorem no_common_root {K : Type} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns true a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i, terminalRecordedJet true a q h w i = 0) → False := by
  intro p hg hjet
  obtain ⟨ht, hz⟩ := terminal_boundary_parameters true a q ha hg
  have hD := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q h hh hg
  dsimp only [p] at hD
  rw [ht, hz] at hD
  apply terminalExactAngular_no_common_root true a q h ha (terminalAngularBoundaryOrders true) hD
  intro i
  have hb := FiniteTriangleIndependentQuadraticInput.boundaryRows_ne_zero a q ha hD
  fin_cases i
  · exact FiniteTriangleIndependentRecordedJet.root3 a q h w ha hb (hjet 0) (hjet 1)
  · exact FiniteTriangleIndependentRecordedJet.root4 a q h w ha hb (hjet 0) (hjet 2)
  · exact FiniteTriangleIndependentRecordedJet.root5 a q h w ha hb (hjet 0) (hjet 3)

end SaariVerification.FiniteTriangleIndependentRecordedJet
