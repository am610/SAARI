import SaariVerification.FiniteTriangleGoldenRecordedJetRoots
import SaariVerification.FiniteTriangleVerifiedBoundaryOrders

namespace SaariVerification.FiniteTriangleGoldenRecordedJet

open Polynomial TriangleCoefficient

/-- The four recorded jet numerators have no common zero on the admissible chart. -/
theorem no_common_root {K : Type} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i, terminalRecordedJet false a q h w i = 0) → False := by
  intro p hg hjet
  obtain ⟨ht, hz⟩ := terminal_boundary_parameters false a q ha hg
  have hD := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q h hh hg
  dsimp only [p] at hD
  rw [ht, hz] at hD
  apply terminalExactAngular_no_common_root false a q h ha (terminalAngularBoundaryOrders false) hD
  intro i
  have hb := FiniteTriangleGoldenQuadraticInput.boundaryRows_ne_zero a q ha hD
  fin_cases i
  · exact FiniteTriangleGoldenRecordedJet.root3 a q h w ha hb (hjet 0) (hjet 1)
  · exact FiniteTriangleGoldenRecordedJet.root4 a q h w ha hb (hjet 0) (hjet 2)
  · exact FiniteTriangleGoldenRecordedJet.root5 a q h w ha hb (hjet 0) (hjet 3)

end SaariVerification.FiniteTriangleGoldenRecordedJet
