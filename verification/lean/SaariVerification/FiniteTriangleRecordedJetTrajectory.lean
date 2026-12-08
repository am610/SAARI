import SaariVerification.FiniteTrianglePhysicalJetMultipliers

namespace SaariVerification

open Polynomial TriangleCoefficient

def TerminalRecordedJetExclusion (m : Bool) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a q h w : K),
    (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0 →
    h ≠ 0 →
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i, terminalRecordedJet m a q h w i = 0) → False

theorem planarFourBodySaari_of_excluded_recorded_jets
    (exclude : ∀ m, TerminalRecordedJetExclusion m)
    (agreement : ∀ mode, TerminalRecordedJetAgreement mode) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_canonical_noncubic_triangle_jets
  intro K _ _ x y ζ q h ℓ hProfile c u v b a hh hD hu hv hb ha hDet hJets
  obtain ⟨mode, α, hα, he⟩ := terminalColumns_of_canonical hProfile
  have h0 : x 2 - x 0 ≠ 0 := fun hz => hb (by simp [b, hz])
  have h1 : x 2 - x 1 ≠ 0 := by
    intro hz
    have hc : c = 0 := by simp [c, hz]
    have hegu : u = -1 := by simp [u, hc]
    exact hb (by simp [b, hegu])
  have hg : ConicDenominatorsNonzero x y ζ q := ⟨h0, h1, hD, hu, hv, hb, ha, hDet⟩
  have hg' : ConicDenominatorsNonzero (terminalColumns mode α).1 (terminalColumns mode α).2.1
      (terminalColumns mode α).2.2 q := he ▸ hg
  apply exclude mode K α q h ℓ hα hh hg'
  intro i
  apply agreement mode i K α q h ℓ hα hh hg'
  have hj := hJets (i.val + 2) (by omega) (by omega)
  exact he ▸ hj

end SaariVerification
