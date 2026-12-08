import SaariVerification.FiniteTrianglePhysicalAngular

namespace SaariVerification

open TriangleCoefficient Polynomial

/-- On each admissible shape, slope and nonzero scale, some unsaturated
physical angular determinant is nonzero. The angle has been eliminated. -/
def TerminalPhysicalAngularObstruction (mode : Bool) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (α q : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial mode).eval₂ (Int.castRingHom K) α = 0),
    let p := terminalColumns mode α
    let V := terminalConicRatios mode
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∀ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      ∃ j : ℕ, 3 ≤ j ∧ j ≤ 5 ∧ (terminalPhysicalAngular mode j).eval₂ g (h : K) ≠ 0

theorem planarFourBodySaari_of_terminal_physical_angular
    (hcert : ∀ mode, TerminalPhysicalAngularObstruction mode) : PlanarFourBodySaari := by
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
  let scale := Units.mk0 h hh
  have hg' : ConicDenominatorsNonzero (terminalColumns mode α).1 (terminalColumns mode α).2.1
      (terminalColumns mode α).2.2 q := he ▸ hg
  obtain ⟨hf, hall⟩ := terminalPhysicalAngular_vanish_of_jets mode α q ℓ scale hα hg'
    (he ▸ hJets)
  obtain ⟨j, hj, h5, hn⟩ := hcert mode K α q scale hα hg' hf
  exact hn (hall j hj h5)

end SaariVerification
