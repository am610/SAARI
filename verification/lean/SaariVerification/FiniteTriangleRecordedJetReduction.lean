import SaariVerification.FiniteTriangleRecordedJetTrajectory
import SaariVerification.FiniteTriangleGoldenNumeratorAtTwo
import SaariVerification.FiniteTriangleGoldenPhysicalOrder3
import SaariVerification.FiniteTriangleIndependentRecordedJetExclusion
import SaariVerification.FiniteTriangleVerifiedBoundaryOrders

namespace SaariVerification

open Polynomial TriangleCoefficient

/-- The four recorded jet numerators have no common zero on the admissible chart. -/
theorem terminalRecordedJets_no_common_root {K : Type} [Field K] [CharZero K] (m : Bool) (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns m a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i, terminalRecordedJet m a q h w i = 0) → False := by
  cases m
  · exact FiniteTriangleGoldenRecordedJet.no_common_root a q h w ha hh
  · exact FiniteTriangleIndependentRecordedJet.no_common_root a q h w ha hh

theorem planarFourBodySaari_of_recorded_jet_agreement
    (agreement : ∀ mode, TerminalRecordedJetAgreement mode) : PlanarFourBodySaari :=
  planarFourBodySaari_of_excluded_recorded_jets
    (fun m _ _ _ a q h w => terminalRecordedJets_no_common_root m a q h w) agreement

/-- The unresolved physical input comparisons are the three higher golden
coefficients and the four independent coefficients. -/
theorem planarFourBodySaari_of_remaining_jet_agreements
    (golden : ∀ i : Fin 4, i ≠ 0 → TerminalRecordedJetAgreementAt false i)
    (independent : TerminalRecordedJetAgreement true) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_recorded_jet_agreement
  intro m i
  cases m
  · by_cases hi : i = 0
    · subst i
      exact terminalGoldenSecondAgreement
    · exact golden i hi
  · exact independent i

/-- Golden orders two and three already agree everywhere on their chart. -/
theorem planarFourBodySaari_of_six_jet_agreements
    (g4 : TerminalRecordedJetAgreementAt false 2) (g5 : TerminalRecordedJetAgreementAt false 3)
    (independent : TerminalRecordedJetAgreement true) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_recorded_jet_agreement
  intro mode i
  cases mode
  · fin_cases i
    · exact terminalGoldenSecondAgreement
    · exact GoldenNumeratorSlopeChecks.BoundedGrid.order3_agreement
    · exact g4
    · exact g5
  · exact independent i

/-- Seven grids of symbolic slope identities suffice for the trajectory theorem. -/
theorem planarFourBodySaari_of_physical_jet_grids
    (golden : ∀ i : Fin 4, i ≠ 0 → PhysicalJetGrid.Checks false i)
    (independent : ∀ i : Fin 4, PhysicalJetGrid.Checks true i) : PlanarFourBodySaari :=
  planarFourBodySaari_of_remaining_jet_agreements
    (fun i hi => PhysicalJetGrid.agreement_of_checks false i (golden i hi))
    (fun i => PhysicalJetGrid.agreement_of_checks true i (independent i))

/-- On the golden branch the fixed-slope calculation discharges all jets at
slope two. The other golden slopes and the independent chart suffice. -/
theorem planarFourBodySaari_of_remaining_jet_agreements_off_two
    (golden : ∀ (i : Fin 4), i ≠ 0 → ∀ (K : Type) [Field K] [CharZero K] (a q h w : K),
      q ≠ 2 → (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0 → h ≠ 0 →
      let p := terminalColumns false a
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (i.val+3)).potentialCoeff (i.val+2) = 0 → terminalRecordedJet false a q h w i = 0)
    (independent : TerminalRecordedJetAgreement true) : PlanarFourBodySaari := by
  refine planarFourBodySaari_of_remaining_jet_agreements ?_ independent
  intro i hi K _ _ a q h w ha hh
  by_cases hq : q = 2
  · subst q
    exact GoldenNumeratorSlopeChecks.numerator_zero_at_two i a h w ha hh
  · exact golden i hi K a q h w hq ha hh

end SaariVerification
