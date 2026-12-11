import SaariVerification.FiniteTriangleGoldenRecordedJetExclusion
import SaariVerification.FiniteTriangleGoldenSecondNumeratorBridge

namespace SaariVerification

open Polynomial TriangleCoefficient

/-- The physical potential coefficient and its exported numerator vanish together
in the direction needed for the trajectory theorem. -/
def TerminalRecordedJetAgreementAt (mode : Bool) (i : Fin 4) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a q h w : K),
    (triangleTerminalProfilePolynomial mode).eval₂ (Int.castRingHom K) a = 0 →
    h ≠ 0 →
    let p := terminalColumns mode a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
        (i.val + 2 + 1)).potentialCoeff (i.val + 2) = 0 → terminalRecordedJet mode a q h w i = 0


def TerminalRecordedJetAgreement (mode : Bool) : Prop := ∀ i, TerminalRecordedJetAgreementAt mode i

theorem terminalGoldenSecondAgreement : TerminalRecordedJetAgreementAt false 0 := by
  intro K _ _ a q h w ha hh p hg hz
  exact GoldenSecondNumerator.physical_zero a q h w ha hh hg hz

/-- The four physical golden coefficients cannot all vanish once the three
remaining archived numerators have been identified at orders 3, 4 and 5. -/
theorem goldenPhysicalJets_incompatible_of_higher_agreement
    (higher : ∀ i : Fin 4, i ≠ 0 → TerminalRecordedJetAgreementAt false i)
    {K : Type} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ i : Fin 4, (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w)
      (i.val + 2 + 1)).potentialCoeff (i.val + 2) = 0) → False := by
  intro p hg hjet
  apply FiniteTriangleGoldenRecordedJet.no_common_root a q h w ha hh hg
  intro i
  by_cases hi : i = 0
  · subst i
    exact terminalGoldenSecondAgreement K a q h w ha hh hg (hjet 0)
  · exact higher i hi K a q h w ha hh hg (hjet i)

end SaariVerification
