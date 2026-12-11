import SaariVerification.FiniteTriangleGoldenNumeratorSlopeTransfer
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale1
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale2
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale3
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale4
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale5
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale6
import SaariVerification.FiniteTriangleGoldenNumeratorOrder3SlopeTwoScale7
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale1
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale2
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale3
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale4
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale5
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale6
import SaariVerification.FiniteTriangleGoldenNumeratorOrder4SlopeTwoScale7
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale1
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale2
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale3
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale4
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale5
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale6
import SaariVerification.FiniteTriangleGoldenNumeratorOrder5SlopeTwoScale7

namespace SaariVerification.GoldenNumeratorSlopeChecks

open TriangleCoefficient

theorem order3_at_two {K : Type} [Field K] [CharZero K] (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    PhysicalJetGrid.multiplier false 1 a 2 * (h^4 *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 4).potentialCoeff 3) =
      h^1 * terminalRecordedJet false a 2 h w 1 := by
  refine all_scales_at_two 1 ?_ a h w ha hh
  intro s t
  fin_cases s
  · exact order3_scale1 t
  · exact order3_scale2 t
  · exact order3_scale3 t
  · exact order3_scale4 t
  · exact order3_scale5 t
  · exact order3_scale6 t
  · exact order3_scale7 t

theorem order4_at_two {K : Type} [Field K] [CharZero K] (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    PhysicalJetGrid.multiplier false 2 a 2 * (h^5 *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 5).potentialCoeff 4) =
      h^0 * terminalRecordedJet false a 2 h w 2 := by
  refine all_scales_at_two 2 ?_ a h w ha hh
  intro s t
  fin_cases s
  · exact order4_scale1 t
  · exact order4_scale2 t
  · exact order4_scale3 t
  · exact order4_scale4 t
  · exact order4_scale5 t
  · exact order4_scale6 t
  · exact order4_scale7 t

theorem order5_at_two {K : Type} [Field K] [CharZero K] (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    PhysicalJetGrid.multiplier false 3 a 2 * (h^6 *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 6).potentialCoeff 5) =
      h^1 * terminalRecordedJet false a 2 h w 3 := by
  refine all_scales_at_two 3 ?_ a h w ha hh
  intro s t
  fin_cases s
  · exact order5_scale1 t
  · exact order5_scale2 t
  · exact order5_scale3 t
  · exact order5_scale4 t
  · exact order5_scale5 t
  · exact order5_scale6 t
  · exact order5_scale7 t


theorem numerator_zero_at_two {K : Type} [Field K] [CharZero K] (i : Fin 4) (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w)
      (i.val+3)).potentialCoeff (i.val+2) = 0 → terminalRecordedJet false a 2 h w i = 0 := by
  intro p hg jet
  fin_cases i
  · exact terminalGoldenSecondAgreement K a 2 h w ha hh hg jet
  · have e := order3_at_two a h w ha hh hg
    change (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 4).potentialCoeff 3 = 0 at jet
    rw [jet, mul_zero, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hh)
  · have e := order4_at_two a h w ha hh hg
    change (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 5).potentialCoeff 4 = 0 at jet
    rw [jet, mul_zero, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hh)
  · have e := order5_at_two a h w ha hh hg
    change (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) 6).potentialCoeff 5 = 0 at jet
    rw [jet, mul_zero, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hh)


/-- At slope two, the four actual Newtonian potential jets already give
a contradiction at every admissible scale and angle. -/
theorem physical_no_common_zero_at_two {K : Type} [Field K] [CharZero K] (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    (∀ i : Fin 4, (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w)
      (i.val+3)).potentialCoeff (i.val+2) = 0) → False := by
  intro p hg jets
  apply FiniteTriangleGoldenRecordedJet.no_common_root a 2 h w ha hh hg
  exact fun i => numerator_zero_at_two i a h w ha hh hg (jets i)

end SaariVerification.GoldenNumeratorSlopeChecks
