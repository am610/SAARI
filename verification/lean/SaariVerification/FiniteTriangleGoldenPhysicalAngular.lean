import SaariVerification.FiniteTriangleGoldenBoundaryOrders
import SaariVerification.FiniteTriangleGoldenPackedSecondNormalized
import SaariVerification.PolynomialSylvesterRemainder

namespace SaariVerification.TriangleCoefficient

open Polynomial

/-- At every admissible golden point the recorded second jet and the actual
angular input differ by the explicit nonzero scale h⁴D¹⁴. This is a polynomial
identity in the angle, hence applies to each of the three determinant pairs. -/
theorem goldenNormalizedSecond_angular {K : Type*} [Field K] [CharZero K] (φ q : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) φ = 0) :
    let p := terminalColumns false φ
    let V := terminalConicRatios false
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) φ hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∃ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      let c := (h : K)^4 * goldenConicDenominator (1/3 : K) φ q^14
      c ≠ 0 ∧
      (goldenSecondPotentialNormalizationPolynomial φ true).map (eval₂RingHom (evalRingHom q) (h : K)) =
        C c * (terminalClearedPotential false 2).map (eval₂RingHom g (h : K)) := by
  intro p V f hg
  obtain ⟨hφ, _⟩ := triangleGoldenAngular_parameters φ hα
  let x := triangleColumnFromDifferences (1 : K) φ
  have hp : p = (x, x, ![1, 1-φ, φ-2]) := by
    change (triangleProportionalColumn (1-φ), triangleProportionalColumn (1-φ),
      triangleNormalizedReciprocals (1-φ)) = _
    rw [triangle_golden_column φ hφ]
    congr 2
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -1-(1-φ) = φ-2
      ring
  have hg' := hg
  rw [hp] at hg'
  have hd := (goldenConic_parameters φ q hφ hg').2.2.2.2
  obtain ⟨hf, he⟩ := terminalClearedPotential_eval_of_conic false φ q h hα hg
  refine ⟨hf, ?_⟩
  intro g c
  refine ⟨mul_ne_zero (pow_ne_zero _ h.ne_zero) (pow_ne_zero _ hd), ?_⟩
  apply Polynomial.funext
  intro ℓ
  rw [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
  have hr := GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.evaluate_normalizedSecondPotential
    φ q h ℓ hφ h.ne_zero hg'
  have hv := he ℓ 2 (by decide) (by decide)
  change _ = (h : K)^3 * (TriangleJetCoefficients.calculate
    (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q (h : K) ℓ) 3).potentialCoeff 2 at hv
  rw [hp] at hv
  rw [hv]
  change _ = (h : K)^4 * goldenConicDenominator (1/3 : K) φ q ^ 14 * _
  exact hr.trans (by ring)

/-- Replacing the first angular input at a golden point multiplies its
determinant by the corresponding power of the same nonzero constant. -/
theorem goldenNormalizedSecond_determinants {K : Type*} [Field K] [CharZero K] (φ q : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) φ = 0) :
    let p := terminalColumns false φ
    let V := terminalConicRatios false
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) φ hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∃ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      let c := (h : K)^4 * goldenConicDenominator (1/3 : K) φ q^14
      let P := (goldenSecondPotentialNormalizationPolynomial φ true).map (eval₂RingHom (evalRingHom q) (h : K))
      c ≠ 0 ∧ ∀ j : ℕ, let Q := terminalClearedPotential false j
        (polynomialSylvesterMatrix P (Q.map (eval₂RingHom g (h : K))) 2 Q.natDegree).det =
          c ^ Q.natDegree * (terminalPhysicalAngular false j).eval₂ g (h : K) := by
  intro p V f hg
  obtain ⟨hf, hc, hP⟩ := goldenNormalizedSecond_angular φ q h hα hg
  refine ⟨hf, ?_⟩
  intro g c P
  refine ⟨hc, ?_⟩
  intro j Q
  change P = C c * (terminalClearedPotential false 2).map (eval₂RingHom g (h : K)) at hP
  rw [hP, polynomialSylvester_det_scale_left]
  congr 1
  exact ((eval₂RingHom g (h : K)).map_det _ |>.trans (congrArg Matrix.det
    (polynomialSylvesterMatrix_map _ _ _ _ _))).symm

end SaariVerification.TriangleCoefficient
