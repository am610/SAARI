import SaariVerification.FiniteTriangleVerifiedBoundaryOrders
import SaariVerification.FiniteTriangleGoldenPhysicalAngular

namespace SaariVerification

open Polynomial TriangleCoefficient

/-- The golden determinant comparisons can use the checked polynomial for the
second jet. Only the right angular input is still a physical jet polynomial. -/
def GoldenNormalizedAngularFactorization : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (φ q : K) (h : Kˣ)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) φ = 0),
    let p := terminalColumns false φ
    let V := terminalConicRatios false
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) φ ha) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    ∀ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      let P := (goldenSecondPotentialNormalizationPolynomial φ true).map
        (eval₂RingHom (evalRingHom q) (h : K))
      ∀ i : Fin 3, let Q := terminalClearedPotential false (i.val+3)
        ∃ u : K, u ≠ 0 ∧ (polynomialSylvesterMatrix P (Q.map (eval₂RingHom g (h : K))) 2 Q.natDegree).det =
          u * (terminalExactAngular false φ i).eval₂ (evalRingHom q) (h : K)

theorem terminalGoldenFactorization_of_normalized
    (H : GoldenNormalizedAngularFactorization) : TerminalAngularFactorization false := by
  intro K _ _ φ q h ha p V f hg hf g i
  let n := (terminalClearedPotential false (i.val+3)).natDegree
  let c := (h : K)^4 * goldenConicDenominator (1/3 : K) φ q^14
  obtain ⟨hf', hc, hdet⟩ := goldenNormalizedSecond_determinants φ q h ha hg
  obtain ⟨u, hu, hm⟩ := H K φ q h ha hg hf' i
  have eq := (hdet (i.val+3)).symm.trans hm
  change c^n * (terminalPhysicalAngular false (i.val+3)).eval₂ g (h : K) =
    u * (terminalExactAngular false φ i).eval₂ (evalRingHom q) (h : K) at eq
  have hpow : c^n ≠ 0 := pow_ne_zero _ hc
  refine ⟨u / c^n, div_ne_zero hu hpow, ?_⟩
  apply mul_left_cancel₀ hpow
  rw [eq]
  field_simp [hpow]

theorem planarFourBodySaari_of_normalized_angular_factorizations
    (golden : GoldenNormalizedAngularFactorization)
    (independent : TerminalAngularFactorization true) : PlanarFourBodySaari := by
  apply planarFourBodySaari_of_angular_factorizations
  intro m
  cases m
  · exact terminalGoldenFactorization_of_normalized golden
  · exact independent

end SaariVerification
