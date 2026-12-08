import SaariVerification.FiniteTriangleTerminalConic
import SaariVerification.FiniteTriangleMonicBoundary
import SaariVerification.TrueTriplePositiveCertification

namespace SaariVerification.TriangleCoefficient

open Polynomial

/-- Eliminate the physical angle between the second potential coefficient and
coefficient `j`, before dividing out any boundary factors. The right degree
is taken in the symbolic coefficient ring, before specializing the slope. -/
noncomputable def terminalPhysicalAngular (mode : Bool) (j : ℕ) :=
  let F := terminalClearedPotential mode
  (polynomialSylvesterMatrix (F 2) (F j) 2 (F j).natDegree).det

/-- The column parameter in the terminal ring is the golden root itself
in the proportional case and the reciprocal ratio in the independent case. -/
def terminalColumns {K : Type*} [Field K] (mode : Bool) (α : K) :=
  normalizedProfileColumns mode (if mode then α else 1 - α)

theorem terminalColumns_of_canonical {K : Type*} [Field K] [CharZero K]
    {x y ζ : Fin 3 → K} (hp : IsCanonicalNoncubicTriangle x y ζ) :
    ∃ (mode : Bool) (α : K),
      (triangleTerminalProfilePolynomial mode).eval₂ (Int.castRingHom K) α = 0 ∧
        terminalColumns mode α = (x, y, ζ) := by
  rcases hp with ⟨α, hα, rfl, rfl, rfl⟩ | ⟨α, rfl, hα, rfl, rfl⟩
  · refine ⟨false, α, ?_, ?_⟩
    · change (polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).eval₂ (Int.castRingHom K) α = 0
      rw [← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients]
      simp only [List.map_cons, List.map_nil, map_neg, map_one, hornerCoefficients, mul_zero, add_zero]
      linear_combination hα
    · change (triangleProportionalColumn (1 - α), triangleProportionalColumn (1 - α),
        triangleNormalizedReciprocals (1 - α)) = _
      rw [triangle_golden_column α hα]
      congr 2
      funext i
      fin_cases i
      · rfl
      · rfl
      · change -1 - (1 - α) = α - 2
        ring
  · refine ⟨true, α, ?_, rfl⟩
    change (triangleProfilePolynomial true).eval₂ (Int.castRingHom K) α = 0
    rw [eval₂_triangleProfilePolynomial]
    exact hα

theorem conic_scale_boundary_ne_zero {K : Type*} [Field K] (x y ζ : Fin 3 → K) (q h : K)
    (hh : h ≠ 0) (hg : ConicDenominatorsNonzero x y ζ q) :
    let d := x 2 - x 0
    let c := d / (x 2 - x 1)
    (finiteTriangleScaleBoundary c⁻¹ (x 2 / d)).eval q ≠ 0 := by
  intro d c
  obtain ⟨h0, h1, hD, hu, hv, hb, ha, _⟩ := hg
  exact finiteTriangleScaleBoundary_eval_ne_zero d (x 2) c q h h0 (div_ne_zero h0 h1)
    (finiteTriangleConicBoundary_ne_zero d (x 2) c q h h0 hh hD hu hv hb ha)

/-- Every admissible physical seed annihilating all four jets sends all
three unsaturated angular determinants to zero at the same scale. -/
theorem terminalPhysicalAngular_vanish_of_jets {K : Type*} [Field K] [CharZero K]
    (mode : Bool) (α q ℓ : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial mode).eval₂ (Int.castRingHom K) α = 0) :
    let p := terminalColumns mode α
    let V := terminalConicRatios mode
    let f := eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (∀ j : ℕ, 2 ≤ j → j ≤ 5 →
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q (h : K) ℓ)
        (j + 1)).potentialCoeff j = 0) →
    ∃ hf : f (denominatorProduct V) ≠ 0,
      let g := IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
      ∀ j : ℕ, 3 ≤ j → j ≤ 5 → (terminalPhysicalAngular mode j).eval₂ g (h : K) = 0 := by
  intro p V f hg hJets
  obtain ⟨hf, hF⟩ := terminalClearedPotential_eq_zero_of_conic mode α q ℓ h hα hg
  refine ⟨hf, ?_⟩
  intro g j hj h5
  have hdeg : (terminalClearedPotential mode 2).natDegree ≤ 2 :=
    TriangleExteriorPolynomialData.clearedPotential_angularDegree_le _ _ 2
  exact polynomialSylvester_map_det_eq_zero_of_common_root (eval₂RingHom g (h : K))
    _ _ 2 _ (by omega) hdeg le_rfl ℓ (hF 2 (by decide) (by decide) (hJets 2 (by decide) (by decide)))
    (hF j (by omega) h5 (hJets j (by omega) h5))

end SaariVerification.TriangleCoefficient
