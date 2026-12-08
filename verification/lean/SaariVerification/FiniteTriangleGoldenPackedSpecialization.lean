import SaariVerification.FiniteTriangleGoldenPackedJet

namespace SaariVerification.GoldenConicPolynomials.PackedJet

open scoped SparseJet
open TriangleJetCoefficients (calculateWith)
open ComputableMonoidAlgebra (C eval₂_monomial)

noncomputable section

private def evaluateReplay {K : Type*} [CommRing K] (f : PackedSlope →+* K) (h ℓ hi di : K) :
    ReplayRing →+* K :=
  ComputableMonoidAlgebra.eval₂ f (SparseJet.evaluateMonomialHom h ℓ hi di)

private theorem evaluateReplay_C {K : Type*} [CommRing K] (f : PackedSlope →+* K)
    (h ℓ hi di : K) (a : PackedSlope) :
    evaluateReplay f h ℓ hi di (C a) = f a := by
  change ComputableMonoidAlgebra.eval₂ f (SparseJet.evaluateMonomialHom h ℓ hi di)
    (ComputableMonoidAlgebra.monomial 0 a) = _
  rw [eval₂_monomial]
  change f a * (SparseJet.evaluateMonomialHom h ℓ hi di) 1 = _
  rw [map_one, mul_one]

private theorem evaluateReplay_variables {K : Type*} [CommRing K] (f : PackedSlope →+* K) (h ℓ hi di : K) :
    evaluateReplay f h ℓ hi di scaleVar = h ∧ evaluateReplay f h ℓ hi di angleVar = ℓ ∧
      evaluateReplay f h ℓ hi di invScaleVar = hi ∧ evaluateReplay f h ℓ hi di invDenVar = di := by
  simp only [evaluateReplay, scaleVar, angleVar, invScaleVar, invDenVar, eval₂_monomial, map_one]
  change 1 * (h ^ 1 * ℓ ^ 0 * hi ^ 0 * di ^ 0) = h ∧
    1 * (h ^ 0 * ℓ ^ 1 * hi ^ 0 * di ^ 0) = ℓ ∧
    1 * (h ^ 0 * ℓ ^ 0 * hi ^ 1 * di ^ 0) = hi ∧
    1 * (h ^ 0 * ℓ ^ 0 * hi ^ 0 * di ^ 1) = di
  simp

variable {K : Type*} [Field K] [CharZero K]

/-- Interpret the two formal inverses as the inverses in the conic chart. -/
def evaluatePhysical (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) : ReplayRing →+* K :=
  evaluateReplay (evaluateSlope φ q hφ) h ℓ h⁻¹ (goldenConicDenominator (1 / 3 : K) φ q)⁻¹

theorem evaluatePhysical_monomial (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (degree : SparseJet.Degrees) (a : PackedSlope) :
    evaluatePhysical φ q h ℓ hφ (ComputableMonoidAlgebra.monomial degree a) =
      evaluateSlope φ q hφ a * (h ^ degree.1 * ℓ ^ degree.2.1 * (h⁻¹) ^ degree.2.2.1 *
        ((goldenConicDenominator (1 / 3 : K) φ q)⁻¹) ^ degree.2.2.2) := by
  rw [evaluatePhysical, evaluateReplay, eval₂_monomial]
  rfl

theorem evaluatePhysical_ofEntries (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (entries : List (SparseJet.Degrees × PackedSlope)) (hn : (entries.map Prod.fst).Nodup) :
    evaluatePhysical φ q h ℓ hφ (ComputableMonoidAlgebra.ofEntries entries) =
      (entries.map (fun (degree, a) => evaluatePhysical φ q h ℓ hφ
        (ComputableMonoidAlgebra.monomial degree a))).sum := by
  rw [evaluatePhysical, evaluateReplay, ComputableMonoidAlgebra.eval₂_ofEntries _ _ _ hn]
  congr 1
  apply List.map_congr_left
  rintro ⟨degree, a⟩ _
  simp only [evaluatePhysical, evaluateReplay, eval₂_monomial]

private theorem evaluatePhysical_liftSlope (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    (evaluatePhysical φ q h ℓ hφ).comp liftSlope = GoldenConicPolynomials.evaluateSlope φ hφ q := by
  apply RingHom.ext
  intro p
  change evaluateReplay (evaluateSlope φ q hφ) h ℓ h⁻¹
    (goldenConicDenominator (1 / 3 : K) φ q)⁻¹ (C (packSlope p)) = _
  rw [evaluateReplay_C]
  exact DFunLike.congr_fun (evaluateSlope_comp_packSlope φ q hφ) p

/-- The packed potential replay gives the physical conic coefficient
at every admissible slope. -/
theorem evaluatePhysical_potentialCoeff (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) (j : ℕ) :
    let x := triangleColumnFromDifferences (1 : K) φ
    TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - φ, φ - 2] q →
      evaluatePhysical φ q h ℓ hφ ((calculateWith scalars seed (j + 1)).potentialCoeff j) =
        (TriangleJetCoefficients.calculate
          (TriangleJetSeed.ofConic x x ![1, 1 - φ, φ - 2] q h ℓ) (j + 1)).potentialCoeff j := by
  intro x hGeom
  let f := evaluatePhysical φ q h ℓ hφ
  let den := goldenConicDenominator (1 / 3 : K) φ q
  have hLift := evaluatePhysical_liftSlope φ q h ℓ hφ
  have hPhi : f (liftSlope (ComputablePolynomial.C phi)) = φ :=
    (DFunLike.congr_fun hLift _).trans
      ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi φ hφ))
  have hSlope : f (liftSlope slope) = q :=
    (DFunLike.congr_fun hLift _).trans (ComputablePolynomial.eval₂_X _ _)
  obtain ⟨hScale,hAngle,hInvScale,hInvDen⟩ :=
    evaluateReplay_variables (evaluateSlope φ q hφ) h ℓ h⁻¹ den⁻¹
  change f scaleVar = h at hScale
  change f angleVar = ℓ at hAngle
  change f invScaleVar = h⁻¹ at hInvScale
  change f invDenVar = den⁻¹ at hInvDen
  have hReplay : goldenConicPotentialReplay rational (liftSlope (ComputablePolynomial.C phi))
      (liftSlope slope) scaleVar invScaleVar invDenVar angleVar j =
      (calculateWith scalars seed (j + 1)).potentialCoeff j := by
    unfold goldenConicPotentialReplay scalars seed rational
    rw [TriangleJetCoefficients.potentialCoeff_replayWith_ring_eq, goldenConicRecordedSeedReplay_eq]
  have he := map_goldenConicPotentialReplay f rational (liftSlope (ComputablePolynomial.C phi))
    (liftSlope slope) scaleVar invScaleVar invDenVar angleVar j (by simpa only [hPhi] using hφ)
    (by rw [hInvScale, hScale]) (by rw [hInvDen, hPhi, hSlope]) (by simpa only [hPhi, hSlope] using hGeom)
  rw [hReplay, hPhi, hSlope, hScale, hAngle] at he
  exact he

end

end SaariVerification.GoldenConicPolynomials.PackedJet
