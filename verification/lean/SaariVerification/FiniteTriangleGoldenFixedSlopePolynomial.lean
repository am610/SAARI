import SaariVerification.FiniteTriangleGoldenPotentialSample

namespace SaariVerification.GoldenConicPolynomials.FixedSlope

open NewtonianTrajectory.RectangleCertificate
open ComputablePolynomial (C X)

def Scale := ComputablePolynomial Shape
instance : CommRing Scale := inferInstanceAs (CommRing (ComputablePolynomial Shape))
instance : DecidableEq Scale := inferInstanceAs (DecidableEq (ComputablePolynomial Shape))

def Angular := ComputablePolynomial Scale
instance : CommRing Angular := inferInstanceAs (CommRing (ComputablePolynomial Scale))
instance : DecidableEq Angular := inferInstanceAs (DecidableEq (ComputablePolynomial Scale))

def InverseScale := ComputablePolynomial Angular
instance : CommRing InverseScale := inferInstanceAs (CommRing (ComputablePolynomial Angular))
instance : DecidableEq InverseScale := inferInstanceAs (DecidableEq (ComputablePolynomial Angular))

def liftShape : Shape →+* InverseScale := C.comp (C.comp C)
def scale : Scale := X
def angular : Angular := X
def inverseScale : InverseScale := X

def replay (j : ℕ) : InverseScale :=
  goldenConicPotentialReplay (liftShape.comp SparseSquareExtension.C) (liftShape phi) 2
    (C (C scale)) inverseScale (liftShape (invertShape sampleDenominator)) (C angular) j

def expected : Angular := ComputablePolynomial.ofList (R := Scale) [
  ComputablePolynomial.ofList (R := Shape) [0, 0, 0, 0, ⟨191219/13072, 92137/13072⟩, ⟨158352996905/47045881, -33143650515/47045881⟩, ⟨-859674369184/2476099, 388240037696/2476099⟩, ⟨-577280/3, 774400/9⟩],
  ComputablePolynomial.ofList (R := Shape) [0, 0, 0, 0, 0, ⟨7424/43, -8960/129⟩, 0, 0],
  ComputablePolynomial.ofList (R := Shape) [0, 0, 0, 0, ⟨-3187540/294937, 5222140/294937⟩, ⟨13952/43, -6144/43⟩, 0, 0]]

set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
theorem golden_second_polynomial_at_slope_two :
    ComputablePolynomial.clearedEval (replay 2) 7 (C scale) 1 = expected := by
  decide +kernel

set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem inverse_scale_length : (ComputablePolynomial.data (replay 2)).length ≤ 8 := by
  decide +kernel

private theorem inverse_denominator : sampleDenominator * invertShape sampleDenominator = 1 := by
  decide +kernel

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluate the verified polynomial in the scale and angular variables
at the canonical golden slope two. -/
def evaluate (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (h ℓ : K) : Angular →+* K :=
  ComputablePolynomial.eval₂ (ComputablePolynomial.eval₂ (evaluateShape φ hφ) h) ℓ

set_option maxHeartbeats 7500000 in
/-- The complete second potential polynomial at slope two specializes
for every admissible scale and angular value. -/
theorem evaluate_expected_eq_potential (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (h ℓ : K) (hh : h ≠ 0)
    (hChart : let x := triangleColumnFromDifferences (1 : K) φ
      TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - φ, φ - 2] 2) :
    let x := triangleColumnFromDifferences (1 : K) φ
    evaluate φ hφ h ℓ expected = h ^ 7 *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x x ![1, 1 - φ, φ - 2] 2 h ℓ) 3).potentialCoeff 2 := by
  intro x
  let f := evaluateShape φ hφ
  let g := evaluate φ hφ h ℓ
  let E : InverseScale →+* K := ComputablePolynomial.eval₂ g h⁻¹
  have hLift (a : Shape) : E (liftShape a) = f a := by
    exact (ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
      (ComputablePolynomial.eval₂_C _ _ _))
  have hScale : g (C scale) = h :=
    (ComputablePolynomial.eval₂_C _ _ _).trans (ComputablePolynomial.eval₂_X _ _)
  have hTwo : E (2 : InverseScale) = 2 := map_ofNat E 2
  have hDen : f sampleDenominator = goldenConicDenominator (1 / 3 : K) φ 2 := by
    have hRat : f.comp SparseSquareExtension.C = Rat.castHom K := Subsingleton.elim _ _
    have hThird : f (SparseSquareExtension.C (1 / 3)) = (1 / 3 : K) := by
      change (f.comp SparseSquareExtension.C) (1 / 3) = _
      rw [hRat, map_div₀, map_one, map_ofNat]
    unfold sampleDenominator goldenConicDenominator
    simp only [map_mul, map_goldenConicSlopeFactors, hThird, evaluateShape_phi, map_ofNat, f]
  have hRecip : f (invertShape sampleDenominator) = (goldenConicDenominator (1 / 3 : K) φ 2)⁻¹ := by
    have he := congrArg f inverse_denominator
    rw [map_mul, map_one, hDen] at he
    exact (inv_eq_of_mul_eq_one_right he).symm
  have hRaw := map_goldenConicPotentialReplay E (liftShape.comp SparseSquareExtension.C)
    (liftShape phi) 2 (C (C scale)) inverseScale (liftShape (invertShape sampleDenominator)) (C angular) 2
  have hPhi : E (liftShape phi) = φ := (hLift _).trans (evaluateShape_phi _ _)
  have hH : E (C (C scale)) = h := (ComputablePolynomial.eval₂_C _ _ _).trans hScale
  have hHi : E inverseScale = h⁻¹ := ComputablePolynomial.eval₂_X _ _
  have hDi : E (liftShape (invertShape sampleDenominator)) = _ := (hLift _).trans hRecip
  have hEll : E (C angular) = ℓ := (ComputablePolynomial.eval₂_C _ _ _).trans
    (ComputablePolynomial.eval₂_X _ _)
  rw [hPhi, hTwo, hH, hHi, hDi, hEll] at hRaw
  have hJet := hRaw hφ rfl rfl hChart
  change E (replay 2) = _ at hJet
  change g expected = _
  rw [← golden_second_polynomial_at_slope_two,
    ComputablePolynomial.map_clearedEval g (replay 2) 7 (C scale) 1 h⁻¹
      (by rw [hScale, map_one, mul_inv_cancel₀ hh]) inverse_scale_length, hScale]
  exact congrArg (h ^ 7 * ·) hJet

end

end SaariVerification.GoldenConicPolynomials.FixedSlope
