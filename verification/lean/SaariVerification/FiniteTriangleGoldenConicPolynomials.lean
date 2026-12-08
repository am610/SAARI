import SaariVerification.FiniteTriangleGoldenConicReplay
import SaariVerification.ComputablePolynomial
import SaariVerification.SparseSquareExtension

namespace SaariVerification.GoldenConicPolynomials

open NewtonianTrajectory.RectangleCertificate
open ComputablePolynomial (C X)

abbrev Shape := SparseSquareExtension ℚ 5
def Slope := ComputablePolynomial Shape
instance : CommRing Slope := inferInstanceAs (CommRing (ComputablePolynomial Shape))
instance : DecidableEq Slope := inferInstanceAs (DecidableEq (ComputablePolynomial Shape))
def Scale := ComputablePolynomial Slope
instance : CommRing Scale := inferInstanceAs (CommRing (ComputablePolynomial Slope))
instance : DecidableEq Scale := inferInstanceAs (DecidableEq (ComputablePolynomial Slope))
def Angular := ComputablePolynomial Scale
instance : CommRing Angular := inferInstanceAs (CommRing (ComputablePolynomial Scale))
instance : DecidableEq Angular := inferInstanceAs (DecidableEq (ComputablePolynomial Scale))
def InverseScale := ComputablePolynomial Angular
instance : CommRing InverseScale := inferInstanceAs (CommRing (ComputablePolynomial Angular))
instance : DecidableEq InverseScale := inferInstanceAs (DecidableEq (ComputablePolynomial Angular))
def InverseSlopeProduct := ComputablePolynomial InverseScale
instance : CommRing InverseSlopeProduct := inferInstanceAs (CommRing (ComputablePolynomial InverseScale))
instance : DecidableEq InverseSlopeProduct := inferInstanceAs (DecidableEq (ComputablePolynomial InverseScale))

def phi : Shape := ⟨1 / 2, 1 / 2⟩
def rationalSlope : ℚ →+* Slope := C.comp SparseSquareExtension.C
def rationalReplay : ℚ →+* InverseSlopeProduct := C.comp (C.comp (C.comp (C.comp rationalSlope)))
def slope : Slope := X
def scale : Scale := X
def angle : Angular := X
def inverseScale : InverseScale := X
def inverseSlopeProduct : InverseSlopeProduct := X

def replay (j : ℕ) : InverseSlopeProduct :=
  goldenConicPotentialReplay rationalReplay (C (C (C (C (C phi))))) (C (C (C (C slope))))
    (C (C (C scale))) (C inverseScale) inverseSlopeProduct (C (C angle)) j

def denominator : Slope := goldenConicDenominator (rationalSlope (1 / 3)) (C phi) slope

def denominatorPower (j : ℕ) : ℕ := (ComputablePolynomial.data (replay j)).length - 1

def clearedSlope (j : ℕ) : InverseScale :=
  ComputablePolynomial.clearedEval (replay j) (denominatorPower j) (C (C (C denominator))) 1

def scalePower (j : ℕ) : ℕ := (ComputablePolynomial.data (clearedSlope j)).length - 1

/-- Clear both inverse variables of the computed potential jet. -/
def cleared (j : ℕ) : Angular :=
  ComputablePolynomial.clearedEval (clearedSlope j) (scalePower j) (C scale) 1

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def evaluateShape (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) : Shape →+* K :=
  let h : (2 * φ - 1) ^ 2 = Rat.castHom K (5 : ℚ) := by
    norm_num
    linear_combination 4 * hφ
  (SquareExtension.lift (Rat.castHom K) (2 * φ - 1) h).comp SparseSquareExtension.toSquareExtension

theorem evaluateShape_phi (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) : evaluateShape φ hφ phi = φ := by
  change Rat.castHom K (1 / 2) + Rat.castHom K (1 / 2) * (2 * φ - 1) = φ
  simp only [map_div₀, map_one, map_ofNat]
  ring

def evaluateSlope (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q : K) : Slope →+* K :=
  ComputablePolynomial.eval₂ (evaluateShape φ hφ) q

def evaluateScale (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q h : K) : Scale →+* K :=
  ComputablePolynomial.eval₂ (evaluateSlope φ hφ q) h

def evaluate (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q h ℓ : K) : Angular →+* K :=
  ComputablePolynomial.eval₂ (evaluateScale φ hφ q h) ℓ

private theorem evaluateSlope_denominator (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q : K) :
    evaluateSlope φ hφ q denominator = goldenConicDenominator (1 / 3 : K) φ q := by
  let f := evaluateSlope φ hφ q
  have hq : f slope = q := ComputablePolynomial.eval₂_X _ _
  have hα : f (C phi) = φ := (ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi φ hφ)
  have hν : f.comp rationalSlope = Rat.castHom K := Subsingleton.elim _ _
  have hThird : f (rationalSlope (1 / 3)) = (1 / 3 : K) := by
    change (f.comp rationalSlope) (1 / 3) = _
    rw [hν, map_div₀, map_one, map_ofNat]
  change f denominator = _
  dsimp only [denominator, goldenConicDenominator]
  simp only [map_mul, map_goldenConicSlopeFactors, hq, hα, hThird]

theorem evaluateSlope_denominator_eq (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q : K) :
    evaluateSlope φ hφ q denominator = goldenConicDenominator (1 / 3 : K) φ q :=
  evaluateSlope_denominator φ hφ q

set_option maxHeartbeats 6500000 in
/-- Exact specialization of the polynomial obtained by clearing the
formal inverses. -/
theorem evaluate_cleared (φ : K) (hφ : φ ^ 2 - φ - 1 = 0) (q h ℓ : K) (j : ℕ)
    (hh : h ≠ 0)
    (hGeom : let x := triangleColumnFromDifferences (1 : K) φ
      TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - φ, φ - 2] q) :
    let x := triangleColumnFromDifferences (1 : K) φ
    evaluate φ hφ q h ℓ (cleared j) =
      h ^ scalePower j * goldenConicDenominator (1 / 3 : K) φ q ^ denominatorPower j *
        (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x x ![1, 1 - φ, φ - 2] q h ℓ)
          (j + 1)).potentialCoeff j := by
  intro x
  let den := goldenConicDenominator (1 / 3 : K) φ q
  let f := evaluate φ hφ q h ℓ
  let fInv : InverseScale →+* K := ComputablePolynomial.eval₂ f h⁻¹
  let fFull : InverseSlopeProduct →+* K := ComputablePolynomial.eval₂ fInv den⁻¹
  have hScale : f (C scale) = h := by
    exact (ComputablePolynomial.eval₂_C _ _ _).trans (ComputablePolynomial.eval₂_X _ _)
  have hDen : fInv (C (C (C denominator))) = den := by
    exact (ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
      ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateSlope_denominator φ hφ q)))
  have hDen₀ : den ≠ 0 := (goldenConic_parameters φ q hφ hGeom).2.2.2.2
  have hBare := map_goldenConicPotentialReplay fFull rationalReplay (C (C (C (C (C phi)))))
    (C (C (C (C slope)))) (C (C (C scale))) (C inverseScale) inverseSlopeProduct (C (C angle)) j
  have hφ' : fFull (C (C (C (C (C phi))))) = φ :=
    (ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
      ((ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
        ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi φ hφ)))))
  have hq' : fFull (C (C (C (C slope)))) = q :=
    (ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
      ((ComputablePolynomial.eval₂_C _ _ _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans
        (ComputablePolynomial.eval₂_X _ _))))
  have hh' : fFull (C (C (C scale))) = h := (ComputablePolynomial.eval₂_C _ _ _).trans
    ((ComputablePolynomial.eval₂_C _ _ _).trans hScale)
  have hhi' : fFull (C inverseScale) = h⁻¹ := (ComputablePolynomial.eval₂_C _ _ _).trans
    (ComputablePolynomial.eval₂_X _ _)
  have hdi' : fFull inverseSlopeProduct = den⁻¹ := ComputablePolynomial.eval₂_X _ _
  have hℓ' : fFull (C (C angle)) = ℓ := (ComputablePolynomial.eval₂_C _ _ _).trans
    ((ComputablePolynomial.eval₂_C _ _ _).trans (ComputablePolynomial.eval₂_X _ _))
  rw [hφ', hq', hh', hhi', hdi', hℓ'] at hBare
  change f (cleared j) = _
  have hFirst := ComputablePolynomial.map_clearedEval fInv (replay j) (denominatorPower j)
    (C (C (C denominator))) 1 den⁻¹ (by rw [hDen, map_one, mul_inv_cancel₀ hDen₀])
    (by unfold denominatorPower; omega)
  have hSecond := ComputablePolynomial.map_clearedEval f (clearedSlope j) (scalePower j)
    (C scale) 1 h⁻¹ (by rw [hScale, map_one, mul_inv_cancel₀ hh]) (by unfold scalePower; omega)
  change fInv (clearedSlope j) = fInv _ ^ denominatorPower j * fFull (replay j) at hFirst
  change f (cleared j) = f _ ^ scalePower j * fInv (clearedSlope j) at hSecond
  have hJet := hBare hφ rfl rfl hGeom
  change fFull (replay j) = _ at hJet
  rw [hSecond, hFirst, hDen, hScale, hJet, mul_assoc]

end

end SaariVerification.GoldenConicPolynomials
