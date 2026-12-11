import SaariVerification.FiniteTriangleGoldenNumeratorSlopeChecks
import SaariVerification.FiniteTriangleGoldenPackedJetRing

namespace SaariVerification.GoldenNumeratorSlopeChecks.SlopeReplay
open GoldenConicPolynomials NewtonianTrajectory.RectangleCertificate TriangleCoefficient PhysicalJetGrid
open ComputablePolynomial (C X)
open PackedJet (PackedSlope packSlope)
noncomputable section
abbrev Inverses := ComputablePolynomial PackedSlope
def rat : ℚ →+* PackedSlope := packSlope.comp rationalSlope
def shape : PackedSlope := packSlope (C phi)
def variableQ : PackedSlope := packSlope slope
def commonD : PackedSlope := packSlope denominator
def replayAt (i : Fin 4) (s t : Fin 7) : Inverses :=
  let c : ℚ →+* Inverses := C.comp rat
  let h : ℚ := s.val+1
  goldenConicPotentialReplay c (C shape) (C variableQ) (c h) (c h⁻¹) X (c (t.val : ℚ)) (i.val+2)
def phys (i : Fin 4) (s t : Fin 7) : PackedSlope :=
  let h : ℚ := s.val+1
  let p := replayAt i s t
  let n := p.data.length - 1
  multiplierModel (rat (1/3)) shape variableQ i * ((rat h)^(i.val+3) * p.clearedEval n commonD 1)
def archived (i : Fin 4) (s t : Fin 7) : PackedSlope :=
  let h := rat ((s.val : ℚ)+1)
  let n := (replayAt i s t).data.length - 1
  commonD^n * (h^(i.val%2) * PhysicalJetGrid.archive false i shape variableQ h (rat (t.val : ℚ)))

/-- A single equality in the packed slope polynomial ring certifies its grid
point simultaneously at every admissible slope and either golden root. -/
theorem transfer (i : Fin 4) (s t : Fin 7) (cell : phys i s t = archived i s t) :
    ExactCell false i s t := by
  intro K _ _ a q ha p hg h w j
  obtain ⟨hφ, _⟩ := triangleGoldenAngular_parameters a ha
  let x := triangleColumnFromDifferences (1 : K) a
  have hp : p = (x, x, ![1, 1-a, a-2]) := by
    change (triangleProportionalColumn (1-a), triangleProportionalColumn (1-a),
      triangleNormalizedReciprocals (1-a)) = _
    rw [triangle_golden_column a hφ]
    congr 2
    funext k
    fin_cases k
    · rfl
    · rfl
    · change -1-(1-a) = a-2
      ring
  rw [hp] at hg ⊢
  let f := PackedJet.evaluateSlope a q hφ
  let den := goldenConicDenominator (1/3 : K) a q
  let g := ComputablePolynomial.eval₂ f den⁻¹
  have pack (v : Slope) : f (packSlope v) = GoldenConicPolynomials.evaluateSlope a hφ q v :=
    DFunLike.congr_fun (PackedJet.evaluateSlope_comp_packSlope a q hφ) v
  have hf : f shape = a := (pack _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi a hφ))
  have hq : f variableQ = q := (pack _).trans (ComputablePolynomial.eval₂_X _ _)
  have hd : f commonD = den := (pack _).trans (evaluateSlope_denominator_eq a hφ q)
  have hn : den ≠ 0 := (goldenConic_parameters a q hφ hg).2.2.2.2
  have hRat : f.comp rat = Rat.castHom K := Subsingleton.elim _ _
  have hν (v : ℚ) : f (rat v) = (Rat.castHom K) v := DFunLike.congr_fun hRat v
  have hr : f (rat (1/3)) = (1/3 : K) := by rw [hν, map_div₀, map_one, map_ofNat]
  let z : ℚ := s.val+1
  have hz : f (rat z) = h := by simp [hν, h, z]
  have hzi : f (rat z⁻¹) = h⁻¹ := by rw [hν, map_inv₀, ← hν, hz]
  have hy : f (rat (t.val : ℚ)) = w := by simp [hν, w]
  let c : ℚ →+* Inverses := C.comp rat
  have hc (v : ℚ) : g (c v) = f (rat v) := ComputablePolynomial.eval₂_C _ _ _
  have hShape : g (C shape) = a := (ComputablePolynomial.eval₂_C _ _ _).trans hf
  have hQ : g (C variableQ) = q := (ComputablePolynomial.eval₂_C _ _ _).trans hq
  have hX : g X = den⁻¹ := ComputablePolynomial.eval₂_X _ _
  have bare := map_goldenConicPotentialReplay g c (C shape) (C variableQ) (c z) (c z⁻¹) X (c (t.val : ℚ)) j
  rw [hShape, hQ, hc z⁻¹, hzi, hc z, hz, hX, hc (t.val : ℚ), hy] at bare
  have hphys := bare hφ rfl rfl hg
  change g (replayAt i s t) = _ at hphys
  let r := replayAt i s t
  let n := r.data.length - 1
  have hclear := ComputablePolynomial.map_clearedEval f r n commonD 1 den⁻¹
    (by rw [hd, map_one, mul_inv_cancel₀ hn]) (by dsimp only [n]; omega)
  change f (r.clearedEval n commonD 1) = f commonD ^ n * g (replayAt i s t) at hclear
  rw [hd, hphys] at hclear
  have he := congrArg f cell
  change f (multiplierModel (rat (1/3)) shape variableQ i * ((rat z)^(j+1) * r.clearedEval n commonD 1)) =
    f (commonD^n * ((rat z)^(i.val%2) * archive false i shape variableQ (rat z) (rat (t.val : ℚ)))) at he
  simp only [map_mul, map_pow, map_model, hr, hf, hq, map_archive, hz, hy, hd, hclear,
    model_eq a q i ha, archive_eq] at he
  apply mul_left_cancel₀ (pow_ne_zero n hn)
  linear_combination he
end
end SaariVerification.GoldenNumeratorSlopeChecks.SlopeReplay
