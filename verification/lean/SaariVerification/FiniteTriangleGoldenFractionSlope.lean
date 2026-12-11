import SaariVerification.FiniteTriangleGoldenReplayGrid
import SaariVerification.FiniteTriangleGoldenPackedJetRing
import SaariVerification.PowerDenominatorFraction

namespace SaariVerification.GoldenNumeratorSlopeChecks.Fractions
open GoldenConicPolynomials NewtonianTrajectory.RectangleCertificate TriangleCoefficient PhysicalJetGrid
open PackedJet (PackedSlope packSlope)
open scoped BigOperators
noncomputable section
def rat : ℚ →+* PackedSlope := packSlope.comp rationalSlope
def shape : PackedSlope := packSlope (ComputablePolynomial.C phi)
def varQ : PackedSlope := packSlope slope
def den : PackedSlope := packSlope denominator
abbrev Frac := PowerDenominatorFraction.Fraction den
def c : PackedSlope →+* Frac := PowerDenominatorFraction.C den
def phys (i : Fin 4) (s t : Fin 7) : Frac :=
  let ν := c.comp rat
  let h : ℚ := s.val+1
  c (multiplierModel (rat (1/3)) shape varQ i * (rat h)^(i.val+3)) *
    goldenConicPotentialReplay ν (c shape) (c varQ) (ν h) (ν h⁻¹)
      (PowerDenominatorFraction.inverse den) (ν (t.val : ℚ)) (i.val+2)
def archived (i : Fin 4) (s t : Fin 7) : Frac :=
  let h := rat ((s.val : ℚ)+1)
  c (h^(i.val%2) * PhysicalJetGrid.archive false i shape varQ h (rat (t.val : ℚ)))
/-- A single equality in the packed slope polynomial ring certifies its grid
point simultaneously at every admissible slope and either golden root. -/
theorem transfer (i : Fin 4) (s t : Fin 7) (cell : phys i s t = archived i s t) :
    ExactCell false i s t := by
  intro K _ _ a q ha p hg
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
  have hg' := hg
  rw [hp] at hg'
  let f := PackedJet.evaluateSlope a q hφ
  have pack (v : Slope) : f (packSlope v) = GoldenConicPolynomials.evaluateSlope a hφ q v :=
    DFunLike.congr_fun (PackedJet.evaluateSlope_comp_packSlope a q hφ) v
  have hf : f shape = a := (pack _).trans ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi a hφ))
  have hq : f varQ = q := (pack _).trans (ComputablePolynomial.eval₂_X _ _)

  let d := goldenConicDenominator (1/3 : K) a q
  have hd : f den = d := (pack _).trans (evaluateSlope_denominator_eq a hφ q)
  have hn : f den ≠ 0 := by rw [hd]; exact (goldenConic_parameters a q hφ hg').2.2.2.2
  let g := PowerDenominatorFraction.evaluate den f hn
  have gc (v : PackedSlope) : g (c v) = f v := PowerDenominatorFraction.evaluate_C den f hn v
  have gi : g (PowerDenominatorFraction.inverse den) = d⁻¹ := (PowerDenominatorFraction.evaluate_inverse den f hn).trans (congrArg Inv.inv hd)

  have mapped : ReplayGrid.physical (c.comp rat) (c shape) (c varQ)
      (PowerDenominatorFraction.inverse den) i s t = ReplayGrid.numerator (c.comp rat) (c shape) (c varQ) i s t := by
    simpa only [phys, archived, ReplayGrid.physical, ReplayGrid.numerator, RingHom.comp_apply,
      map_mul, map_pow, map_archive, map_model, mul_assoc] using cell
  exact ReplayGrid.transfer _ _ _ _ i s t mapped a q ha g ((gc _).trans hf) ((gc _).trans hq) gi hg

end
end SaariVerification.GoldenNumeratorSlopeChecks.Fractions
