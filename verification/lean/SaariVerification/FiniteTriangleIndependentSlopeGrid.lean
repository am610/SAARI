import SaariVerification.FiniteTriangleIndependentPhysicalData
import SaariVerification.PowerDenominatorFraction

namespace SaariVerification.IndependentPhysicalShape.SlopeGrid

open TriangleCoefficient TriangleExteriorPolynomialData.Factored PhysicalJetGrid
noncomputable section

abbrev Slope := ComputablePolynomial A
def liftShape : A →+* Slope := ComputablePolynomial.C
def qVar : Slope := ComputablePolynomial.X
def den : Slope := denominator (slopeFactors liftShape qVar)
abbrev Frac := PowerDenominatorFraction.Fraction den
def liftSlope : Slope →+* Frac := PowerDenominatorFraction.C den
def liftColumn : A →+* Frac := liftSlope.comp liftShape
def rational : ℚ →+* Frac := liftColumn.comp scalar
def conic : TriangleExteriorPolynomialData Frac :=
  slopeData liftColumn (liftSlope qVar) (PowerDenominatorFraction.inverse den)

/-- Grid equations computed in the degree-twelve profile algebra with one
formal slope and one inverse specialize to every admissible independent seed. -/
theorem checks (i : Fin 4) (c : Frac)
    (cells : ReplayCells true i rational (liftColumn root) (liftSlope qVar) c conic) :
    Checks true i := by
  apply checks_of_replay true i rational (liftColumn root) (liftSlope qVar) c conic cells
  intro K _ _ a q ha p hg
  let f := evaluate a ha
  let e := ComputablePolynomial.eval₂ f q
  have ec (v : A) : e (liftShape v) = f v := ComputablePolynomial.eval₂_C _ _ _
  have eqv : e qVar = q := ComputablePolynomial.eval₂_X _ _
  have ed : e den = denominator (slopeFactors f q) := by
    unfold den denominator slopeFactors
    simp only [map_mul, map_factors, ec, eqv]
  obtain ⟨hn,hP⟩ := slopeData_specialize a q ha hg
  have hne : e den ≠ 0 := ed.symm ▸ hn
  let g := PowerDenominatorFraction.evaluate den e hne
  have gc (v : Slope) : g (liftSlope v) = e v := PowerDenominatorFraction.evaluate_C _ _ _ _
  have gshape : g.comp liftColumn = f := RingHom.ext fun v => (gc _).trans (ec v)
  have gq : g (liftSlope qVar) = q := (gc _).trans eqv
  have gi : g (PowerDenominatorFraction.inverse den) = (denominator (slopeFactors f q))⁻¹ :=
    (PowerDenominatorFraction.evaluate_inverse den e hne).trans (congrArg Inv.inv ed)
  refine ⟨g,(DFunLike.congr_fun gshape root).trans (evaluate_root a ha),gq,?_⟩
  rw [conic, map_slopeData, gshape, gq, gi]
  exact hP

end
end SaariVerification.IndependentPhysicalShape.SlopeGrid
