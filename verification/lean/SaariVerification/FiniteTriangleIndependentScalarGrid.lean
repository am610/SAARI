import SaariVerification.FiniteTriangleIndependentBoundedArchive
import SaariVerification.ScalarVectorPolynomialModel

namespace SaariVerification.IndependentPhysicalShape.ScalarGrid

open TriangleCoefficient TriangleExteriorPolynomialData.Factored PhysicalJetGrid
noncomputable section

abbrev B := ScalarVectorPolynomialModel.Model BoundedGrid.rel
def ofB : BoundedGrid.B →+* B := ScalarVectorPolynomialModel.ofVector _
def liftShape : A →+* B := ofB.comp BoundedGrid.liftShape
def qVar : B := ScalarVectorPolynomialModel.ofScalar _ (BoundedSlopePolynomial.X BoundedGrid.radix)
def den : B := denominator (slopeFactors liftShape qVar)
abbrev Frac := PowerDenominatorFraction.Fraction den
def liftSlope : B →+* Frac := PowerDenominatorFraction.C den
def liftColumn : A →+* Frac := liftSlope.comp liftShape
def rational : ℚ →+* Frac := liftSlope.comp ((ScalarVectorPolynomialModel.ofScalar BoundedGrid.rel).comp BoundedGrid.coeff)
def conic : TriangleExteriorPolynomialData Frac :=
  slopeData liftColumn (liftSlope qVar) (PowerDenominatorFraction.inverse den)

def multiplierValue (i : Fin 4) : Frac :=
  let q := qVar
  let t := liftShape chartRatio
  let z := liftShape chartOrdinate
  let a := factors t z q
  let b : Fin 7 → B := ![q,q-1,q-t,a 1,a 2,a 3,a 4]
  liftSlope ((integerClearing true i : B) * ∏ k : Fin 7, b k ^ denominatorOrders true i k)

def lhs (i : Fin 4) (s t : Fin 7) : Frac :=
  let h : ℚ := s.val+1
  multiplierValue i * conic.physicalReplay ((TriangleJetScalars.ofField ℚ).map rational)
    (rational h) (rational h⁻¹) (rational (t.val : ℚ)) (i.val+2)

def rhs (i : Fin 4) (s t : Fin 7) : Frac := liftSlope (ofB (BoundedGrid.numerator i s t))

private theorem scalar_eq (r : BoundedGrid.P) :
    ofB (DenseMonicQuotient.C r) = ScalarVectorPolynomialModel.ofScalar BoundedGrid.rel r :=
  ScalarVectorPolynomialModel.injective _ rfl

private theorem rhs_eq (i : Fin 4) (s t : Fin 7) :
    let h := rational ((s.val : ℚ)+1)
    rhs i s t = h^(i.val%2) * archive true i (liftColumn root) (liftSlope qVar) h (rational (t.val : ℚ)) := by
  dsimp only
  unfold rhs
  rw [BoundedGrid.numerator_eq, map_mul, map_pow, map_archive, map_mul, map_pow, map_archive]
  simp only [BoundedGrid.qVar, scalar_eq]
  rfl

theorem agreement (i : Fin 4) (cells : ∀ s t, triangle i s t → lhs i s t = rhs i s t) :
    TerminalRecordedJetAgreementAt true i := by
  apply agreement_of_triangular_checks
  apply checks_of_replay_on (triangle i) true i rational (liftColumn root) (liftSlope qVar) (multiplierValue i) conic (fun s t hs => (cells s t hs).trans (rhs_eq i s t))
  intro K _ _ a q ha p hg
  let f := evaluate a ha
  obtain ⟨eB,eC,eQ⟩ := BoundedGrid.specialization a q ha
  let e := eB.comp (ScalarVectorPolynomialModel.toVector BoundedGrid.rel)
  have ec (v : A) : e (liftShape v) = evaluate a ha v := eC v
  have eqv : e qVar = q := eQ
  have ed : e den = denominator (slopeFactors f q) := by
    unfold den denominator slopeFactors
    simp only [map_mul, map_factors, ec, eqv, f]
  obtain ⟨hn,hP⟩ := slopeData_specialize a q ha hg
  have hne : e den ≠ 0 := ed.symm ▸ hn
  let g := PowerDenominatorFraction.evaluate den e hne
  have gc (v : B) : g (liftSlope v) = e v := PowerDenominatorFraction.evaluate_C _ _ _ _
  have gshape : g.comp liftColumn = f := RingHom.ext fun v => (gc _).trans (ec v)
  have gq : g (liftSlope qVar) = q := (gc _).trans eqv
  have gi : g (PowerDenominatorFraction.inverse den) = (denominator (slopeFactors f q))⁻¹ :=
    (PowerDenominatorFraction.evaluate_inverse den e hne).trans (congrArg Inv.inv ed)
  refine ⟨g,(DFunLike.congr_fun gshape root).trans (evaluate_root a ha),gq,?_⟩
  rw [conic, map_slopeData, gshape, gq, gi]
  exact hP
end
end SaariVerification.IndependentPhysicalShape.ScalarGrid
