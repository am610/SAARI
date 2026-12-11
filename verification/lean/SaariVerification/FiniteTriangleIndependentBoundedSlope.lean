import SaariVerification.FiniteTriangleIndependentPhysicalData
import SaariVerification.BoundedSlopePolynomial
import SaariVerification.PowerDenominatorFraction

namespace SaariVerification.IndependentPhysicalShape.BoundedGrid

open TriangleCoefficient TriangleExteriorPolynomialData.Factored PhysicalJetGrid
noncomputable section

def radix : ℤ := 2^8192
abbrev P := BoundedSlopePolynomial.Model radix
def coeff : ℚ →+* P := BoundedSlopePolynomial.rational radix
def rel : Fin 12 → P := coeff ∘ relation
abbrev B := DenseMonicQuotient rel
def liftShape : A →+* B := DenseMonicQuotient.map coeff (fun _ => rfl)
def qVar : B := DenseMonicQuotient.C (BoundedSlopePolynomial.X radix)
def den : B := denominator (slopeFactors liftShape qVar)
abbrev Frac := PowerDenominatorFraction.Fraction den
def liftSlope : B →+* Frac := PowerDenominatorFraction.C den
def liftColumn : A →+* Frac := liftSlope.comp liftShape
def rational : ℚ →+* Frac := liftColumn.comp scalar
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

def rhs (i : Fin 4) (s t : Fin 7) : Frac :=
  let h := rational ((s.val : ℚ)+1)
  h^(i.val%2) * archive true i (liftColumn root) (liftSlope qVar) h (rational (t.val : ℚ))

theorem specialization {K : Type} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    ∃ e : B →+* K, (∀ v, e (liftShape v) = evaluate a ha v) ∧ e qVar = q := by
  let f : P →+* K := (Polynomial.eval₂RingHom (Rat.castHom K) q).comp BoundedSlopePolynomial.toPolynomial
  have fc : f.comp coeff = Rat.castHom K := Subsingleton.elim _ _
  have fx : f (BoundedSlopePolynomial.X radix) = q := by
    change (BoundedSlopePolynomial.toPolynomial _).eval₂ (Rat.castHom K) q = _
    rw [BoundedSlopePolynomial.toPolynomial_X, Polynomial.eval₂_X]
  have hv : (DenseMonicQuotient.modulus relation).eval₂ (f.comp coeff) a = 0 := by
    rw [fc, relation_eq, Polynomial.eval₂_map]
    simpa only [show (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K from Subsingleton.elim _ _] using ha
  have hr : (DenseMonicQuotient.modulus rel).eval₂ f a = 0 := by
    rw [← DenseMonicQuotient.map_modulus coeff (h := relation) (k := rel) (fun _ => rfl), Polynomial.eval₂_map]
    exact hv
  let e := DenseMonicQuotient.specialize f a hr
  refine ⟨e,?_,(DenseMonicQuotient.specialize_C f a hr _).trans fx⟩
  intro v
  have he := DenseMonicQuotient.specialize_map coeff (h := relation) (k := rel) (fun _ => rfl) f a hr hv v
  apply he.trans
  clear he
  revert hv
  rw [fc]
  intro _
  rfl

theorem agreement (i : Fin 4) (cells : ∀ s t, lhs i s t = rhs i s t) :
    TerminalRecordedJetAgreementAt true i := by
  apply agreement_of_checks
  apply checks_of_replay true i rational (liftColumn root) (liftSlope qVar) (multiplierValue i) conic cells
  intro K _ _ a q ha p hg
  let f := evaluate a ha
  obtain ⟨e,ec,eqv⟩ := specialization a q ha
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
end SaariVerification.IndependentPhysicalShape.BoundedGrid
