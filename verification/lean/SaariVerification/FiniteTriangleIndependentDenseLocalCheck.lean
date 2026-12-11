import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
open TriangleJetCoefficients
noncomputable section

/-- Transport a fraction while retaining its exact numerator and denominator exponent. -/
def moveFraction (d e : B) (h : d = e) :
    PowerDenominatorFraction.Fraction d → PowerDenominatorFraction.Fraction e :=
  Quotient.map id (by subst e; intro a b ha; exact ha)

private theorem moveFraction_self (d : B) : moveFraction d d rfl = id := by
  funext x
  induction x using Quotient.inductionOn with | _ x => rfl

def moveTable (d e : B) (h : d = e) (P : TriangleJetCoefficients (PowerDenominatorFraction.Fraction d)) :
    TriangleJetCoefficients (PowerDenominatorFraction.Fraction e) where
  x i j := moveFraction d e h (P.x i j)
  y i j := moveFraction d e h (P.y i j)
  wPlus j := moveFraction d e h (P.wPlus j)
  wMinus j := moveFraction d e h (P.wMinus j)
  r i j := moveFraction d e h (P.r i j)
  e i j := moveFraction d e h (P.e i j)

/-- A local recurrence identity may be evaluated using a compact, equal common denominator
for every intermediate addition of fractions. -/
theorem local_of_moved (d e : B) (h : d = e)
    (C : TriangleJetScalars (PowerDenominatorFraction.Fraction d))
    (S : TriangleJetSeed (PowerDenominatorFraction.Fraction d))
    (P : TriangleJetCoefficients (PowerDenominatorFraction.Fraction d)) (m : ℕ)
    (test : ∀ D : B, LocalTerms (PowerDenominatorFraction.Fraction D) →
      TriangleJetCoefficients (PowerDenominatorFraction.Fraction D) → Prop)
    (ht : test e (localTerms (C.map (moveFraction d e h)) (S.map (moveFraction d e h))
      (moveTable d e h P) m) (moveTable d e h P)) : test d (localTerms C S P m) P := by
  subst e
  simpa only [moveTable, moveFraction_self, TriangleJetSeed.map, TriangleJetScalars.map,
    Function.id_comp, id_eq] using ht

private def decideAt (d : B) (a v : PowerDenominatorFraction.Fraction d) : Decidable (a = v) :=
  Quotient.recOnSubsingleton₂ (motive := fun a v : PowerDenominatorFraction.Fraction d => Decidable (a = v))
    a v fun x y =>
      let n := max x.2 y.2
      if h : equalProfile (x.1 * d ^ (n-x.2)) (y.1 * d ^ (n-y.2)) = true then
        isTrue (PowerDenominatorFraction.eq_of_aligned d (eq_of_equalProfile _ _ h))
      else Classical.propDecidable _

def equalAt (d : B) (a v : PowerDenominatorFraction.Fraction d) : Bool := @decide (a=v) (decideAt d a v)
theorem eq_of_equalAt (d : B) (a v : PowerDenominatorFraction.Fraction d) (h : equalAt d a v = true) :
    a = v := @of_decide_eq_true _ (decideAt d a v) h

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
