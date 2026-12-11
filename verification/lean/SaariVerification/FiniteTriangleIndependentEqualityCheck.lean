import SaariVerification.FiniteTriangleIndependentIntegerGrid

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid
noncomputable section

/-- Check the bounded integer sample before using the abstract equality decision.
The subsingleton eliminator keeps the representatives inside the kernel computation. -/
private def decideProfile (a v : B) : Decidable (a = v) :=
  Quotient.recOnSubsingleton₂ (motive := fun a v : B => Decidable (a = v)) a v fun x y =>
    let n := Nat.lcm x.den y.den
    if hs : (x.aligned n).bound + (y.aligned n).bound < radix.natAbs then
      if he : ScalarVectorPolynomialModel.toVector coefficients (x.aligned n).sample =
          ScalarVectorPolynomialModel.toVector coefficients (y.aligned n).sample then
        isTrue (ProfileSlope.eq_of_sample (by decide +kernel) (by decide +kernel) hs he)
      else Classical.propDecidable _
    else Classical.propDecidable _

def equalProfile (a v : B) : Bool := @decide (a = v) (decideProfile a v)

theorem eq_of_equalProfile (a v : B) (h : equalProfile a v = true) : a = v :=
  @of_decide_eq_true _ (decideProfile a v) h

private def decideFractionWith (d : B) (hd : d = den) (a v : Frac) : Decidable (a = v) :=
  Quotient.recOnSubsingleton₂ (motive := fun a v : Frac => Decidable (a = v)) a v fun x y =>
    let n := max x.2 y.2
    match decideProfile (x.1 * d ^ (n-x.2)) (y.1 * d ^ (n-y.2)) with
    | isTrue h => isTrue (PowerDenominatorFraction.eq_of_aligned den (hd ▸ h))
    | isFalse _ => Classical.propDecidable _

def equalSample (a v : Frac) : Bool := @decide (a = v) (decideFractionWith den rfl a v)

theorem eq_of_equalSample (a v : Frac) (h : equalSample a v = true) : a = v :=
  @of_decide_eq_true _ (decideFractionWith den rfl a v) h

def equalWithDen (d : B) (hd : d = den) (a v : Frac) : Bool :=
  @decide (a = v) (decideFractionWith d hd a v)

theorem eq_of_equalWithDen (d : B) (hd : d = den) (a v : Frac)
    (h : equalWithDen d hd a v = true) : a = v :=
  @of_decide_eq_true _ (decideFractionWith d hd a v) h

end
end SaariVerification.IndependentPhysicalShape.IntegerGrid
