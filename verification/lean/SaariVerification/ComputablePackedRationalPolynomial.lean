import SaariVerification.ComputablePolynomial
import SaariVerification.PackedRationalPolynomialMul

namespace SaariVerification

/-- The list representation of a rational polynomial with signed-packing
multiplication. -/
def ComputablePackedRationalPolynomial := ComputablePolynomial ℚ

namespace ComputablePackedRationalPolynomial

abbrev QPoly := ComputablePackedRationalPolynomial

def ofList (cs : List ℚ) : QPoly := ComputablePolynomial.ofList cs
def toDense (p : QPoly) : ComputablePolynomial ℚ := p

instance : DecidableEq QPoly := inferInstanceAs (DecidableEq (ComputablePolynomial ℚ))
instance : Zero QPoly := inferInstanceAs (Zero (ComputablePolynomial ℚ))
instance : One QPoly := inferInstanceAs (One (ComputablePolynomial ℚ))
instance : Add QPoly := inferInstanceAs (Add (ComputablePolynomial ℚ))
instance : Neg QPoly := inferInstanceAs (Neg (ComputablePolynomial ℚ))
instance : Sub QPoly := inferInstanceAs (Sub (ComputablePolynomial ℚ))
instance : NatCast QPoly := inferInstanceAs (NatCast (ComputablePolynomial ℚ))
instance : IntCast QPoly := inferInstanceAs (IntCast (ComputablePolynomial ℚ))
instance : SMul ℕ QPoly := inferInstanceAs (SMul ℕ (ComputablePolynomial ℚ))
instance : SMul ℤ QPoly := inferInstanceAs (SMul ℤ (ComputablePolynomial ℚ))
instance : Mul QPoly := ⟨fun a b => ofList (packedRationalPolynomialMul a.toDense.data b.toDense.data)⟩
instance : Pow QPoly ℕ := ⟨fun p n => npowRec n p⟩

private theorem dense_ofList (p : ComputablePolynomial ℚ) : ComputablePolynomial.ofList p.data = p := by
  cases p with
  | mk data h =>
    unfold ComputablePolynomial.ofList
    congr

private theorem toDense_mul (a b : QPoly) : (a * b).toDense = a.toDense * b.toDense := by
  apply ComputablePolynomial.toPolynomial_injective
  change ComputablePolynomial.toPolynomial
    (ComputablePolynomial.ofList (packedRationalPolynomialMul a.toDense.data b.toDense.data)) = _
  rw [ComputablePolynomial.toPolynomial_ofList, polynomialOfCoefficients_packedRationalPolynomialMul, map_mul]
  rw [← ComputablePolynomial.toPolynomial_ofList, ← ComputablePolynomial.toPolynomial_ofList,
    dense_ofList, dense_ofList]

private theorem toDense_pow (a : QPoly) (n : ℕ) : (a ^ n).toDense = a.toDense ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change (a ^ n * a).toDense = _
    rw [toDense_mul, ih, pow_succ]

private theorem toDense_injective : Function.Injective toDense := fun _ _ he => he

instance : CommRing QPoly :=
  toDense_injective.commRing toDense rfl rfl (fun _ _ => rfl) toDense_mul
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) toDense_pow (fun _ => rfl) (fun _ => rfl)

def toDenseHom : QPoly →+* ComputablePolynomial ℚ where
  toFun := toDense
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' := toDense_mul

def C : ℚ →+* QPoly where
  toFun a := ofList [a]
  map_zero' := ComputablePolynomial.C.map_zero
  map_one' := ComputablePolynomial.C.map_one
  map_add' a b := ComputablePolynomial.C.map_add a b
  map_mul' a b := (ComputablePolynomial.C.map_mul a b).trans (toDense_mul (ofList [a]) (ofList [b])).symm

def X : QPoly := ofList [0, 1]

end ComputablePackedRationalPolynomial

end SaariVerification
