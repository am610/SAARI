import SaariVerification.DenseMonicQuotient

namespace SaariVerification.ScalarVectorPolynomialModel

variable {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (h : Fin (d+1) → R)
abbrev V := DenseMonicQuotient h

/-- Keep scalar polynomials sparse when evaluating an expression in a finite
free algebra. Multiplication by a scalar scales the coefficient vector. -/
inductive Raw (R V : Type*)
  | zero | one | scalar (r : R) | vector (v : V)

namespace Raw
def val : Raw R (V h) → V h
  | .zero => 0 | .one => 1 | .scalar r => DenseMonicQuotient.C r | .vector v => v

def add : Raw R (V h) → Raw R (V h) → Raw R (V h)
  | .zero, b => b | a, .zero => a
  | .one, .one => .scalar 2 | .one, .scalar b => .scalar (1+b)
  | .scalar a, .one => .scalar (a+1) | .scalar a, .scalar b => .scalar (a+b)
  | a,b => .vector (val h a + val h b)

def mul : Raw R (V h) → Raw R (V h) → Raw R (V h)
  | .zero, _ => .zero | _, .zero => .zero | .one, b => b | a, .one => a
  | .scalar a, .scalar b => .scalar (a*b)
  | .scalar a, .vector b => .vector (DenseMonicQuotient.scale a b)
  | .vector a, .scalar b => .vector (DenseMonicQuotient.scale b a)
  | .vector a, .vector b => .vector (a*b)

def neg : Raw R (V h) → Raw R (V h)
  | .zero => .zero | .one => .scalar (-1) | .scalar r => .scalar (-r) | .vector v => .vector (-v)

theorem val_add (a b : Raw R (V h)) : val h (add h a b) = val h a + val h b := by
  cases a <;> cases b <;> simp [add,val,map_ofNat,one_add_one_eq_two]
theorem val_mul (a b : Raw R (V h)) : val h (mul h a b) = val h a * val h b := by
  cases a <;> cases b <;> simp [mul,val,← DenseMonicQuotient.C_mul_eq_scale,mul_comm]
theorem val_neg (a : Raw R (V h)) : val h (neg h a) = -(val h a) := by
  cases a <;> simp [neg,val]
end Raw

def Model := Quotient (Setoid.ker (Raw.val h))
def mk (x : Raw R (V h)) : Model h := Quotient.mk _ x
def embed : Model h → V h := Quotient.lift (Raw.val h) fun _ _ e => e
theorem injective : Function.Injective (embed h) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact fun e => Quotient.sound (show Raw.val h a = Raw.val h b from e)

instance : Zero (Model h) := ⟨mk h .zero⟩
instance : One (Model h) := ⟨mk h .one⟩
instance : Add (Model h) := ⟨Quotient.map₂ (Raw.add h) fun {a b} ha {c e} hc =>
  (Raw.val_add h a c).trans ((congrArg₂ (· + ·) ha hc).trans (Raw.val_add h b e).symm)⟩
instance : Mul (Model h) := ⟨Quotient.map₂ (Raw.mul h) fun {a b} ha {c e} hc =>
  (Raw.val_mul h a c).trans ((congrArg₂ (· * ·) ha hc).trans (Raw.val_mul h b e).symm)⟩
instance : Neg (Model h) := ⟨Quotient.map (Raw.neg h) fun {a b} e =>
  (Raw.val_neg h a).trans ((congrArg Neg.neg e).trans (Raw.val_neg h b).symm)⟩
instance : Sub (Model h) := ⟨fun a b => a + -b⟩
instance : NatCast (Model h) := ⟨fun n => mk h (.scalar n)⟩
instance : IntCast (Model h) := ⟨fun n => mk h (.scalar n)⟩
instance : SMul ℕ (Model h) := ⟨fun n a => (n : Model h)*a⟩
instance : SMul ℤ (Model h) := ⟨fun n a => (n : Model h)*a⟩
instance : Pow (Model h) ℕ := ⟨fun a n => npowRec n a⟩

private theorem emb_add (a b : Model h) : embed h (a+b) = embed h a + embed h b :=
  Quotient.inductionOn₂ a b (Raw.val_add h)
private theorem emb_mul (a b : Model h) : embed h (a*b) = embed h a * embed h b :=
  Quotient.inductionOn₂ a b (Raw.val_mul h)
private theorem emb_neg (a : Model h) : embed h (-a) = -embed h a := Quotient.inductionOn a (Raw.val_neg h)
private theorem emb_nc (n : ℕ) : embed h (n : Model h) = n := map_natCast DenseMonicQuotient.C n
private theorem emb_ic (n : ℤ) : embed h (n : Model h) = n := map_intCast DenseMonicQuotient.C n
private theorem emb_pow (a : Model h) (n : ℕ) : embed h (a^n) = (embed h a)^n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => exact (emb_mul h (a^n) a).trans ((congrArg (· * embed h a) ih).trans (pow_succ _ _).symm)

instance : CommRing (Model h) := (injective h).commRing (embed h) rfl rfl (emb_add h) (emb_mul h) (emb_neg h)
  (fun a b => by change embed h (a + -b) = _; rw [emb_add,emb_neg,sub_eq_add_neg])
  (fun n a => by change embed h ((n : Model h)*a) = _; rw [emb_mul,emb_nc,nsmul_eq_mul])
  (fun n a => by change embed h ((n : Model h)*a) = _; rw [emb_mul,emb_ic,zsmul_eq_mul])
  (emb_pow h) (emb_nc h) (emb_ic h)

def toVector : Model h →+* V h where
  toFun := embed h
  map_zero' := rfl
  map_one' := rfl
  map_add' := emb_add h
  map_mul' := emb_mul h

def ofVector : V h →+* Model h where
  toFun v := mk h (.vector v)
  map_zero' := injective h rfl
  map_one' := injective h rfl
  map_add' _ _ := injective h rfl
  map_mul' _ _ := injective h rfl

def ofScalar : R →+* Model h where
  toFun r := mk h (.scalar r)
  map_zero' := injective h (map_zero DenseMonicQuotient.C)
  map_one' := injective h (map_one DenseMonicQuotient.C)
  map_add' _ _ := injective h rfl
  map_mul' _ _ := injective h rfl

end SaariVerification.ScalarVectorPolynomialModel
