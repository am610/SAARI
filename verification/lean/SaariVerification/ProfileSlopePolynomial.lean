import SaariVerification.ProfileSlopeNumerator

namespace SaariVerification.ProfileSlope
open Polynomial
noncomputable section
variable {d : ℕ} {h : Fin (d+1) → ℤ} {b : ℤ} {w : ℕ}

structure Raw (h : Fin (d+1) → ℤ) (b : ℤ) (w : ℕ) where
  num : Digits h b w
  den : ℕ
  den_ne : den ≠ 0

namespace Raw
def scalar (z : ℚ) : Raw h b w := ⟨Digits.scalar (BoundedSlopePolynomial.Digits.constant z.num),z.den,z.den_nz⟩
def indeterminate : Raw h b w := ⟨Digits.scalar (BoundedSlopePolynomial.Digits.indeterminate b),1,one_ne_zero⟩
def root [Fact (Good h w)] : Raw h b w := ⟨Digits.root Fact.out,1,one_ne_zero⟩
def aligned (x : Raw h b w) (n : ℕ) := Digits.scale ((n/x.den : ℕ) : ℤ) x.num
def add (x y : Raw h b w) : Raw h b w :=
  let n := Nat.lcm x.den y.den
  ⟨(aligned x n).add (aligned y n),n,Nat.lcm_ne_zero x.den_ne y.den_ne⟩
def mul [Fact (Good h w)] (x y : Raw h b w) : Raw h b w :=
  ⟨Digits.mul Fact.out x.num y.num,x.den*y.den,Nat.mul_ne_zero x.den_ne y.den_ne⟩
def neg (x : Raw h b w) : Raw h b w := ⟨x.num.neg,x.den,x.den_ne⟩
def val (x : Raw h b w) : QP h := liftRat h x.num.poly * constRat h ((x.den : ℚ)⁻¹)

private theorem liftRat_C (z : ℤ) :
    liftRat h (DenseMonicQuotient.C (Polynomial.C z)) = constRat h (z : ℚ) := by
  unfold liftRat constRat changeCoeffs
  rw [DenseMonicQuotient.map_C]
  exact congrArg DenseMonicQuotient.C (Polynomial.map_C _)

theorem val_scalar (z : ℚ) : (scalar (h := h) (b := b) (w := w) z).val = constRat h z := by
  change liftRat h (DenseMonicQuotient.C (Polynomial.C z.num)) * constRat h ((z.den : ℚ)⁻¹) = _
  rw [liftRat_C,← map_mul,← div_eq_mul_inv,z.num_div_den]

theorem val_mul [Fact (Good h w)] (x y : Raw h b w) : (x.mul y).val = x.val*y.val := by
  simp only [val,mul,Digits.mul,map_mul,Nat.cast_mul,mul_inv_rev]
  ring

theorem val_neg (x : Raw h b w) : x.neg.val = -x.val := by simp [val,neg,Digits.neg]

theorem aligned_val (x : Raw h b w) (n : ℕ) (hn : n ≠ 0) (hx : x.den ∣ n) :
    liftRat h (x.aligned n).poly * constRat h ((n : ℚ)⁻¹) = x.val := by
  have hm : ((n/x.den : ℕ) : ℚ) * (x.den : ℚ) = n := by exact_mod_cast Nat.div_mul_cancel hx
  have dx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne
  have dn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hr : ((n/x.den : ℕ) : ℚ) * (n : ℚ)⁻¹ = (x.den : ℚ)⁻¹ := by
    field_simp [dx,dn]
    simpa only [mul_comm] using hm
  simp only [aligned,Digits.scale,← DenseMonicQuotient.C_mul_eq_scale,map_mul,liftRat_C,Int.cast_natCast,val]
  rw [mul_right_comm,← map_mul,hr,mul_comm]

theorem val_add (x y : Raw h b w) : (x.add y).val = x.val+y.val := by
  let n := Nat.lcm x.den y.den
  have hn : n ≠ 0 := Nat.lcm_ne_zero x.den_ne y.den_ne
  change liftRat h ((x.aligned n).poly + (y.aligned n).poly) * constRat h ((n : ℚ)⁻¹) = _
  rw [map_add,add_mul,aligned_val x n hn (Nat.dvd_lcm_left _ _),aligned_val y n hn (Nat.dvd_lcm_right _ _)]
end Raw

def Model (h : Fin (d+1) → ℤ) (b : ℤ) (w : ℕ) := Quotient (Setoid.ker (@Raw.val d h b w))
def mk (x : Raw h b w) : Model h b w := Quotient.mk _ x
def embed : Model h b w → QP h := Quotient.lift Raw.val fun _ _ e => e
theorem injective : Function.Injective (@embed d h b w) := by
  intro a v
  induction a using Quotient.inductionOn with | _ a =>
    induction v using Quotient.inductionOn with | _ v => exact fun e => Quotient.sound (show a.val = v.val from e)

variable [Fact (Good h w)]

instance : Zero (Model h b w) := ⟨mk (Raw.scalar 0)⟩
instance : One (Model h b w) := ⟨mk (Raw.scalar 1)⟩
instance : Add (Model h b w) := ⟨Quotient.map₂ Raw.add (fun {a v} ha {c g} hc =>
  (Raw.val_add a c).trans ((congrArg₂ (· + ·) ha hc).trans (Raw.val_add v g).symm))⟩
instance : Mul (Model h b w) := ⟨Quotient.map₂ Raw.mul (fun {a v} ha {c g} hc =>
  (Raw.val_mul a c).trans ((congrArg₂ (· * ·) ha hc).trans (Raw.val_mul v g).symm))⟩
instance : Neg (Model h b w) := ⟨Quotient.map Raw.neg (fun {a v} e =>
  (Raw.val_neg a).trans ((congrArg Neg.neg e).trans (Raw.val_neg v).symm))⟩
instance : Sub (Model h b w) := ⟨fun a v => a + -v⟩
instance : NatCast (Model h b w) := ⟨fun n => mk (Raw.scalar n)⟩
instance : IntCast (Model h b w) := ⟨fun n => mk (Raw.scalar n)⟩
instance : SMul ℕ (Model h b w) := ⟨fun n a => (n : Model h b w)*a⟩
instance : SMul ℤ (Model h b w) := ⟨fun n a => (n : Model h b w)*a⟩
instance : Pow (Model h b w) ℕ := ⟨fun a n => npowRec n a⟩

private theorem emb_add (a v : Model h b w) : embed (a+v) = embed a + embed v := Quotient.inductionOn₂ a v Raw.val_add
private theorem emb_mul (a v : Model h b w) : embed (a*v) = embed a * embed v := Quotient.inductionOn₂ a v Raw.val_mul
private theorem emb_neg (a : Model h b w) : embed (-a) = -embed a := Quotient.inductionOn a Raw.val_neg
private theorem emb_zero : embed (0 : Model h b w) = 0 := (Raw.val_scalar _).trans (map_zero _)
private theorem emb_one : embed (1 : Model h b w) = 1 := (Raw.val_scalar _).trans (map_one _)
private theorem emb_nc (n : ℕ) : embed (n : Model h b w) = n := (Raw.val_scalar _).trans (map_natCast _ _)
private theorem emb_ic (n : ℤ) : embed (n : Model h b w) = n := (Raw.val_scalar _).trans (map_intCast _ _)
private theorem emb_pow (a : Model h b w) (n : ℕ) : embed (a^n) = embed a ^ n := by
  induction n with
  | zero => exact emb_one.trans (pow_zero _).symm
  | succ n ih => exact (emb_mul (a^n) a).trans ((congrArg (· * embed a) ih).trans (pow_succ _ _).symm)

instance : CommRing (Model h b w) := injective.commRing embed emb_zero emb_one emb_add emb_mul emb_neg
  (fun a v => by change embed (a + -v) = _; rw [emb_add,emb_neg,sub_eq_add_neg])
  (fun n a => by change embed ((n : Model h b w)*a) = _; rw [emb_mul,emb_nc,nsmul_eq_mul])
  (fun n a => by change embed ((n : Model h b w)*a) = _; rw [emb_mul,emb_ic,zsmul_eq_mul])
  emb_pow emb_nc emb_ic

def rational : ℚ →+* Model h b w where
  toFun r := mk (Raw.scalar r)
  map_zero' := rfl
  map_one' := rfl
  map_add' u v := injective ((Raw.val_scalar _).trans (by rw [map_add,emb_add]; exact congrArg₂ (· + ·) (Raw.val_scalar u).symm (Raw.val_scalar v).symm))
  map_mul' u v := injective ((Raw.val_scalar _).trans (by rw [map_mul,emb_mul]; exact congrArg₂ (· * ·) (Raw.val_scalar u).symm (Raw.val_scalar v).symm))

def X : Model h b w := mk Raw.indeterminate
def root : Model h b w := mk Raw.root

def toPolynomial : Model h b w →+* QP h where
  toFun := embed
  map_zero' := emb_zero
  map_one' := emb_one
  map_add' := emb_add
  map_mul' := emb_mul

theorem toPolynomial_rational (z : ℚ) : toPolynomial (rational z : Model h b w) = constRat h z := Raw.val_scalar z

theorem toPolynomial_root : toPolynomial (root : Model h b w) = DenseMonicQuotient.root := by
  change liftRat h DenseMonicQuotient.root * constRat h ((1 : ℚ)⁻¹) = _
  rw [inv_one,map_one,mul_one]
  exact DenseMonicQuotient.map_root _ _

theorem toPolynomial_X : toPolynomial (X : Model h b w) = DenseMonicQuotient.C Polynomial.X := by
  change liftRat h (DenseMonicQuotient.C Polynomial.X) * constRat h ((1 : ℚ)⁻¹) = _
  rw [inv_one,map_one,mul_one,liftRat,DenseMonicQuotient.map_C]
  exact congrArg DenseMonicQuotient.C (Polynomial.map_X (Int.castRingHom ℚ))

/-- A single vector equality at the integer slope and a single absolute
coefficient bound certify all profile coordinates at once. -/
theorem eq_of_sample {x y : Raw h b w} (hw : 0 < w) (hb : b ≠ 0)
    (hs : let n := Nat.lcm x.den y.den; (x.aligned n).bound + (y.aligned n).bound < b.natAbs)
    (he : let n := Nat.lcm x.den y.den;
      ScalarVectorPolynomialModel.toVector h (x.aligned n).sample = ScalarVectorPolynomialModel.toVector h (y.aligned n).sample) :
    mk x = mk y := by
  let n := Nat.lcm x.den y.den
  have hn := Nat.lcm_ne_zero x.den_ne y.den_ne
  have hp := Digits.poly_eq_of_sample (x.aligned n) (y.aligned n) hw hb hs he
  apply Quotient.sound
  exact (Raw.aligned_val x n hn (Nat.dvd_lcm_left _ _)).symm.trans
    ((congrArg (fun p => liftRat h p * constRat h ((n : ℚ)⁻¹)) hp).trans (Raw.aligned_val y n hn (Nat.dvd_lcm_right _ _)))

end
end SaariVerification.ProfileSlope
