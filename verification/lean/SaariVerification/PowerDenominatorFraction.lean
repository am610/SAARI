import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Tactic

namespace SaariVerification.PowerDenominatorFraction

noncomputable section

variable {R : Type*} [CommRing R] (D : R)

abbrev Raw (R : Type*) := R × ℕ
private abbrev Target := Localization.Away D
private noncomputable def value (x : Raw R) : Target D :=
  algebraMap R (Target D) x.1 * IsLocalization.Away.invSelf D ^ x.2

def Fraction := Quotient (Setoid.ker (value D))

private noncomputable def embed : Fraction D → Target D := Quotient.lift (value D) (fun _ _ h => h)
private theorem injective : Function.Injective (embed D) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b => exact fun h => Quotient.sound (show value D a = value D b from h)

def mk (x : Raw R) : Fraction D := Quotient.mk _ x

private def aligned (x : Raw R) (n : ℕ) := x.1 * D^(n-x.2)
private def addRaw (x y : Raw R) : Raw R :=
  let n := max x.2 y.2
  (aligned D x n + aligned D y n, n)
private def mulRaw (x y : Raw R) : Raw R := (x.1*y.1, x.2+y.2)
private def negRaw (x : Raw R) : Raw R := (-x.1, x.2)

private theorem invPow (k : ℕ) : (algebraMap R (Target D) D)^k *
    (IsLocalization.Away.invSelf D : Target D)^k = 1 := by
  rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]

private theorem val_align (x : Raw R) (n : ℕ) (h : x.2 ≤ n) :
    algebraMap R (Target D) (aligned D x n) * IsLocalization.Away.invSelf D ^ n = value D x := by
  simp only [aligned, map_mul, map_pow, value]
  conv_lhs => right; rw [← Nat.sub_add_cancel h, pow_add]
  rw [← mul_assoc, mul_assoc (algebraMap R _ x.1), invPow, mul_one]

private theorem val_add (x y : Raw R) : value D (addRaw D x y) = value D x + value D y := by
  change algebraMap R (Target D) (aligned D x (max x.2 y.2) + aligned D y (max x.2 y.2)) * IsLocalization.Away.invSelf D ^ max x.2 y.2 = _
  rw [map_add, add_mul, val_align D x _ (le_max_left _ _), val_align D y _ (le_max_right _ _)]

private theorem val_mul (x y : Raw R) : value D (mulRaw x y) = value D x * value D y := by
  simp only [value, mulRaw, map_mul, pow_add]
  ring

private theorem val_neg (x : Raw R) : value D (negRaw x) = -value D x := by
  simp [value, negRaw]

private theorem val_C (x : R) : value D (x,0) = algebraMap R (Target D) x := by simp [value]

private def lift₂ (op : Raw R → Raw R → Raw R) (f : Target D → Target D → Target D)
    (hf : ∀ a b, value D (op a b) = f (value D a) (value D b)) : Fraction D → Fraction D → Fraction D :=
  Quotient.map₂ op (fun {a b} ha {c d} hc =>
    (hf a c).trans ((congrArg₂ f ha hc).trans (hf b d).symm))

instance : Zero (Fraction D) := ⟨mk D (0,0)⟩
instance : One (Fraction D) := ⟨mk D (1,0)⟩
noncomputable instance : Add (Fraction D) := ⟨lift₂ D (addRaw D) (· + ·) (val_add D)⟩
noncomputable instance : Mul (Fraction D) := ⟨lift₂ D mulRaw (· * ·) (val_mul D)⟩
instance : Neg (Fraction D) := ⟨Quotient.map negRaw (fun {a b} h =>
  (val_neg D a).trans ((congrArg Neg.neg h).trans (val_neg D b).symm))⟩
instance : Sub (Fraction D) := ⟨fun a b => a + -b⟩
instance : NatCast (Fraction D) := ⟨fun n => mk D (n,0)⟩
instance : IntCast (Fraction D) := ⟨fun n => mk D (n,0)⟩
instance : SMul ℕ (Fraction D) := ⟨fun n a => (n : Fraction D)*a⟩
instance : SMul ℤ (Fraction D) := ⟨fun n a => (n : Fraction D)*a⟩
instance : Pow (Fraction D) ℕ := ⟨fun a n => npowRec n a⟩

private theorem emb_add (a b : Fraction D) : embed D (a+b) = embed D a + embed D b :=
  Quotient.inductionOn₂ a b (val_add D)
private theorem emb_mul (a b : Fraction D) : embed D (a*b) = embed D a * embed D b :=
  Quotient.inductionOn₂ a b (val_mul D)
private theorem emb_neg (a : Fraction D) : embed D (-a) = -embed D a := Quotient.inductionOn a (val_neg D)
private theorem emb_nc (n : ℕ) : embed D n = (n : Target D) := (val_C D _).trans (map_natCast _ _)
private theorem emb_ic (n : ℤ) : embed D n = (n : Target D) := (val_C D _).trans (map_intCast _ _)
private theorem emb_one : embed D 1 = 1 := (val_C D _).trans (map_one _)
private theorem emb_pow (a : Fraction D) (n : ℕ) : embed D (a^n) = (embed D a)^n := by
  induction n with
  | zero => exact (emb_one D).trans (pow_zero _).symm
  | succ n ih => exact (emb_mul D (a^n) a).trans ((congrArg (· * embed D a) ih).trans (pow_succ _ _).symm)

noncomputable instance : CommRing (Fraction D) :=
  (injective D).commRing (embed D) ((val_C D _).trans (map_zero _)) (emb_one D) (emb_add D) (emb_mul D)
    (emb_neg D) (fun a b => by change embed D (a + -b) = _; rw [emb_add, emb_neg, sub_eq_add_neg])
    (fun n a => by change embed D ((n : Fraction D) * a) = _; rw [emb_mul, emb_nc, nsmul_eq_mul])
    (fun n a => by change embed D ((n : Fraction D) * a) = _; rw [emb_mul, emb_ic, zsmul_eq_mul])
    (emb_pow D) (emb_nc D) (emb_ic D)

noncomputable def C : R →+* Fraction D where
  toFun a := mk D (a,0)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := injective D ((val_C D _).trans (by rw [map_add, emb_add]; exact congrArg₂ (· + ·) (val_C D a).symm (val_C D b).symm))
  map_mul' a b := injective D ((val_C D _).trans (by rw [map_mul, emb_mul]; exact congrArg₂ (· * ·) (val_C D a).symm (val_C D b).symm))

def inverse : Fraction D := mk D (1,1)

theorem eq_of_aligned {x y : Raw R}
    (h : aligned D x (max x.2 y.2) = aligned D y (max x.2 y.2)) : mk D x = mk D y :=
  Quotient.sound ((val_align D x _ (le_max_left _ _)).symm.trans
    ((congrArg (fun z => algebraMap R (Target D) z * IsLocalization.Away.invSelf D ^ (max x.2 y.2)) h).trans
      (val_align D y _ (le_max_right _ _))))

noncomputable def evaluate {K : Type*} [Field K] (f : R →+* K) (hn : f D ≠ 0) : Fraction D →+* K :=
  (IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hn) : Target D →+* K).comp
    { toFun := embed D, map_zero' := (val_C D _).trans (map_zero _), map_one' := emb_one D,
      map_add' := emb_add D, map_mul' := emb_mul D }

theorem evaluate_C {K : Type*} [Field K] (f : R →+* K) (hn : f D ≠ 0) (a : R) :
    evaluate D f hn (C D a) = f a := by
  change IsLocalization.Away.lift D (isUnit_iff_ne_zero.mpr hn) (value D (a,0)) = _
  rw [val_C, IsLocalization.Away.lift_eq]

theorem evaluate_inverse {K : Type*} [Field K] (f : R →+* K) (hn : f D ≠ 0) :
    evaluate D f hn (inverse D) = (f D)⁻¹ := by
  have he : C D D * inverse D = 1 := by
    apply injective D
    rw [emb_mul, emb_one]
    change value D (D,0) * value D (1,1) = _
    simp [val_C, value, IsLocalization.Away.mul_invSelf]
  have h := congrArg (evaluate D f hn) he
  rw [map_mul, map_one, evaluate_C] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

end

end SaariVerification.PowerDenominatorFraction
