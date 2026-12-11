import SaariVerification.PolynomialCoefficientBound
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Tactic

namespace SaariVerification.BoundedSlopePolynomial

open Polynomial
noncomputable section

/-- An integer slope polynomial with a checked value and an upper bound on
the sum of the absolute values of its coefficients. -/
structure Digits (base : ℤ) where
  polynomial : ℤ[X]
  value : ℤ
  bound : ℕ
  sampled : polynomial.eval base = value
  bounded : coefficientAbsSum polynomial ≤ bound

namespace Digits

variable {base : ℤ}

def constant (z : ℤ) : Digits base :=
  ⟨C z, z, z.natAbs, eval_C, (coefficientAbsSum_C z).le⟩

def indeterminate (base : ℤ) : Digits base :=
  ⟨X, base, 1, eval_X, coefficientAbsSum_X.le⟩

def add (a b : Digits base) : Digits base :=
  ⟨a.polynomial+b.polynomial, a.value+b.value, a.bound+b.bound,
    by rw [eval_add, a.sampled, b.sampled],
    (coefficientAbsSum_add_le _ _).trans (Nat.add_le_add a.bounded b.bounded)⟩

def mul (a b : Digits base) : Digits base :=
  ⟨a.polynomial*b.polynomial, a.value*b.value, a.bound*b.bound,
    by rw [eval_mul, a.sampled, b.sampled],
    (coefficientAbsSum_mul_le _ _).trans (Nat.mul_le_mul a.bounded b.bounded)⟩

def neg (a : Digits base) : Digits base :=
  ⟨-a.polynomial, -a.value, a.bound, by rw [eval_neg, a.sampled],
    (coefficientAbsSum_neg _).le.trans a.bounded⟩

end Digits

/-- A shared positive integer denominator applies to all slope coefficients. -/
structure Raw (base : ℤ) where
  num : Digits base
  den : ℕ
  den_ne : den ≠ 0

variable {base : ℤ}
namespace Raw

def scalar (z : ℚ) : Raw base := ⟨Digits.constant z.num,z.den,z.den_nz⟩
def indeterminate (base : ℤ) : Raw base := ⟨Digits.indeterminate base,1,one_ne_zero⟩
def aligned (x : Raw base) (n : ℕ) : Digits base := x.num.mul (Digits.constant (n / x.den : ℕ))

def add (x y : Raw base) : Raw base :=
  let d := Nat.lcm x.den y.den
  ⟨(aligned x d).add (aligned y d),d,Nat.lcm_ne_zero x.den_ne y.den_ne⟩
def mul (x y : Raw base) : Raw base := ⟨x.num.mul y.num,x.den*y.den,Nat.mul_ne_zero x.den_ne y.den_ne⟩
def neg (x : Raw base) : Raw base := ⟨x.num.neg,x.den,x.den_ne⟩

def val (x : Raw base) : ℚ[X] := x.num.polynomial.map (Int.castRingHom ℚ) * C ((x.den : ℚ)⁻¹)

theorem val_scalar (z : ℚ) : (scalar (base := base) z).val = C z := by
  change (C z.num).map (Int.castRingHom ℚ) * C ((z.den : ℚ)⁻¹) = _
  rw [map_C, ← C_mul, ← div_eq_mul_inv]
  exact congrArg C z.num_div_den

theorem val_mul (x y : Raw base) : (mul x y).val = x.val * y.val := by
  simp only [val, mul, Digits.mul, Polynomial.map_mul, Nat.cast_mul, mul_inv_rev, C_mul]
  ring

theorem val_neg (x : Raw base) : x.neg.val = -x.val := by simp [neg, Digits.neg, val]

theorem aligned_val (x : Raw base) (d : ℕ) (hd : d ≠ 0) (hx : x.den ∣ d) :
    (aligned x d).polynomial.map (Int.castRingHom ℚ) * C ((d : ℚ)⁻¹) = x.val := by
  have h : ((d / x.den : ℕ) : ℚ) * (x.den : ℚ) = d := by exact_mod_cast Nat.div_mul_cancel hx
  have dx : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne
  have dd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hh : ((d / x.den : ℕ) : ℚ) * (d : ℚ)⁻¹ = (x.den : ℚ)⁻¹ := by
    calc
      _ = (((d / x.den : ℕ) : ℚ) * (x.den : ℚ)) * ((x.den : ℚ)⁻¹ * (d : ℚ)⁻¹) := by
        rw [mul_assoc, ← mul_assoc (x.den : ℚ), mul_inv_cancel₀ dx, one_mul]
      _ = _ := by rw [h, mul_left_comm, mul_inv_cancel₀ dd, mul_one]
  simp only [aligned, Digits.mul, Digits.constant, Polynomial.map_mul, map_C, Int.coe_castRingHom,
    Int.cast_natCast, val, mul_assoc, ← C_mul, hh]

theorem val_add (x y : Raw base) : (x.add y).val = x.val + y.val := by
  let d := Nat.lcm x.den y.den
  have hn : d ≠ 0 := Nat.lcm_ne_zero x.den_ne y.den_ne
  change ((aligned x d).polynomial + (aligned y d).polynomial).map (Int.castRingHom ℚ) * C ((d : ℚ)⁻¹) = _
  rw [Polynomial.map_add, add_mul, aligned_val x d hn (Nat.dvd_lcm_left _ _), aligned_val y d hn (Nat.dvd_lcm_right _ _)]

end Raw

def Model (base : ℤ) := Quotient (Setoid.ker (Raw.val (base := base)))
def mk (x : Raw base) : Model base := Quotient.mk _ x
def embed : Model base → ℚ[X] := Quotient.lift Raw.val (fun _ _ h => h)
private theorem injective : Function.Injective (embed (base := base)) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b => exact fun h => Quotient.sound (show a.val = b.val from h)

instance : Zero (Model base) := ⟨mk (Raw.scalar 0)⟩
instance : One (Model base) := ⟨mk (Raw.scalar 1)⟩
instance : Add (Model base) := ⟨Quotient.map₂ Raw.add (fun {a b} h {c d} g =>
  (Raw.val_add a c).trans ((congrArg₂ (· + ·) h g).trans (Raw.val_add b d).symm))⟩
instance : Mul (Model base) := ⟨Quotient.map₂ Raw.mul (fun {a b} h {c d} g =>
  (Raw.val_mul a c).trans ((congrArg₂ (· * ·) h g).trans (Raw.val_mul b d).symm))⟩
instance : Neg (Model base) := ⟨Quotient.map Raw.neg (fun {a b} h =>
  (Raw.val_neg a).trans ((congrArg Neg.neg h).trans (Raw.val_neg b).symm))⟩
instance : Sub (Model base) := ⟨fun a b => a + -b⟩
instance : NatCast (Model base) := ⟨fun n => mk (Raw.scalar n)⟩
instance : IntCast (Model base) := ⟨fun n => mk (Raw.scalar n)⟩
instance : SMul ℕ (Model base) := ⟨fun n a => (n : Model base)*a⟩
instance : SMul ℤ (Model base) := ⟨fun n a => (n : Model base)*a⟩
instance : Pow (Model base) ℕ := ⟨fun a n => npowRec n a⟩

private theorem emb_add (a b : Model base) : embed (a+b) = embed a + embed b := Quotient.inductionOn₂ a b Raw.val_add
private theorem emb_mul (a b : Model base) : embed (a*b) = embed a * embed b := Quotient.inductionOn₂ a b Raw.val_mul
private theorem emb_neg (a : Model base) : embed (-a) = -embed a := Quotient.inductionOn a Raw.val_neg
private theorem emb_zero : embed (0 : Model base) = 0 := (Raw.val_scalar _).trans (map_zero _)
private theorem emb_one : embed (1 : Model base) = 1 := (Raw.val_scalar _).trans (map_one _)
private theorem emb_nc (n : ℕ) : embed (n : Model base) = n := (Raw.val_scalar _).trans (map_natCast _ _)
private theorem emb_ic (n : ℤ) : embed (n : Model base) = n := (Raw.val_scalar _).trans (map_intCast _ _)
private theorem emb_pow (a : Model base) (n : ℕ) : embed (a^n) = (embed a)^n := by
  induction n with
  | zero => exact emb_one.trans (pow_zero _).symm
  | succ n ih => exact (emb_mul (a^n) a).trans ((congrArg (· * embed a) ih).trans (pow_succ _ _).symm)

instance : CommRing (Model base) :=
  injective.commRing embed emb_zero emb_one emb_add emb_mul emb_neg
    (fun a b => by change embed (a + -b) = _; rw [emb_add, emb_neg, sub_eq_add_neg])
    (fun n a => by change embed ((n : Model base) * a) = _; rw [emb_mul, emb_nc, nsmul_eq_mul])
    (fun n a => by change embed ((n : Model base) * a) = _; rw [emb_mul, emb_ic, zsmul_eq_mul])
    emb_pow emb_nc emb_ic

def rational (base : ℤ) : ℚ →+* Model base where
  toFun z := mk (Raw.scalar z)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := injective ((Raw.val_scalar _).trans (by rw [map_add, emb_add]; exact congrArg₂ (· + ·) (Raw.val_scalar a).symm (Raw.val_scalar b).symm))
  map_mul' a b := injective ((Raw.val_scalar _).trans (by rw [map_mul, emb_mul]; exact congrArg₂ (· * ·) (Raw.val_scalar a).symm (Raw.val_scalar b).symm))

def X (base : ℤ) : Model base := mk (Raw.indeterminate base)
def toPolynomial : Model base →+* ℚ[X] where
  toFun := embed
  map_zero' := emb_zero
  map_one' := emb_one
  map_add' := emb_add
  map_mul' := emb_mul

instance : Nontrivial (Model base) :=
  ⟨⟨0,1,fun e => zero_ne_one (by simpa only [map_zero, map_one] using congrArg (toPolynomial (base := base)) e)⟩⟩

theorem toPolynomial_rational (z : ℚ) : toPolynomial (rational base z) = C z := Raw.val_scalar z

theorem toPolynomial_X : toPolynomial (X base) = Polynomial.X := by
  change Polynomial.X.map (Int.castRingHom ℚ) * C ((1 : ℚ)⁻¹) = _
  simp

/-- A single exact integer equality suffices if the two aligned absolute
coefficient bounds together fit below the evaluation base. -/
theorem eq_of_sample {x y : Raw base} (hb : base ≠ 0)
    (hs : let d := Nat.lcm x.den y.den; (x.aligned d).bound + (y.aligned d).bound < base.natAbs)
    (he : let d := Nat.lcm x.den y.den; (x.aligned d).value = (y.aligned d).value) : mk x = mk y := by
  let d := Nat.lcm x.den y.den
  have hn : d ≠ 0 := Nat.lcm_ne_zero x.den_ne y.den_ne
  let u := x.aligned d
  let v := y.aligned d
  have h := intPolynomial_eq_of_absSum_eval hb u.polynomial v.polynomial
    ((Nat.add_le_add u.bounded v.bounded).trans_lt hs) (u.sampled.trans (he.trans v.sampled.symm))
  apply Quotient.sound
  exact (Raw.aligned_val x d hn (Nat.dvd_lcm_left _ _)).symm.trans
    ((congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℚ) * C ((d : ℚ)⁻¹)) h).trans
      (Raw.aligned_val y d hn (Nat.dvd_lcm_right _ _)))

end
end SaariVerification.BoundedSlopePolynomial
