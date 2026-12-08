import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

namespace SaariVerification

/-- A quotient with an explicit denominator. The operations retain the
denominator factors needed to evaluate every operand. -/
structure LocalizedRatio (R : Type*) where
  numerator : R
  denominator : R

namespace LocalizedRatio

variable {R : Type*} [CommRing R]

def ofRing (x : R) : LocalizedRatio R := ⟨x, 1⟩

instance : Add (LocalizedRatio R) where
  add a b := ⟨a.numerator * b.denominator + b.numerator * a.denominator, a.denominator * b.denominator⟩

instance : Neg (LocalizedRatio R) where
  neg a := ⟨-a.numerator, a.denominator⟩

instance : Sub (LocalizedRatio R) where
  sub a b := a + -b

instance : Mul (LocalizedRatio R) where
  mul a b := ⟨a.numerator * b.numerator, a.denominator * b.denominator⟩

instance : Inv (LocalizedRatio R) where
  inv a := ⟨a.denominator ^ 2, a.numerator * a.denominator⟩

instance (n : ℕ) : OfNat (LocalizedRatio R) n where
  ofNat := ofRing (n : R)

instance : Div (LocalizedRatio R) where
  div a b := a * b⁻¹

private def powRatio (a : LocalizedRatio R) : ℕ → LocalizedRatio R
  | 0 => 1
  | n + 1 => powRatio a n * a

instance : Pow (LocalizedRatio R) ℕ where
  pow := powRatio

def evaluate {F : Type*} [Field F] (f : R →+* F) (a : LocalizedRatio R) : F :=
  f a.numerator / f a.denominator

section Evaluation

variable {F : Type*} [Field F] (f : R →+* F)

@[simp] theorem evaluate_ofRing (a : R) : evaluate f (ofRing a) = f a := by
  simp [evaluate, ofRing]

@[simp] theorem evaluate_neg (a : LocalizedRatio R) : evaluate f (-a) = -evaluate f a := by
  change f (-a.numerator) / f a.denominator = -(f a.numerator / f a.denominator)
  rw [map_neg, neg_div]

theorem evaluate_add (a b : LocalizedRatio R) (h : f (a + b).denominator ≠ 0) :
    evaluate f (a + b) = evaluate f a + evaluate f b := by
  change f (a.denominator * b.denominator) ≠ 0 at h
  rw [map_mul] at h
  have ha := left_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul h
  change f (a.numerator * b.denominator + b.numerator * a.denominator) /
    f (a.denominator * b.denominator) = f a.numerator / f a.denominator + f b.numerator / f b.denominator
  rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ ha hb]
  rw [mul_comm (f b.numerator) (f a.denominator)]

theorem evaluate_sub (a b : LocalizedRatio R) (h : f (a - b).denominator ≠ 0) :
    evaluate f (a - b) = evaluate f a - evaluate f b := by
  change evaluate f (a + -b) = _
  rw [evaluate_add f a (-b) h, evaluate_neg, sub_eq_add_neg]

@[simp] theorem evaluate_mul (a b : LocalizedRatio R) :
    evaluate f (a * b) = evaluate f a * evaluate f b := by
  change f (a.numerator * b.numerator) / f (a.denominator * b.denominator) =
    (f a.numerator / f a.denominator) * (f b.numerator / f b.denominator)
  rw [map_mul, map_mul, mul_div_mul_comm]

theorem evaluate_inv (a : LocalizedRatio R) (h : f a⁻¹.denominator ≠ 0) :
    evaluate f a⁻¹ = (evaluate f a)⁻¹ := by
  change f (a.numerator * a.denominator) ≠ 0 at h
  rw [map_mul] at h
  have hn := left_ne_zero_of_mul h
  have hd := right_ne_zero_of_mul h
  change f (a.denominator ^ 2) / f (a.numerator * a.denominator) = (f a.numerator / f a.denominator)⁻¹
  rw [map_pow, map_mul, inv_div]
  field_simp
  ring

@[simp] theorem evaluate_natCast (n : ℕ) :
    evaluate f (OfNat.ofNat n : LocalizedRatio R) = (n : F) := by
  change evaluate f (ofRing (n : R)) = (n : F)
  rw [evaluate_ofRing, map_natCast]

@[simp] theorem evaluate_pow (a : LocalizedRatio R) (n : ℕ) :
    evaluate f (a ^ n) = evaluate f a ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change evaluate f (1 : LocalizedRatio R) = 1
    simpa only [Nat.cast_one] using evaluate_natCast f 1
  | succ n ih =>
    change evaluate f (a ^ n * a) = _
    rw [evaluate_mul, ih, pow_succ]

/-- The denominator remains nonzero under the chosen specialization. -/
def Good (a : LocalizedRatio R) : Prop := f a.denominator ≠ 0

@[simp] theorem good_ofRing (a : R) : Good f (ofRing a) := by simp [Good, ofRing]

@[simp] theorem good_natCast (n : ℕ) : Good f (OfNat.ofNat n : LocalizedRatio R) :=
  good_ofRing f (n : R)

@[simp] theorem good_neg (a : LocalizedRatio R) : Good f (-a) ↔ Good f a := Iff.rfl

@[simp] theorem good_add (a b : LocalizedRatio R) : Good f (a + b) ↔ Good f a ∧ Good f b := by
  change f (a.denominator * b.denominator) ≠ 0 ↔ _
  rw [map_mul, mul_ne_zero_iff]
  rfl

@[simp] theorem good_sub (a b : LocalizedRatio R) : Good f (a - b) ↔ Good f a ∧ Good f b := good_add f a (-b)

@[simp] theorem good_mul (a b : LocalizedRatio R) : Good f (a * b) ↔ Good f a ∧ Good f b := good_add f a b

@[simp] theorem good_inv (a : LocalizedRatio R) : Good f a⁻¹ ↔ Good f a ∧ evaluate f a ≠ 0 := by
  change f (a.numerator * a.denominator) ≠ 0 ↔ _
  rw [map_mul, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h.2, div_ne_zero h.1 h.2⟩, fun h =>
    ⟨fun he => h.2 (by simp [evaluate, he]), h.1⟩⟩

@[simp] theorem good_div (a b : LocalizedRatio R) :
    Good f (a / b) ↔ Good f a ∧ Good f b ∧ evaluate f b ≠ 0 := by
  change Good f (a * b⁻¹) ↔ _
  rw [good_mul, good_inv]

theorem evaluate_div (a b : LocalizedRatio R) (h : Good f (a / b)) :
    evaluate f (a / b) = evaluate f a / evaluate f b := by
  have hb : Good f b⁻¹ := (good_inv f b).mpr ((good_div f a b).mp h).2
  change evaluate f (a * b⁻¹) = _
  rw [evaluate_mul, evaluate_inv f b hb, div_eq_mul_inv]

theorem good_pow (a : LocalizedRatio R) (n : ℕ) (ha : Good f a) : Good f (a ^ n) := by
  induction n with
  | zero => exact good_natCast f 1
  | succ n ih => exact (good_mul f (a ^ n) a).mpr ⟨ih, ha⟩

/-- A fraction is defined at the chosen specialization and has the stated value. -/
structure Represents (a : LocalizedRatio R) (v : F) : Prop where
  good : Good f a
  value : evaluate f a = v

namespace Represents

variable {f} {a b : LocalizedRatio R} {u v : F}

theorem ofRing (a : R) : Represents f (LocalizedRatio.ofRing a) (f a) :=
  ⟨good_ofRing f a, evaluate_ofRing f a⟩

theorem numeral (n : ℕ) : Represents f (OfNat.ofNat n : LocalizedRatio R) (n : F) :=
  ⟨good_natCast f n, evaluate_natCast f n⟩

protected theorem add (ha : Represents f a u) (hb : Represents f b v) : Represents f (a + b) (u + v) := by
  have hg := (good_add f a b).mpr ⟨ha.good, hb.good⟩
  exact ⟨hg, (evaluate_add f a b hg).trans (congrArg₂ (· + ·) ha.value hb.value)⟩

protected theorem neg (ha : Represents f a u) : Represents f (-a) (-u) :=
  ⟨(good_neg f a).mpr ha.good, (evaluate_neg f a).trans (congrArg Neg.neg ha.value)⟩

protected theorem sub (ha : Represents f a u) (hb : Represents f b v) : Represents f (a - b) (u - v) :=
  ⟨(good_sub f a b).mpr ⟨ha.good, hb.good⟩,
    (evaluate_sub f a b ((good_sub f a b).mpr ⟨ha.good, hb.good⟩)).trans (congrArg₂ (· - ·) ha.value hb.value)⟩

protected theorem mul (ha : Represents f a u) (hb : Represents f b v) : Represents f (a * b) (u * v) :=
  ⟨(good_mul f a b).mpr ⟨ha.good, hb.good⟩, (evaluate_mul f a b).trans (congrArg₂ (· * ·) ha.value hb.value)⟩

protected theorem pow (ha : Represents f a u) (n : ℕ) : Represents f (a ^ n) (u ^ n) :=
  ⟨good_pow f a n ha.good, (evaluate_pow f a n).trans (congrArg (· ^ n) ha.value)⟩

protected theorem inv (ha : Represents f a u) (hu : u ≠ 0) : Represents f a⁻¹ u⁻¹ := by
  have hg := (good_inv f a).mpr ⟨ha.good, ha.value.trans_ne hu⟩
  exact ⟨hg, (evaluate_inv f a hg).trans (congrArg Inv.inv ha.value)⟩

protected theorem div (ha : Represents f a u) (hb : Represents f b v) (hv : v ≠ 0) :
    Represents f (a / b) (u / v) := by
  have hg := (good_div f a b).mpr ⟨ha.good, hb.good, hb.value.trans_ne hv⟩
  exact ⟨hg, (evaluate_div f a b hg).trans (congrArg₂ (· / ·) ha.value hb.value)⟩

end Represents

end Evaluation

section Localization

variable (A : Type*) [CommRing A] [Algebra R A] (d : R) [IsLocalization.Away d A]

/-- Place the quotient in a localization away from a multiple of its denominator. -/
noncomputable def lift (a : LocalizedRatio R) (ha : a.denominator ∣ d) : A :=
  algebraMap R A a.numerator * (↑((IsLocalization.Away.isUnit_of_dvd d ha :
    IsUnit (algebraMap R A a.denominator)).unit⁻¹) : A)

theorem lift_mul_denominator (a : LocalizedRatio R) (ha : a.denominator ∣ d) :
    lift A d a ha * algebraMap R A a.denominator = algebraMap R A a.numerator := by
  let u := (IsLocalization.Away.isUnit_of_dvd d ha : IsUnit (algebraMap R A a.denominator)).unit
  have hu : (u : A) = algebraMap R A a.denominator :=
    (IsLocalization.Away.isUnit_of_dvd d ha : IsUnit (algebraMap R A a.denominator)).unit_spec
  change (algebraMap R A a.numerator * ↑u⁻¹) * algebraMap R A a.denominator = _
  rw [← hu, mul_assoc, Units.inv_mul, mul_one]

theorem map_lift {F : Type*} [Field F] (f : R →+* F) (g : A →+* F)
    (hg : g.comp (algebraMap R A) = f) (a : LocalizedRatio R) (ha : a.denominator ∣ d) :
    g (lift A d a ha) = evaluate f a := by
  have hf (x : R) : g (algebraMap R A x) = f x := DFunLike.congr_fun hg x
  have huv : IsUnit (f a.denominator) := by
    rw [← hf]
    exact (IsLocalization.Away.isUnit_of_dvd d ha : IsUnit (algebraMap R A a.denominator)).map g
  apply (eq_div_iff (isUnit_iff_ne_zero.mp huv)).mpr
  have h := congrArg g (lift_mul_denominator A d a ha)
  simpa only [map_mul, hf] using h

end Localization

end LocalizedRatio

end SaariVerification
