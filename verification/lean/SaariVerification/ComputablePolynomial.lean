import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic
import SaariVerification.BezoutPolynomialCertificate

namespace SaariVerification

open Polynomial
open scoped Polynomial

namespace ComputablePolynomial

variable {R : Type*} [Zero R] [DecidableEq R]

def trim : List R → List R
  | [] => []
  | a :: as =>
      let tail := trim as
      if a = 0 ∧ tail = [] then [] else a :: tail

private theorem trim_idempotent (a : List R) : trim (trim a) = trim a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split_ifs with h
    · rfl
    · rw [trim, ih, if_neg h]

private theorem trim_tail (a : R) (as : List R) (h : trim (a :: as) = a :: as) :
    trim as = as ∧ ¬(a = 0 ∧ as = []) := by
  by_cases he : a = 0 ∧ trim as = []
  · have hn : ([] : List R) = a :: as := by simpa only [trim, if_pos he] using h
    exact List.noConfusion hn
  · have hn : a :: trim as = a :: as := by simpa only [trim, if_neg he] using h
    have ht := (List.cons.inj hn).2
    exact ⟨ht, by simpa only [ht] using he⟩

end ComputablePolynomial

/-- A polynomial stored as a finite coefficient list with trailing zeros removed. -/
structure ComputablePolynomial (R : Type*) [Zero R] [DecidableEq R] where
  data : List R
  trimmed : ComputablePolynomial.trim data = data

namespace ComputablePolynomial

variable {R : Type*} [CommRing R] [DecidableEq R]

instance : DecidableEq (ComputablePolynomial R) := fun a b =>
  if h : a.data = b.data then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse fun he => h (congrArg ComputablePolynomial.data he)

def ofList (a : List R) : ComputablePolynomial R := ⟨trim a, trim_idempotent a⟩

private def addLists : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addLists as bs

private def mulLists : List R → List R → List R
  | [], _ => []
  | a :: as, b =>
    let tail := 0 :: mulLists as b
    if a = 0 then tail else addLists (b.map (a * ·)) tail

instance : Zero (ComputablePolynomial R) := ⟨ofList []⟩
instance : One (ComputablePolynomial R) := ⟨ofList [1]⟩
instance : Add (ComputablePolynomial R) := ⟨fun a b => ofList (addLists a.data b.data)⟩
instance : Neg (ComputablePolynomial R) := ⟨fun a => ofList (a.data.map Neg.neg)⟩
instance : Sub (ComputablePolynomial R) := ⟨fun a b => a + -b⟩
instance : Mul (ComputablePolynomial R) := ⟨fun a b => ofList (mulLists a.data b.data)⟩
instance : SMul ℕ (ComputablePolynomial R) := ⟨nsmulRec⟩
instance : SMul ℤ (ComputablePolynomial R) := ⟨zsmulRec⟩
instance : NatCast (ComputablePolynomial R) := ⟨fun n => ofList [(n : R)]⟩
instance : IntCast (ComputablePolynomial R) := ⟨fun n => ofList [(n : R)]⟩
instance : Pow (ComputablePolynomial R) ℕ := ⟨fun a n => npowRec n a⟩

private noncomputable def fromList : List R → R[X]
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * fromList as

private theorem fromList_trim (a : List R) : fromList (trim a) = fromList a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split_ifs with he
    · obtain ⟨ha, htail⟩ := he
      rw [htail, fromList] at ih
      rw [fromList, fromList, ha, ← ih, map_zero, mul_zero, add_zero]
    · rw [fromList, fromList, ih]

private theorem fromList_add (a b : List R) : fromList (addLists a b) = fromList a + fromList b := by
  induction a generalizing b with
  | nil => simp only [addLists, fromList, zero_add]
  | cons a as ih =>
    cases b with
    | nil => simp only [addLists, fromList, add_zero]
    | cons b bs =>
      simp only [addLists, fromList, ih, map_add, mul_add]
      ring

private theorem fromList_neg (a : List R) : fromList (a.map Neg.neg) = -fromList a := by
  induction a with
  | nil => simp only [List.map_nil, fromList, neg_zero]
  | cons a as ih => simp only [List.map_cons, fromList, ih, map_neg, mul_neg, neg_add]

private theorem fromList_scale (c : R) (a : List R) : fromList (a.map (c * ·)) = Polynomial.C c * fromList a := by
  induction a with
  | nil => simp only [List.map_nil, fromList, mul_zero]
  | cons a as ih =>
    simp only [List.map_cons, fromList, ih, map_mul, mul_add]
    ring

private theorem fromList_mul (a b : List R) : fromList (mulLists a b) = fromList a * fromList b := by
  induction a with
  | nil => simp only [mulLists, fromList, zero_mul]
  | cons a as ih =>
    rw [mulLists]
    split_ifs with h
    · simp only [fromList, h, ih, map_zero, zero_add, mul_assoc]
    · simp only [fromList_add, fromList_scale, fromList, ih, map_zero, zero_add, add_mul, mul_assoc]

private theorem fromList_cons_eq {a b : R} {as bs : List R} (h : fromList (a :: as) = fromList (b :: bs)) :
    a = b ∧ fromList as = fromList bs := by
  have hconst : a = b := by
    simpa only [fromList, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero] using congrArg (fun p : R[X] => p.coeff 0) h
  refine ⟨hconst, ?_⟩
  ext j
  have h' := congrArg (fun p : R[X] => p.coeff (j + 1)) h
  simpa only [fromList, coeff_add, coeff_C_succ, coeff_X_mul, zero_add] using h'

private theorem fromList_injective_of_trim {a b : List R} (ha : trim a = a) (hb : trim b = b)
    (h : fromList a = fromList b) : a = b := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => rfl
    | cons b bs ih =>
      have he : fromList (0 :: ([] : List R)) = fromList (b :: bs) := by
        simpa only [fromList, map_zero, mul_zero, add_zero] using h
      obtain ⟨h₀, htail⟩ := fromList_cons_eq he
      obtain ⟨htrim, hne⟩ := trim_tail b bs hb
      exact (hne ⟨h₀.symm, (ih htrim htail).symm⟩).elim
  | cons a as ih =>
    obtain ⟨hta, hna⟩ := trim_tail a as ha
    cases b with
    | nil =>
      have he : fromList (a :: as) = fromList (0 :: ([] : List R)) := by
        simpa only [fromList, map_zero, mul_zero, add_zero] using h
      obtain ⟨h₀, htail⟩ := fromList_cons_eq he
      exact (hna ⟨h₀, ih hta rfl htail⟩).elim
    | cons b bs =>
      obtain ⟨he, htail⟩ := fromList_cons_eq h
      obtain ⟨htb, _⟩ := trim_tail b bs hb
      rw [he, ih hta htb htail]

private noncomputable def project (a : ComputablePolynomial R) : R[X] := fromList a.data

private theorem project_injective : Function.Injective (project (R := R)) := by
  intro a b h
  cases a
  cases b
  congr 1
  exact fromList_injective_of_trim ‹_› ‹_› h

private theorem project_ofList (a : List R) : project (ofList a) = fromList a := fromList_trim _

private theorem project_mul (a b : ComputablePolynomial R) : project (a * b) = project a * project b := by
  change project (ofList _) = _
  rw [project_ofList, fromList_mul]
  rfl

private theorem project_add (a b : ComputablePolynomial R) : project (a + b) = project a + project b := by
  change project (ofList _) = _
  rw [project_ofList, fromList_add]
  rfl

private theorem project_neg (a : ComputablePolynomial R) : project (-a) = -project a := by
  change project (ofList _) = _
  rw [project_ofList, fromList_neg]
  rfl

private theorem project_zero : project (0 : ComputablePolynomial R) = 0 := rfl

private theorem project_constant (a : R) : project (ofList [a]) = Polynomial.C a := by
  rw [project_ofList, fromList, fromList, mul_zero, add_zero]

private theorem project_one : project (1 : ComputablePolynomial R) = 1 := by
  change project (ofList [1]) = 1
  rw [project_constant, map_one]

private theorem project_nsmul (n : ℕ) (a : ComputablePolynomial R) : project (n • a) = n • project a := by
  induction n with
  | zero =>
    change project (0 : ComputablePolynomial R) = _
    rw [project_zero, zero_nsmul]
  | succ n ih =>
    change project (n • a + a) = _
    rw [project_add, ih, succ_nsmul]

private theorem project_zsmul (n : ℤ) (a : ComputablePolynomial R) : project (n • a) = n • project a := by
  cases n with
  | ofNat n =>
    change project (n • a) = (n : ℤ) • project a
    simpa only [natCast_zsmul] using project_nsmul n a
  | negSucc n =>
    change project (-(n.succ • a)) = _
    rw [project_neg, project_nsmul]
    exact (negSucc_zsmul _ _).symm

private theorem project_pow (a : ComputablePolynomial R) (n : ℕ) : project (a ^ n) = project a ^ n := by
  induction n with
  | zero => exact project_one.trans (pow_zero _).symm
  | succ n ih =>
    change project (a ^ n * a) = _
    rw [project_mul, ih, pow_succ]

instance : CommRing (ComputablePolynomial R) :=
  project_injective.commRing project project_zero project_one project_add project_mul project_neg
    (fun a b => (project_add a (-b)).trans (congrArg (project a + ·) (project_neg b)))
    project_nsmul project_zsmul project_pow
    (fun n => (project_constant (n : R)).trans (map_natCast Polynomial.C n))
    (fun n => (project_constant (n : R)).trans (map_intCast Polynomial.C n))

noncomputable def toPolynomial : ComputablePolynomial R →+* R[X] where
  toFun := project
  map_zero' := project_zero
  map_one' := project_one
  map_add' := project_add
  map_mul' := project_mul

theorem toPolynomial_injective : Function.Injective (toPolynomial (R := R)) := project_injective

theorem toPolynomial_ofList (a : List R) : toPolynomial (ofList a) = polynomialOfCoefficients a := by
  rw [show toPolynomial (ofList a) = fromList a from project_ofList a]
  induction a with
  | nil => rfl
  | cons c cs ih => simp only [fromList, polynomialOfCoefficients, ih]

def C : R →+* ComputablePolynomial R where
  toFun a := ofList [a]
  map_zero' := project_injective (project_constant 0 |>.trans (map_zero Polynomial.C) |>.trans project_zero.symm)
  map_one' := rfl
  map_add' a b := project_injective (by rw [project_constant, project_add, project_constant, project_constant, map_add])
  map_mul' a b := project_injective (by rw [project_constant, project_mul, project_constant, project_constant, map_mul])

def X : ComputablePolynomial R := ofList [0, 1]

@[simp] theorem toPolynomial_C (a : R) : toPolynomial (C a) = Polynomial.C a := project_constant a

@[simp] theorem toPolynomial_X : toPolynomial (X : ComputablePolynomial R) = Polynomial.X := by
  change project (ofList [0, 1]) = _
  rw [project_ofList, fromList, fromList, fromList, mul_zero, add_zero, map_zero, zero_add, map_one, mul_one]

noncomputable def eval₂ {S : Type*} [CommRing S] (f : R →+* S) (s : S) : ComputablePolynomial R →+* S :=
  (Polynomial.eval₂RingHom f s).comp toPolynomial

@[simp] theorem eval₂_C {S : Type*} [CommRing S] (f : R →+* S) (s : S) (a : R) : eval₂ f s (C a) = f a := by
  simp [eval₂]

@[simp] theorem eval₂_X {S : Type*} [CommRing S] (f : R →+* S) (s : S) : eval₂ f s (X : ComputablePolynomial R) = s := by
  simp [eval₂]

private def clearedEvalList (a b : R) : ℕ → List R → R
  | _, [] => 0
  | n, c :: cs => c * a ^ n + b * clearedEvalList a b (n - 1) cs

/-- Evaluate a polynomial at a ratio while multiplying by a specified
power of the denominator. The calculation uses retained coefficients. -/
def clearedEval (p : ComputablePolynomial R) (n : ℕ) (a b : R) : R :=
  clearedEvalList a b n p.data

private theorem map_clearedEvalList {S : Type*} [CommRing S] (f : R →+* S) (a b : R)
    (z : S) (hz : f a * z = f b) (n : ℕ) (values : List R) (hLength : values.length ≤ n + 1) :
    f (clearedEvalList a b n values) = f a ^ n * (fromList values).eval₂ f z := by
  induction n generalizing values with
  | zero =>
    cases values with
    | nil => simp [clearedEvalList, fromList]
    | cons c cs =>
      have hc : cs = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hLength
        omega
      subst cs
      simp [clearedEvalList, fromList]
  | succ n ih =>
    cases values with
    | nil => simp [clearedEvalList, fromList]
    | cons c cs =>
      have hcs : cs.length ≤ n + 1 := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hLength
      simp only [clearedEvalList, fromList, Nat.succ_sub_one, map_add, map_mul, map_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, ih cs hcs]
      rw [← hz, pow_succ]
      ring

theorem map_clearedEval {S : Type*} [CommRing S] (f : R →+* S) (p : ComputablePolynomial R)
    (n : ℕ) (a b : R) (z : S) (hz : f a * z = f b) (hLength : p.data.length ≤ n + 1) :
    f (p.clearedEval n a b) = f a ^ n * eval₂ f z p :=
  map_clearedEvalList f a b z hz n p.data hLength

end ComputablePolynomial

end SaariVerification
