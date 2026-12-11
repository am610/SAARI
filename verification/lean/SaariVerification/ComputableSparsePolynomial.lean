import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic

namespace SaariVerification

open Polynomial
open scoped BigOperators Polynomial

/-- A polynomial whose arithmetic tabulates the nonzero coefficients.
The ordinary polynomial is its mathematical interpretation. -/
structure ComputableSparsePolynomial (R : Type*) [Semiring R] where
  polynomial : R[X]

namespace ComputableSparsePolynomial

variable {R : Type*} [CommRing R] [DecidableEq R]

omit [CommRing R] [DecidableEq R] in
private theorem lookup_graph_absent (f : ℕ → R) (i : ℕ) (l : List ℕ) (h : i ∉ l) :
    List.lookup i (l.map fun j => (j, f j)) = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : i ≠ a := by intro he; exact h (he ▸ List.mem_cons_self ..)
    have hl : i ∉ l := fun he => h (List.mem_cons_of_mem _ he)
    simpa only [List.map_cons, List.lookup_cons, beq_false_of_ne ha, Bool.false_eq_true, if_false] using ih hl

private def cached (s : Finset ℕ) (f : ℕ → R) : ℕ → R :=
  let entries := (s.sort (· ≤ ·)).map fun i => (i, f i)
  fun i => (List.lookup i entries).getD 0

omit [DecidableEq R] in
private theorem cached_eq (s : Finset ℕ) (f : ℕ → R) (h : ∀ i, i ∉ s → f i = 0) (i : ℕ) :
    cached s f i = f i := by
  unfold cached
  by_cases hi : i ∈ s
  · rw [List.lookup_graph f ((Finset.mem_sort _).2 hi), Option.getD_some]
  · rw [lookup_graph_absent _ _ _ (fun h' => hi ((Finset.mem_sort _).1 h')), Option.getD_none, h i hi]

private def tabulate (s : Finset ℕ) (f : ℕ → R) (h : ∀ i, i ∉ s → f i = 0) : ComputableSparsePolynomial R :=
  ⟨Polynomial.ofFinsupp
    { support := s.filter fun i => cached s f i ≠ 0
      toFun := cached s f
      mem_support_toFun := fun i => by
        rw [Finset.mem_filter, cached_eq s f h]
        exact ⟨And.right, fun hi => ⟨of_not_not (fun hn => hi (h i hn)), hi⟩⟩ }⟩

private theorem coeff_tabulate (s : Finset ℕ) (f : ℕ → R) (h : ∀ i, i ∉ s → f i = 0) (i : ℕ) :
    (tabulate s f h).polynomial.coeff i = f i := cached_eq s f h i

omit [DecidableEq R] in
private theorem polynomial_injective : Function.Injective (polynomial : ComputableSparsePolynomial R → R[X]) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

instance : DecidableEq (ComputableSparsePolynomial R) := fun p q =>
  letI : DecidableEq (AddMonoidAlgebra R ℕ) := inferInstanceAs (DecidableEq (ℕ →₀ R))
  if h : p.polynomial.toFinsupp = q.polynomial.toFinsupp then
    isTrue (polynomial_injective (Polynomial.toFinsupp_injective h))
  else isFalse fun hp => h (congrArg (fun u => u.polynomial.toFinsupp) hp)

omit [DecidableEq R] in
private theorem coeff_zero_of_absent (p : R[X]) (i : ℕ) (h : i ∉ p.support) : p.coeff i = 0 :=
  of_not_not (fun he => h (Polynomial.mem_support_iff.mpr he))

private def constant (a : R) : ComputableSparsePolynomial R :=
  tabulate {0} (fun i => if i = 0 then a else 0) (by
    intro i hi
    exact if_neg (fun he => hi (Finset.mem_singleton.mpr he)))

private theorem polynomial_constant (a : R) : (constant a).polynomial = Polynomial.C a := by
  apply Polynomial.ext
  intro i
  rw [constant, coeff_tabulate, coeff_C]

private def add (p q : ComputableSparsePolynomial R) : ComputableSparsePolynomial R :=
  tabulate (p.polynomial.support ∪ q.polynomial.support) (fun i => p.polynomial.coeff i + q.polynomial.coeff i) (by
    intro i hi
    simp only [Finset.mem_union, not_or, Polynomial.mem_support_iff, not_not] at hi
    change p.polynomial.coeff i + q.polynomial.coeff i = 0
    rw [hi.1, hi.2, add_zero])

private def neg (p : ComputableSparsePolynomial R) : ComputableSparsePolynomial R :=
  tabulate p.polynomial.support (fun i => -p.polynomial.coeff i) (by
    intro i hi
    change -p.polynomial.coeff i = 0
    rw [coeff_zero_of_absent _ _ hi, neg_zero])

private def productCoeff (p q : R[X]) (i : ℕ) : R :=
  ∑ j ∈ p.support, if j ≤ i then p.coeff j * q.coeff (i - j) else 0

private theorem productCoeff_eq (p q : R[X]) (i : ℕ) : productCoeff p q i = (p * q).coeff i := by
  rw [productCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let term := fun j => if j ≤ i then p.coeff j * q.coeff (i - j) else 0
  change ∑ j ∈ p.support, term j = _
  have hLeft : (∑ j ∈ p.support ∩ Finset.range (i + 1), term j) = ∑ j ∈ p.support, term j := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro j _ hnot
    have hj : ¬ j ≤ i := by
      intro he
      exact hnot (Finset.mem_inter.mpr ⟨‹j ∈ p.support›, Finset.mem_range.mpr (by omega)⟩)
    simp [term, hj]
  have hRight : (∑ j ∈ p.support ∩ Finset.range (i + 1), term j) = ∑ j ∈ Finset.range (i + 1), term j := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro j hj hnot
    have hZero : p.coeff j = 0 := coeff_zero_of_absent _ _ (fun h => hnot (Finset.mem_inter.mpr ⟨h, hj⟩))
    simp [term, hZero]
  rw [← hLeft, hRight]
  apply Finset.sum_congr rfl
  intro j hj
  have hji := Finset.mem_range.mp hj
  simp [term, show j ≤ i by omega]

private def multiply (p q : ComputableSparsePolynomial R) : ComputableSparsePolynomial R :=
  let s := (p.polynomial.support ×ˢ q.polynomial.support).image (fun ij => ij.1 + ij.2)
  tabulate s (productCoeff p.polynomial q.polynomial) (by
    intro i hi
    unfold productCoeff
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hji : j ≤ i
    · have hq : i - j ∉ q.polynomial.support := by
        intro he
        apply hi
        apply Finset.mem_image.mpr
        refine ⟨(j, i - j), Finset.mem_product.mpr ⟨hj, he⟩, ?_⟩
        exact Nat.add_sub_of_le hji
      simp [hji, coeff_zero_of_absent _ _ hq]
    · simp [hji])

instance : Zero (ComputableSparsePolynomial R) := ⟨constant 0⟩
instance : One (ComputableSparsePolynomial R) := ⟨constant 1⟩
instance : Add (ComputableSparsePolynomial R) := ⟨add⟩
instance : Neg (ComputableSparsePolynomial R) := ⟨neg⟩
instance : Sub (ComputableSparsePolynomial R) := ⟨fun p q => p + -q⟩
instance : Mul (ComputableSparsePolynomial R) := ⟨multiply⟩
instance : NatCast (ComputableSparsePolynomial R) := ⟨fun i => constant (i : R)⟩
instance : IntCast (ComputableSparsePolynomial R) := ⟨fun i => constant (i : R)⟩
instance : SMul ℕ (ComputableSparsePolynomial R) := ⟨nsmulRec⟩
instance : SMul ℤ (ComputableSparsePolynomial R) := ⟨zsmulRec⟩
instance : Pow (ComputableSparsePolynomial R) ℕ := ⟨fun p n => npowRec n p⟩

private theorem polynomial_zero : (0 : ComputableSparsePolynomial R).polynomial = 0 :=
  (polynomial_constant (0 : R)).trans (map_zero Polynomial.C)

private theorem polynomial_one : (1 : ComputableSparsePolynomial R).polynomial = 1 :=
  (polynomial_constant (1 : R)).trans (map_one Polynomial.C)

private theorem polynomial_add (p q : ComputableSparsePolynomial R) :
    (p + q).polynomial = p.polynomial + q.polynomial := by
  apply Polynomial.ext
  intro i
  change (add p q).polynomial.coeff i = _
  rw [add, coeff_tabulate, coeff_add]

private theorem polynomial_neg (p : ComputableSparsePolynomial R) :
    (-p).polynomial = -p.polynomial := by
  apply Polynomial.ext
  intro i
  change (neg p).polynomial.coeff i = _
  rw [neg, coeff_tabulate, coeff_neg]

private theorem polynomial_mul (p q : ComputableSparsePolynomial R) :
    (p * q).polynomial = p.polynomial * q.polynomial := by
  apply Polynomial.ext
  intro i
  change (multiply p q).polynomial.coeff i = _
  rw [multiply, coeff_tabulate, productCoeff_eq]

private theorem polynomial_nsmul (n : ℕ) (p : ComputableSparsePolynomial R) :
    (n • p).polynomial = n • p.polynomial := by
  induction n with
  | zero => exact polynomial_zero.trans (zero_nsmul _).symm
  | succ n ih =>
    change (n • p + p).polynomial = _
    rw [polynomial_add, ih, succ_nsmul]

private theorem polynomial_zsmul (n : ℤ) (p : ComputableSparsePolynomial R) :
    (n • p).polynomial = n • p.polynomial := by
  cases n with
  | ofNat n => exact (polynomial_nsmul n p).trans (natCast_zsmul _ _).symm
  | negSucc n =>
    change (-(n.succ • p)).polynomial = _
    rw [polynomial_neg, polynomial_nsmul, negSucc_zsmul]

private theorem polynomial_pow (p : ComputableSparsePolynomial R) (n : ℕ) :
    (p ^ n).polynomial = p.polynomial ^ n := by
  induction n with
  | zero => exact polynomial_one.trans (pow_zero _).symm
  | succ n ih =>
    change (p ^ n * p).polynomial = _
    rw [polynomial_mul, ih, pow_succ]

instance : CommRing (ComputableSparsePolynomial R) :=
  polynomial_injective.commRing polynomial polynomial_zero polynomial_one polynomial_add polynomial_mul
    polynomial_neg (fun p q => (polynomial_add p (-q)).trans (by rw [polynomial_neg, sub_eq_add_neg]))
    polynomial_nsmul polynomial_zsmul polynomial_pow
    (fun n => (polynomial_constant (n : R)).trans (map_natCast Polynomial.C n))
    (fun n => (polynomial_constant (n : R)).trans (map_intCast Polynomial.C n))

noncomputable def toPolynomial : ComputableSparsePolynomial R →+* R[X] where
  toFun := polynomial
  map_zero' := polynomial_zero
  map_one' := polynomial_one
  map_add' := polynomial_add
  map_mul' := polynomial_mul

def C : R →+* ComputableSparsePolynomial R where
  toFun := constant
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := polynomial_injective (by rw [polynomial_constant, polynomial_add, polynomial_constant,
    polynomial_constant, map_add])
  map_mul' a b := polynomial_injective (by rw [polynomial_constant, polynomial_mul, polynomial_constant,
    polynomial_constant, map_mul])

def X : ComputableSparsePolynomial R :=
  tabulate {1} (fun i => if i = 1 then 1 else 0) (by
    intro i hi
    exact if_neg (fun he => hi (Finset.mem_singleton.mpr he)))

def ofList (coefficients : List R) : ComputableSparsePolynomial R :=
  tabulate (Finset.range coefficients.length) (fun i => coefficients[i]?.getD 0) (by
    intro i hi
    have hLength : coefficients.length ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    change coefficients[i]?.getD 0 = 0
    rw [List.getElem?_eq_none hLength, Option.getD_none])

@[simp] theorem toPolynomial_C (a : R) : toPolynomial (C a) = Polynomial.C a := polynomial_constant a

@[simp] theorem toPolynomial_X : toPolynomial (X : ComputableSparsePolynomial R) = Polynomial.X := by
  apply Polynomial.ext
  intro i
  change (X : ComputableSparsePolynomial R).polynomial.coeff i = _
  rw [X, coeff_tabulate, coeff_X]
  by_cases hi : i = 1 <;> simp [hi, eq_comm]

noncomputable def eval₂ {K : Type*} [CommRing K] (f : R →+* K) (x : K) :
    ComputableSparsePolynomial R →+* K := (Polynomial.eval₂RingHom f x).comp toPolynomial

@[simp] theorem eval₂_C {K : Type*} [CommRing K] (f : R →+* K) (x : K) (a : R) : eval₂ f x (C a) = f a := by
  simp [eval₂]

@[simp] theorem eval₂_X {K : Type*} [CommRing K] (f : R →+* K) (x : K) :
    eval₂ f x (X : ComputableSparsePolynomial R) = x := by
  simp [eval₂]

end ComputableSparsePolynomial

end SaariVerification
