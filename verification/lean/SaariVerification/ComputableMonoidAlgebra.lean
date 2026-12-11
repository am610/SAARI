import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic

namespace SaariVerification

open scoped BigOperators

/-- A monoid algebra with executable coefficient arithmetic and finite-support
tabulation. The ordinary monoid algebra supplies its ring laws. -/
structure ComputableMonoidAlgebra (A R : Type*) [Semiring R] [AddMonoid A] where
  model : AddMonoidAlgebra R A

namespace ComputableMonoidAlgebra

variable {A R : Type*} [AddCommMonoid A] [LinearOrder A] [CommRing R] [DecidableEq R]

omit [AddCommMonoid A] [CommRing R] [DecidableEq R] in
private theorem lookup_graph_absent (f : A → R) (i : A) (l : List A) (h : i ∉ l) :
    List.lookup i (l.map fun j => (j, f j)) = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : i ≠ a := by intro he; exact h (he ▸ List.mem_cons_self ..)
    have hl : i ∉ l := fun he => h (List.mem_cons_of_mem _ he)
    simpa only [List.map_cons, List.lookup_cons, beq_false_of_ne ha, Bool.false_eq_true, if_false] using ih hl

private def sortedKeys (s : Multiset A) : List A :=
  Quot.liftOn s (List.insertionSort (· ≤ ·)) (fun l l' h => by
    apply List.eq_of_perm_of_sorted _ (List.sorted_insertionSort _ _) (List.sorted_insertionSort _ _)
    exact (List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))

omit [AddCommMonoid A] [CommRing R] [DecidableEq R] in
private theorem sortedKeys_eq (s : Multiset A) : sortedKeys s = s.sort (· ≤ ·) :=
  Quot.inductionOn s fun l => (List.mergeSort_eq_insertionSort (· ≤ ·) l).symm

private def cached (s : Finset A) (f : A → R) : A → R :=
  let entries := (sortedKeys s.val).map fun i => (i, f i)
  fun i => (List.lookup i entries).getD 0

omit [AddCommMonoid A] [DecidableEq R] in
private theorem cached_eq (s : Finset A) (f : A → R) (h : ∀ i, i ∉ s → f i = 0) (i : A) :
    cached s f i = f i := by
  simp only [cached, sortedKeys_eq]
  change (List.lookup i ((s.sort (· ≤ ·)).map fun j => (j, f j))).getD 0 = f i
  by_cases hi : i ∈ s
  · rw [List.lookup_graph f ((Finset.mem_sort _).2 hi), Option.getD_some]
  · rw [lookup_graph_absent _ _ _ (fun h' => hi ((Finset.mem_sort _).1 h')), Option.getD_none, h i hi]

private def tabulate (s : Finset A) (f : A → R) (h : ∀ i, i ∉ s → f i = 0) : ComputableMonoidAlgebra A R :=
  ⟨{ support := s.filter fun i => cached s f i ≠ 0
     toFun := cached s f
     mem_support_toFun := fun i => by
       rw [Finset.mem_filter, cached_eq s f h]
       exact ⟨And.right, fun hi => ⟨of_not_not (fun hn => hi (h i hn)), hi⟩⟩ }⟩

private theorem tabulate_apply (s : Finset A) (f : A → R) (h : ∀ i, i ∉ s → f i = 0) (i : A) :
    (tabulate s f h).model i = f i := cached_eq s f h i

omit [LinearOrder A] [DecidableEq R] in
private theorem model_injective : Function.Injective (model : ComputableMonoidAlgebra A R → AddMonoidAlgebra R A) :=
  fun _ _ h => congrArg ComputableMonoidAlgebra.mk h

private def entries (p : ComputableMonoidAlgebra A R) : List (A × R) :=
  (sortedKeys p.model.support.val).map fun i => (i, p.model i)

omit [DecidableEq R] in
private theorem lookup_entries (p : ComputableMonoidAlgebra A R) (i : A) :
    (List.lookup i p.entries).getD 0 = p.model i :=
  cached_eq p.model.support p.model (fun j hj => by
    exact of_not_not (fun hn => hj (Finsupp.mem_support_iff.mpr hn))) i

instance : DecidableEq (ComputableMonoidAlgebra A R) := fun p q =>
  if h : p.entries = q.entries then isTrue (model_injective (Finsupp.ext fun i => by
    rw [← lookup_entries p i, ← lookup_entries q i, h]))
  else isFalse fun hp => h (congrArg entries hp)

def monomial (degree : A) (a : R) : ComputableMonoidAlgebra A R :=
  tabulate {degree} (fun i => if i = degree then a else 0) (by
    intro i hi
    exact if_neg (fun he => hi (Finset.mem_singleton.mpr he)))

theorem model_monomial (degree : A) (a : R) : (monomial degree a).model = Finsupp.single degree a := by
  apply Finsupp.ext
  intro i
  rw [monomial, tabulate_apply, Finsupp.single_apply]
  by_cases hi : i = degree
  · subst i
    rfl
  · rw [if_neg hi, if_neg (Ne.symm hi)]

private def add (p q : ComputableMonoidAlgebra A R) : ComputableMonoidAlgebra A R :=
  tabulate (p.model.support ∪ q.model.support) (fun i => p.model i + q.model i) (by
    intro i hi
    simp only [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hi
    change p.model i + q.model i = 0
    rw [hi.1, hi.2, add_zero])

private def neg (p : ComputableMonoidAlgebra A R) : ComputableMonoidAlgebra A R :=
  tabulate p.model.support (fun i => -p.model i) (by
    intro i hi
    change -p.model i = 0
    have h : p.model i = 0 := of_not_not (fun he => hi (Finsupp.mem_support_iff.mpr he))
    rw [h, neg_zero])

private def productCoeff (p q : AddMonoidAlgebra R A) (i : A) : R :=
  ∑ j ∈ p.support, ∑ k ∈ q.support, if j + k = i then p j * q k else 0

private def multiply (p q : ComputableMonoidAlgebra A R) : ComputableMonoidAlgebra A R :=
  let s := (p.model.support ×ˢ q.model.support).image (fun ij => ij.1 + ij.2)
  tabulate s (productCoeff p.model q.model) (by
    intro i hi
    unfold productCoeff
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (fun he => hi (Finset.mem_image.mpr ⟨(j, k), Finset.mem_product.mpr ⟨hj, hk⟩, he⟩)))

instance : Zero (ComputableMonoidAlgebra A R) := ⟨monomial 0 0⟩
instance : One (ComputableMonoidAlgebra A R) := ⟨monomial 0 1⟩
instance : Add (ComputableMonoidAlgebra A R) := ⟨add⟩
instance : Neg (ComputableMonoidAlgebra A R) := ⟨neg⟩
instance : Sub (ComputableMonoidAlgebra A R) := ⟨fun p q => p + -q⟩
instance : Mul (ComputableMonoidAlgebra A R) := ⟨multiply⟩
instance : NatCast (ComputableMonoidAlgebra A R) := ⟨fun i => monomial 0 (i : R)⟩
instance : IntCast (ComputableMonoidAlgebra A R) := ⟨fun i => monomial 0 (i : R)⟩
instance : SMul ℕ (ComputableMonoidAlgebra A R) := ⟨nsmulRec⟩
instance : SMul ℤ (ComputableMonoidAlgebra A R) := ⟨zsmulRec⟩
instance : Pow (ComputableMonoidAlgebra A R) ℕ := ⟨fun p n => npowRec n p⟩

private theorem model_zero : (0 : ComputableMonoidAlgebra A R).model = 0 :=
  (model_monomial (0 : A) (0 : R)).trans (map_zero AddMonoidAlgebra.singleZeroRingHom)

private theorem model_one : (1 : ComputableMonoidAlgebra A R).model = 1 :=
  (model_monomial (0 : A) (1 : R)).trans (map_one AddMonoidAlgebra.singleZeroRingHom)

private theorem model_add (p q : ComputableMonoidAlgebra A R) : (p + q).model = p.model + q.model := by
  apply Finsupp.ext
  intro i
  change (add p q).model i = _
  rw [add, tabulate_apply, Finsupp.add_apply]

private theorem model_neg (p : ComputableMonoidAlgebra A R) : (-p).model = -p.model := by
  apply Finsupp.ext
  intro i
  change (neg p).model i = _
  rw [neg, tabulate_apply, Finsupp.neg_apply]

private theorem model_mul (p q : ComputableMonoidAlgebra A R) : (p * q).model = p.model * q.model := by
  apply Finsupp.ext
  intro i
  change (multiply p q).model i = _
  rw [multiply, tabulate_apply, AddMonoidAlgebra.mul_apply]
  rfl

private theorem model_nsmul (n : ℕ) (p : ComputableMonoidAlgebra A R) : (n • p).model = n • p.model := by
  induction n with
  | zero => exact model_zero.trans (zero_nsmul _).symm
  | succ n ih =>
    change (n • p + p).model = _
    rw [model_add, ih, succ_nsmul]

private theorem model_zsmul (n : ℤ) (p : ComputableMonoidAlgebra A R) : (n • p).model = n • p.model := by
  cases n with
  | ofNat n => exact (model_nsmul n p).trans (natCast_zsmul _ _).symm
  | negSucc n =>
    change (-(n.succ • p)).model = _
    rw [model_neg, model_nsmul, negSucc_zsmul]

private theorem model_pow (p : ComputableMonoidAlgebra A R) (n : ℕ) : (p ^ n).model = p.model ^ n := by
  induction n with
  | zero => exact model_one.trans (pow_zero _).symm
  | succ n ih =>
    change (p ^ n * p).model = _
    rw [model_mul, ih, pow_succ]

instance : CommRing (ComputableMonoidAlgebra A R) :=
  model_injective.commRing model model_zero model_one model_add model_mul model_neg
    (fun p q => (model_add p (-q)).trans (by rw [model_neg, sub_eq_add_neg])) model_nsmul model_zsmul model_pow
    (fun n => (model_monomial (0 : A) (n : R)).trans (map_natCast AddMonoidAlgebra.singleZeroRingHom n))
    (fun n => (model_monomial (0 : A) (n : R)).trans (map_intCast AddMonoidAlgebra.singleZeroRingHom n))

noncomputable def toMonoidAlgebra : ComputableMonoidAlgebra A R →+* AddMonoidAlgebra R A where
  toFun := model
  map_zero' := model_zero
  map_one' := model_one
  map_add' := model_add
  map_mul' := model_mul

def C : R →+* ComputableMonoidAlgebra A R where
  toFun := monomial 0
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := model_injective (by
    change (monomial (0 : A) (a + b)).model = ((monomial (0 : A) a) + (monomial (0 : A) b)).model
    rw [model_monomial, model_add, model_monomial, model_monomial]
    exact map_add AddMonoidAlgebra.singleZeroRingHom a b)
  map_mul' a b := model_injective (by
    change (monomial (0 : A) (a * b)).model = ((monomial (0 : A) a) * (monomial (0 : A) b)).model
    rw [model_monomial, model_mul, model_monomial, model_monomial]
    exact map_mul AddMonoidAlgebra.singleZeroRingHom a b)

@[simp] theorem toMonoidAlgebra_monomial (degree : A) (a : R) :
    toMonoidAlgebra (monomial degree a) = Finsupp.single degree a := model_monomial degree a

@[simp] theorem toMonoidAlgebra_C (a : R) :
    toMonoidAlgebra (C a : ComputableMonoidAlgebra A R) = AddMonoidAlgebra.singleZeroRingHom a :=
  model_monomial 0 a

omit [AddCommMonoid A] [CommRing R] [DecidableEq R] in
private theorem lookup_none_of_absent (i : A) (entries : List (A × R)) (h : i ∉ entries.map Prod.fst) :
    List.lookup i entries = none := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨k, v⟩
    simp only [List.map_cons, Prod.fst, List.mem_cons, not_or] at h
    simpa only [List.lookup_cons, beq_false_of_ne h.1, Bool.false_eq_true, if_false] using ih h.2

/-- Construct a coefficient table from its listed keys and values. -/
def ofEntries (entries : List (A × R)) : ComputableMonoidAlgebra A R :=
  tabulate (entries.map Prod.fst).toFinset (fun i => (List.lookup i entries).getD 0) (by
    intro i hi
    change (List.lookup i entries).getD 0 = 0
    rw [lookup_none_of_absent i entries (by simpa only [List.mem_toFinset] using hi), Option.getD_none])

private theorem model_ofEntries_apply (entries : List (A × R)) (i : A) :
    (ofEntries entries).model i = (List.lookup i entries).getD 0 := tabulate_apply _ _ _ _

private theorem ofEntries_nil : ofEntries ([] : List (A × R)) = 0 := by
  apply model_injective
  ext i
  rw [model_ofEntries_apply, model_zero]
  rfl

private theorem ofEntries_cons (i : A) (a : R) (entries : List (A × R)) (hi : i ∉ entries.map Prod.fst) :
    ofEntries ((i, a) :: entries) = monomial i a + ofEntries entries := by
  apply model_injective
  ext j
  rw [model_ofEntries_apply, model_add, model_monomial, Finsupp.add_apply, model_ofEntries_apply]
  by_cases h : j = i
  · subst j
    simp [List.lookup_cons, lookup_none_of_absent i entries hi]
  · simp [List.lookup_cons, beq_false_of_ne h, Finsupp.single_apply, Ne.symm h]

noncomputable def eval₂ {K : Type*} [CommRing K] (f : R →+* K) (g : Multiplicative A →* K) :
    ComputableMonoidAlgebra A R →+* K :=
  (AddMonoidAlgebra.liftNCRingHom f g (fun _ _ => mul_comm _ _)).comp toMonoidAlgebra

@[simp] theorem eval₂_monomial {K : Type*} [CommRing K] (f : R →+* K) (g : Multiplicative A →* K)
    (degree : A) (a : R) : eval₂ f g (monomial degree a) = f a * g (Multiplicative.ofAdd degree) := by
  change AddMonoidAlgebra.liftNC f.toAddMonoidHom g (monomial degree a).model = _
  rw [model_monomial, AddMonoidAlgebra.liftNC_single]
  rfl

theorem eval₂_ofEntries {K : Type*} [CommRing K] (f : R →+* K) (g : Multiplicative A →* K)
    (entries : List (A × R)) (h : (entries.map Prod.fst).Nodup) :
    eval₂ f g (ofEntries entries) =
      (entries.map (fun (i, a) => f a * g (Multiplicative.ofAdd i))).sum := by
  induction entries with
  | nil => rw [ofEntries_nil, map_zero]; rfl
  | cons entry entries ih =>
    obtain ⟨i, a⟩ := entry
    have hin := List.nodup_cons.mp h
    rw [ofEntries_cons i a entries hin.1, map_add, eval₂_monomial, ih hin.2]
    rfl

end ComputableMonoidAlgebra

end SaariVerification
