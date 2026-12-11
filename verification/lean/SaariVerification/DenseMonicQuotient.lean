import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic
import SaariVerification.BezoutPolynomialCertificate

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- A coefficient vector representing a residue modulo a monic polynomial.
The leading coefficient is implicit. -/
structure DenseMonicQuotient {R : Type*} {d : ℕ} (h : Fin (d + 1) → R) where
  data : Vector R (d + 1)
  deriving DecidableEq

namespace DenseMonicQuotient

variable {R : Type*} {d : ℕ} {h : Fin (d + 1) → R}

def coeffs (a : DenseMonicQuotient h) (i : Fin (d + 1)) : R := a.data[i.val]

def ofFn (a : Fin (d + 1) → R) : DenseMonicQuotient h := ⟨Vector.ofFn a⟩

@[simp] theorem coeffs_ofFn (a : Fin (d + 1) → R) (i : Fin (d + 1)) : (ofFn (h := h) a).coeffs i = a i :=
  Vector.getElem_ofFn i.isLt

@[simp] theorem coeffs_ofFn_fun (a : Fin (d + 1) → R) : (ofFn (h := h) a).coeffs = a :=
  funext (coeffs_ofFn a)

@[ext] theorem ext {a b : DenseMonicQuotient h} (he : ∀ i, a.coeffs i = b.coeffs i) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact congrArg DenseMonicQuotient.mk (Vector.ext fun i hi => he ⟨i, hi⟩)

variable [CommRing R]

def ofConstant (c : R) : DenseMonicQuotient h := ofFn fun i => if i.val = 0 then c else 0

instance : Zero (DenseMonicQuotient h) := ⟨ofFn fun _ => 0⟩
instance : One (DenseMonicQuotient h) := ⟨ofConstant 1⟩
instance : Add (DenseMonicQuotient h) := ⟨fun a b => ofFn fun i => a.coeffs i + b.coeffs i⟩
instance : Neg (DenseMonicQuotient h) := ⟨fun a => ofFn fun i => -a.coeffs i⟩
instance : Sub (DenseMonicQuotient h) := ⟨fun a b => ofFn fun i => a.coeffs i - b.coeffs i⟩
instance : SMul ℕ (DenseMonicQuotient h) := ⟨fun n a => ofFn fun i => n • a.coeffs i⟩
instance : SMul ℤ (DenseMonicQuotient h) := ⟨fun n a => ofFn fun i => n • a.coeffs i⟩
instance : NatCast (DenseMonicQuotient h) := ⟨fun n => ofConstant n⟩
instance : IntCast (DenseMonicQuotient h) := ⟨fun n => ofConstant n⟩

def scale (c : R) (a : DenseMonicQuotient h) : DenseMonicQuotient h := ofFn fun i => c * a.coeffs i

/-- Multiply by the residue of `X` using the single monic relation. -/
def mulX (a : DenseMonicQuotient h) : DenseMonicQuotient h :=
  ofFn fun i => (if i.val = 0 then 0 else a.coeffs ⟨i.val - 1, by omega⟩) - a.coeffs (Fin.last d) * h i

private def mulList (b : DenseMonicQuotient h) : List R → DenseMonicQuotient h
  | [] => 0
  | c :: cs => scale c b + mulX (mulList b cs)

instance : Mul (DenseMonicQuotient h) := ⟨fun a b => mulList b (List.ofFn a.coeffs)⟩
instance : Pow (DenseMonicQuotient h) ℕ := ⟨fun a n => npowRec n a⟩

noncomputable section

private def vectorPolynomial {n : ℕ} (a : Fin n → R) : R[X] := ∑ i, C (a i) * X ^ (i : ℕ)

def modulus (h : Fin (d + 1) → R) : R[X] := X ^ (d + 1) + vectorPolynomial h

private theorem coeff_vectorPolynomial {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (vectorPolynomial a).coeff k = if hk : k < n then a ⟨k, hk⟩ else 0 := by
  simp only [vectorPolynomial, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hne : k ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hne]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hne : k ≠ j.val := fun e => hk (e.symm ▸ j.isLt)
    simp [hne]

private theorem degree_vectorPolynomial {n : ℕ} (a : Fin n → R) :
    (vectorPolynomial a).degree < n := degree_sum_fin_lt a

private theorem vectorPolynomial_zero {n : ℕ} : vectorPolynomial (fun _ : Fin n => (0 : R)) = 0 := by
  simp [vectorPolynomial]

private theorem vectorPolynomial_add {n : ℕ} (a b : Fin n → R) :
    vectorPolynomial (fun i => a i + b i) = vectorPolynomial a + vectorPolynomial b := by
  simp only [vectorPolynomial, map_add, add_mul, Finset.sum_add_distrib]

private theorem vectorPolynomial_scale {n : ℕ} (c : R) (a : Fin n → R) :
    vectorPolynomial (fun i => c * a i) = C c * vectorPolynomial a := by
  simp only [vectorPolynomial, map_mul, mul_assoc, Finset.mul_sum]

private theorem vectorPolynomial_constant (c : R) : vectorPolynomial (ofConstant (h := h) c).coeffs = C c := by
  ext k
  rw [coeff_vectorPolynomial, coeff_C]
  by_cases hk : k = 0
  · subst k
    simp [ofConstant]
  · simp [ofConstant, hk]

private theorem modulus_monic : (modulus h).Monic := monic_X_pow_add (degree_vectorPolynomial h)

private theorem modulus_degree [Nontrivial R] : (modulus h).degree = ((d + 1 : ℕ) : WithBot ℕ) := by
  unfold modulus
  rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_vectorPolynomial h

private def embed (a : DenseMonicQuotient h) : AdjoinRoot (modulus h) :=
  AdjoinRoot.mk _ (vectorPolynomial a.coeffs)

private theorem embed_injective [Nontrivial R] : Function.Injective (embed (h := h)) := by
  intro a b hab
  have hRem := congrArg (AdjoinRoot.modByMonicHom (modulus_monic (h := h))) hab
  simp only [embed, AdjoinRoot.modByMonicHom_mk] at hRem
  have hSmall (v : Fin (d + 1) → R) : (vectorPolynomial v).degree < (modulus h).degree := by
    rw [modulus_degree]
    exact degree_vectorPolynomial v
  rw [(modByMonic_eq_self_iff modulus_monic).mpr (hSmall a.coeffs),
    (modByMonic_eq_self_iff modulus_monic).mpr (hSmall b.coeffs)] at hRem
  ext i
  have hc := congrArg (fun p : R[X] => p.coeff i.val) hRem
  simpa only [coeff_vectorPolynomial, dif_pos i.isLt] using hc

private theorem vectorPolynomial_mulX (a : DenseMonicQuotient h) :
    vectorPolynomial (mulX a).coeffs = X * vectorPolynomial a.coeffs - C (a.coeffs (Fin.last d)) * modulus h := by
  ext k
  simp only [modulus, coeff_sub, coeff_C_mul, coeff_add, coeff_X_pow, coeff_vectorPolynomial]
  rw [← pow_one (X : R[X]), coeff_X_pow_mul', coeff_vectorPolynomial]
  by_cases hk : k < d + 1
  · by_cases hz : k = 0
    · subst k
      simp [mulX]
    · have h₁ : 1 ≤ k := by omega
      have h₂ : k - 1 < d + 1 := by omega
      have h₃ : k ≠ d + 1 := by omega
      simp [hk, hz, h₁, h₂, h₃, mulX]
  · by_cases he : k = d + 1
    · subst k
      simp [Fin.last]
    · have h₁ : 1 ≤ k := by omega
      have h₂ : ¬ k - 1 < d + 1 := by omega
      simp [hk, he, h₁, h₂]

private theorem embed_zero : embed (0 : DenseMonicQuotient h) = 0 := by
  change AdjoinRoot.mk _ (vectorPolynomial (ofFn (h := h) fun _ => 0).coeffs) = 0
  simp only [coeffs_ofFn_fun, vectorPolynomial_zero, map_zero]

private theorem embed_add (a b : DenseMonicQuotient h) : embed (a + b) = embed a + embed b := by
  change AdjoinRoot.mk _ (vectorPolynomial (ofFn (h := h) fun i => a.coeffs i + b.coeffs i).coeffs) = _
  simp only [coeffs_ofFn_fun, vectorPolynomial_add, map_add]
  rfl

private theorem embed_constant (c : R) : embed (ofConstant c : DenseMonicQuotient h) = AdjoinRoot.of _ c := by
  rw [embed, vectorPolynomial_constant]
  rfl

private theorem embed_scale (c : R) (a : DenseMonicQuotient h) :
    embed (scale c a) = AdjoinRoot.of _ c * embed a := by
  simp only [embed, scale, coeffs_ofFn_fun, vectorPolynomial_scale, map_mul]
  rfl

private theorem embed_mulX (a : DenseMonicQuotient h) : embed (mulX a) = AdjoinRoot.root _ * embed a := by
  rw [embed, vectorPolynomial_mulX, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
  rfl

private theorem coefficientPolynomial_ofFn {n : ℕ} (a : Fin n → R) :
    polynomialOfCoefficients (List.ofFn a) = vectorPolynomial a := by
  induction n with
  | zero => simp [polynomialOfCoefficients, vectorPolynomial]
  | succ n ih =>
    rw [List.ofFn_succ, polynomialOfCoefficients, ih]
    simp only [vectorPolynomial, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem coefficientPolynomial_append_one (xs : List R) :
    polynomialOfCoefficients (xs ++ [1]) = polynomialOfCoefficients xs + X ^ xs.length := by
  induction xs with
  | nil => simp [polynomialOfCoefficients]
  | cons x xs ih =>
    rw [List.cons_append, polynomialOfCoefficients, ih, polynomialOfCoefficients, List.length_cons, pow_succ]
    ring

/-- The modulus is the coefficient vector followed by its implicit leading one. -/
theorem modulus_eq_coefficients (h : Fin (d + 1) → R) :
    modulus h = polynomialOfCoefficients (List.ofFn h ++ [1]) := by
  rw [coefficientPolynomial_append_one, coefficientPolynomial_ofFn, List.length_ofFn, modulus, add_comm]

private theorem embed_mulList (b : DenseMonicQuotient h) (xs : List R) :
    embed (mulList b xs) = AdjoinRoot.mk _ (polynomialOfCoefficients xs) * embed b := by
  induction xs with
  | nil => simp [mulList, polynomialOfCoefficients, embed_zero]
  | cons c cs ih =>
    rw [mulList, embed_add, embed_scale, embed_mulX, ih, polynomialOfCoefficients, map_add, map_mul, add_mul, mul_assoc]
    rfl

private theorem embed_mul (a b : DenseMonicQuotient h) : embed (a * b) = embed a * embed b := by
  change embed (mulList b (List.ofFn a.coeffs)) = _
  rw [embed_mulList, coefficientPolynomial_ofFn]
  rfl

private theorem embed_sub (a b : DenseMonicQuotient h) : embed (a - b) = embed a - embed b := by
  change AdjoinRoot.mk _ (vectorPolynomial (ofFn (h := h) fun i => a.coeffs i - b.coeffs i).coeffs) = _
  simp only [embed, coeffs_ofFn_fun, vectorPolynomial, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem embed_neg (a : DenseMonicQuotient h) : embed (-a) = -embed a := by
  have he : -a = 0 - a := by
    ext i
    change (ofFn (h := h) fun j => -a.coeffs j).coeffs i =
      (ofFn (h := h) fun j => (ofFn (h := h) fun _ => 0).coeffs j - a.coeffs j).coeffs i
    simp only [coeffs_ofFn, zero_sub]
  rw [he, embed_sub, embed_zero, zero_sub]

private theorem embed_nsmul (n : ℕ) (a : DenseMonicQuotient h) : embed (n • a) = n • embed a := by
  have he : n • a = scale (n : R) a := by
    ext i
    change (ofFn (h := h) fun j => n • a.coeffs j).coeffs i = (scale (n : R) a).coeffs i
    simp only [scale, coeffs_ofFn, nsmul_eq_mul]
  rw [he, embed_scale, map_natCast, nsmul_eq_mul]

private theorem embed_zsmul (n : ℤ) (a : DenseMonicQuotient h) : embed (n • a) = n • embed a := by
  have he : n • a = scale (n : R) a := by
    ext i
    change (ofFn (h := h) fun j => n • a.coeffs j).coeffs i = (scale (n : R) a).coeffs i
    simp only [scale, coeffs_ofFn, zsmul_eq_mul]
  rw [he, embed_scale, map_intCast, zsmul_eq_mul]

private theorem embed_one : embed (1 : DenseMonicQuotient h) = 1 := (embed_constant (h := h) 1).trans (map_one _)

private theorem embed_pow (a : DenseMonicQuotient h) (n : ℕ) : embed (a ^ n) = embed a ^ n := by
  induction n with
  | zero => exact embed_one.trans (pow_zero _).symm
  | succ n ih =>
    change embed (npowRec n a * a) = _
    rw [embed_mul, pow_succ]
    exact congrArg (· * embed a) ih

end

instance [Nontrivial R] : CommRing (DenseMonicQuotient h) :=
  (embed_injective (h := h)).commRing embed embed_zero embed_one embed_add embed_mul embed_neg embed_sub
    embed_nsmul embed_zsmul embed_pow (fun n => (embed_constant (h := h) (n : R)).trans (map_natCast _ _))
    (fun n => (embed_constant (h := h) (n : R)).trans (map_intCast _ _))

/-- The residue of the variable in the computable coefficient model. -/
def root : DenseMonicQuotient h := mulX 1

noncomputable def toAdjoinRoot [Nontrivial R] : DenseMonicQuotient h →+* AdjoinRoot (modulus h) where
  toFun := embed
  map_zero' := embed_zero
  map_one' := embed_one
  map_add' := embed_add
  map_mul' := embed_mul

@[simp] theorem toAdjoinRoot_root [Nontrivial R] : toAdjoinRoot (root (h := h)) = AdjoinRoot.root (modulus h) := by
  change embed (mulX 1 : DenseMonicQuotient h) = _
  rw [embed_mulX, embed_one, mul_one]

theorem root_mul_eq_mulX [Nontrivial R] (a : DenseMonicQuotient h) : root * a = mulX a := by
  apply embed_injective
  rw [embed_mul, embed_mulX]
  congr 1
  exact toAdjoinRoot_root (h := h)

/-- The constant coefficients inside the dense quotient. -/
def C [Nontrivial R] : R →+* DenseMonicQuotient h where
  toFun := ofConstant
  map_zero' := by
    apply embed_injective
    rw [embed_constant, embed_zero, map_zero]
  map_one' := rfl
  map_add' a b := by
    apply embed_injective
    rw [embed_add, embed_constant, embed_constant, embed_constant, map_add]
  map_mul' a b := by
    apply embed_injective
    rw [embed_mul, embed_constant, embed_constant, embed_constant, map_mul]

theorem C_mul_eq_scale [Nontrivial R] (c : R) (v : DenseMonicQuotient h) :
    C c * v = scale c v := by
  apply embed_injective
  rw [embed_mul, embed_scale]
  exact congrArg (· * embed v) (embed_constant c)

section CoefficientMap

variable {S : Type*} [CommRing S] {k : Fin (d + 1) → S}

/-- Apply a coefficient map to the reduced representative. -/
def mapVector (f : R →+* S) (a : DenseMonicQuotient h) : DenseMonicQuotient k :=
  ofFn fun i => f (a.coeffs i)

private theorem mapVector_add (f : R →+* S) (a b : DenseMonicQuotient h) :
    mapVector (k := k) f (a + b) = mapVector f a + mapVector f b := by
  apply ext
  intro i
  change (ofFn _).coeffs i = (ofFn _).coeffs i
  have addCoeffs (u v : DenseMonicQuotient h) :
      (u+v).coeffs i = u.coeffs i+v.coeffs i := coeffs_ofFn _ _
  simp [mapVector, addCoeffs]

private theorem mapVector_scale (f : R →+* S) (c : R) (a : DenseMonicQuotient h) :
    mapVector (k := k) f (scale c a) = scale (f c) (mapVector f a) := by
  ext i
  simp [mapVector, scale]

private theorem mapVector_mulX (f : R →+* S) (hf : ∀ i, f (h i) = k i) (a : DenseMonicQuotient h) :
    mapVector (k := k) f (mulX a) = mulX (mapVector f a) := by
  ext i
  by_cases hi : i = 0 <;> simp [mapVector, mulX, hi, hf]

private theorem mapVector_zero (f : R →+* S) :
    mapVector (k := k) f (0 : DenseMonicQuotient h) = 0 := by
  ext i
  change (ofFn (h := k) _).coeffs i = (ofFn (h := k) _).coeffs i
  simp [coeffs_ofFn, show (0 : DenseMonicQuotient h) = ofFn (fun _ => 0) from rfl]

private theorem mapVector_constant (f : R →+* S) (c : R) :
    mapVector (k := k) f (ofConstant (h := h) c) = ofConstant (f c) := by
  ext i
  by_cases hi : i = 0 <;> simp [mapVector, ofConstant, hi]

private theorem mapVector_mulList (f : R →+* S) (hf : ∀ i, f (h i) = k i)
    (a : DenseMonicQuotient h) (xs : List R) :
    mapVector (k := k) f (mulList a xs) = mulList (mapVector f a) (xs.map f) := by
  induction xs with
  | nil => exact mapVector_zero f
  | cons c cs ih => simp only [List.map_cons, mulList, mapVector_add, mapVector_scale, mapVector_mulX f hf, ih]

/-- The induced homomorphism for compatible monic relations. -/
def map [Nontrivial R] [Nontrivial S] (f : R →+* S) (hf : ∀ i, f (h i) = k i) :
    DenseMonicQuotient h →+* DenseMonicQuotient k where
  toFun := mapVector f
  map_zero' := mapVector_zero f
  map_one' := (mapVector_constant f 1).trans (congrArg ofConstant (map_one f))
  map_add' := mapVector_add f
  map_mul' a b := by
    change mapVector f (mulList b (List.ofFn a.coeffs)) = mulList _ (List.ofFn _)
    rw [mapVector_mulList f hf, List.map_ofFn, show (mapVector (k := k) f a).coeffs = f ∘ a.coeffs from coeffs_ofFn_fun _]

@[simp] theorem map_coeffs [Nontrivial R] [Nontrivial S] (f : R →+* S)
    (hf : ∀ i, f (h i) = k i) (a : DenseMonicQuotient h) (i : Fin (d+1)) :
    (map f hf a).coeffs i = f (a.coeffs i) := coeffs_ofFn _ _

theorem map_C [Nontrivial R] [Nontrivial S] (f : R →+* S)
    (hf : ∀ i, f (h i) = k i) (r : R) : map f hf (C r) = C (f r) := mapVector_constant f r

theorem map_root [Nontrivial R] [Nontrivial S] (f : R →+* S)
    (hf : ∀ i, f (h i) = k i) : map f hf root = root := by
  change mapVector f (mulX 1) = mulX 1
  rw [mapVector_mulX f hf,show mapVector (h := h) (k := k) f 1 = 1 from (map f hf).map_one]

end CoefficientMap

/-- Evaluation at a root equals evaluation of the reduced coefficient list. -/
theorem lift_toAdjoinRoot [Nontrivial R] {S : Type*} [CommRing S] (f : R →+* S)
    (v : S) (hv : (modulus h).eval₂ f v = 0) (a : DenseMonicQuotient h) :
    (AdjoinRoot.lift f v hv) (toAdjoinRoot a) =
      (polynomialOfCoefficients (List.ofFn a.coeffs)).eval₂ f v := by
  rw [coefficientPolynomial_ofFn]
  exact AdjoinRoot.lift_mk hv _

section Specialization

variable {S T : Type*} [CommRing S] [CommRing T] {k : Fin (d+1) → S}

theorem map_modulus (f : R →+* S) (hf : ∀ i, f (h i) = k i) :
    (modulus h).map f = modulus k := by
  rw [modulus_eq_coefficients, modulus_eq_coefficients, map_polynomialOfCoefficients]
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil, map_one]
  rw [show f ∘ h = k from funext hf]

noncomputable def specialize [Nontrivial R] (f : R →+* T) (a : T) (ha : (modulus h).eval₂ f a = 0) :
    DenseMonicQuotient h →+* T := (AdjoinRoot.lift f a ha).comp toAdjoinRoot

theorem specialize_C [Nontrivial R] (f : R →+* T) (a : T) (ha : (modulus h).eval₂ f a = 0) (v : R) :
    specialize f a ha (C v) = f v := by
  change (AdjoinRoot.lift f a ha) (embed (ofConstant v : DenseMonicQuotient h)) = f v
  rw [embed_constant, AdjoinRoot.lift_of]

theorem specialize_map [Nontrivial R] [Nontrivial S] (f : R →+* S) (hf : ∀ i, f (h i) = k i)
    (g : S →+* T) (a : T) (ha : (modulus k).eval₂ g a = 0)
    (hv : (modulus h).eval₂ (g.comp f) a = 0) (v : DenseMonicQuotient h) :
    specialize g a ha (map f hf v) = specialize (g.comp f) a hv v := by
  simp only [specialize, RingHom.comp_apply, lift_toAdjoinRoot]
  have hc : (map f hf v).coeffs = f ∘ v.coeffs := funext (map_coeffs f hf v)
  rw [hc, ← List.map_ofFn, ← map_polynomialOfCoefficients, Polynomial.eval₂_map]

end Specialization

theorem root_eq_constant_of_linear [Nontrivial R] (h : Fin 1 → R) :
    root (h := h) = C (-h 0) := by
  ext i
  fin_cases i
  change (mulX (ofConstant (h := h) 1)).coeffs 0 = (ofConstant (h := h) (-h 0)).coeffs 0
  simp [mulX, ofConstant, Fin.last]

/-- Horner multiplication by a reduced vector, exposed for bounds on each
intermediate monic reduction. -/
def multiplyCoefficients (b : DenseMonicQuotient h) (xs : List R) := mulList b xs

theorem multiplyCoefficients_nil (b : DenseMonicQuotient h) : multiplyCoefficients b [] = 0 := rfl

theorem multiplyCoefficients_cons (b : DenseMonicQuotient h) (v : R) (vs : List R) :
    multiplyCoefficients b (v::vs) = scale v b + mulX (multiplyCoefficients b vs) := rfl

theorem mul_eq_multiplyCoefficients (a b : DenseMonicQuotient h) :
    a*b = multiplyCoefficients b (List.ofFn a.coeffs) := rfl

theorem coeffs_add (a b : DenseMonicQuotient h) (i : Fin (d+1)) :
    (a+b).coeffs i = a.coeffs i+b.coeffs i := coeffs_ofFn _ _

theorem coeffs_neg (a : DenseMonicQuotient h) (i : Fin (d+1)) :
    (-a).coeffs i = -a.coeffs i := coeffs_ofFn _ _

theorem coeffs_zero (i : Fin (d+1)) : (0 : DenseMonicQuotient h).coeffs i = 0 := coeffs_ofFn _ _

/-- Synthetic division by the monic modulus, on ascending coefficient lists. -/
def divideCoefficients (h : Fin (d + 1) → R) : List R → DenseMonicQuotient h × List R
  | [] => (0, [])
  | a :: xs =>
    let (r, q) := divideCoefficients h xs
    (ofConstant a + mulX r, r.coeffs (Fin.last d) :: q)

/-- Check divisibility by a power by dividing once at each step. -/
def checkPower [DecidableEq R] (h : Fin (d + 1) → R) : ℕ → List R → Bool
  | 0, _ => true
  | k+1, xs =>
    let (r, q) := divideCoefficients h xs
    decide (r = 0) && checkPower h k q

private theorem division_eq (h : Fin (d + 1) → R) (xs : List R) :
    polynomialOfCoefficients xs = modulus h * polynomialOfCoefficients (divideCoefficients h xs).2 +
      vectorPolynomial (divideCoefficients h xs).1.coeffs := by
  induction xs with
  | nil =>
    simp only [divideCoefficients, polynomialOfCoefficients, mul_zero, zero_add]
    change 0 = vectorPolynomial (ofFn (h := h) fun _ => 0).coeffs
    rw [coeffs_ofFn_fun, vectorPolynomial_zero]
  | cons a xs ih =>
    obtain ⟨r, q, eq⟩ : ∃ r q, divideCoefficients h xs = (r, q) := ⟨_, _, rfl⟩
    rw [eq] at ih
    simp only [divideCoefficients, eq, polynomialOfCoefficients, Prod.fst, Prod.snd] at *
    rw [ih]
    change _ = _ + vectorPolynomial ((ofFn (h := h)
      fun i => (ofConstant (h := h) a).coeffs i + (mulX r).coeffs i).coeffs)
    rw [coeffs_ofFn_fun, vectorPolynomial_add, vectorPolynomial_constant, vectorPolynomial_mulX]
    ring

theorem power_dvd_of_check [DecidableEq R] (h : Fin (d + 1) → R) (k : ℕ) (xs : List R)
    (hc : checkPower h k xs = true) : modulus h ^ k ∣ polynomialOfCoefficients xs := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, q, eq⟩ : ∃ r q, divideCoefficients h xs = (r, q) := ⟨_, _, rfl⟩
    simp only [checkPower, eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨w, hw⟩ := ih q hc.2
    refine ⟨w, ?_⟩
    rw [division_eq h xs, eq]
    simp only [hc.1, hw, pow_succ', Prod.fst, Prod.snd]
    rw [show vectorPolynomial (0 : DenseMonicQuotient h).coeffs = 0 by
      change vectorPolynomial (ofFn (h := h) fun _ => 0).coeffs = 0
      rw [coeffs_ofFn_fun, vectorPolynomial_zero]]
    ring

end DenseMonicQuotient

end SaariVerification
