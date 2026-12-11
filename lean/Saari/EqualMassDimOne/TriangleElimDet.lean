import Saari.EqualMassDimThree.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Dimension one, item 3: weighted Sylvester determinants and a verified packed Bareiss engine

* `det_scale_eq`: row/column rescaling of a determinant (boundary factors leave a Sylvester matrix).
* `natDegree_det_le_of_weights`: weighted degree bound of a polynomial determinant.
* `det_eq_zero_of_common_root_of_weights`: common root + nonvanishing weights kill the rescaled
  Sylvester determinant (no quotient or cofactor is stored).
* `bareiss_sound`: fraction-free elimination on `List (List Int)` with checked exact divisions.
* `det_eq_listToPolyInt_of_check`: a determinant in `Int[X]` read off one packed integer determinant.
* `det_map_eq_of_checks`: kernel-checkable form, conclusion modulo `p`.
-/

namespace Saari.EqualMass.ElimDet
open Matrix Polynomial

/-- One fraction-free (Bareiss) elimination step. -/
theorem det_bareiss_step {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (B : Matrix (Fin n) (Fin n) R) (d : R)
    (h : ∀ i j, d * B i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) :
    A.det * (A 0 0) ^ n = A 0 0 * d ^ n * B.det := by
  set p := A 0 0 with hp
  let v : Fin (n + 1) → R := Fin.cons 1 (fun _ => p)
  let c : Fin (n + 1) → R := Fin.cons 0 (fun i => - A i.succ 0)
  let A1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => v i * A i j
  let A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => A1 i j + c i * A1 0 j
  have h1 : A1.det = p ^ n * A.det := by
    rw [Matrix.det_mul_column]
    simp [v, Fin.prod_univ_succ]
  have h2 : A2.det = A1.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun i j => rfl)
  have h3 : A2.det = p * (d ^ n * B.det) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin n, A2 i.succ 0 = 0 := by
      intro i; simp [A2, A1, v, c, hp]; ring
    have hs0 : (Fin.succAbove (0 : Fin (n + 1))) = Fin.succ := by
      funext i; simp
    have hsub : A2.submatrix Fin.succ Fin.succ = d • B := by
      ext i j
      simp [A2, A1, v, c, h i j, hp]; ring
    have h00 : A2 0 0 = p := by simp [A2, A1, v, c, hp]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, h00, hs0, hsub, Matrix.det_smul, Fintype.card_fin]
  rw [h2, h1] at h3
  linear_combination h3

/-- Row/column rescaling of a determinant (both sides, so negative weights are covered). -/
theorem det_scale_eq {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M M' : Matrix n n R) (L C L' C' : n → R)
    (h : ∀ a b, L a * M a b * C b = L' a * M' a b * C' b) :
    (∏ a, L a) * (∏ b, C b) * M.det = (∏ a, L' a) * (∏ b, C' b) * M'.det := by
  have e : Matrix.diagonal L * M * Matrix.diagonal C = Matrix.diagonal L' * M' * Matrix.diagonal C' := by
    ext a b
    simp [Matrix.mul_apply, Matrix.diagonal_apply, h a b]
  have := congrArg Matrix.det e
  simp only [Matrix.det_mul, Matrix.det_diagonal] at this
  linear_combination this

/-- Weighted degree bound for the determinant of a polynomial matrix. -/
theorem natDegree_det_le_of_weights {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) (ρ γ : n → ℤ)
    (h : ∀ a b, M a b = 0 ∨ ((M a b).natDegree : ℤ) ≤ ρ a + γ b) (N : ℕ)
    (hN : ∑ a, ρ a + ∑ b, γ b ≤ N) : M.det.natDegree ≤ N := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  by_cases hz : ∃ a, M (σ a) a = 0
  · obtain ⟨a, ha⟩ := hz
    have : (∏ i, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) ha
    rw [this]; simp
  · push Not at hz
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have : ((∑ a, (M (σ a) a).natDegree : ℕ) : ℤ) ≤ N := by
      push_cast
      calc ∑ a, ((M (σ a) a).natDegree : ℤ) ≤ ∑ a, (ρ (σ a) + γ a) :=
            Finset.sum_le_sum (fun a _ => (h (σ a) a).resolve_left (hz a))
        _ = ∑ a, ρ a + ∑ b, γ b := by
            rw [Finset.sum_add_distrib, Equiv.sum_comp σ ρ]
        _ ≤ N := hN
    exact_mod_cast this

/-- **Weighted Sylvester link.** If the Sylvester matrix of `f, g` is a row/column rescaling of
`M'` (`L a * S a b * C b = L' a * M' a b * C' b`), the weights `L', C'` do not vanish under
`φ : R →+* K`, and `f, g` have a common root after `φ`, then `φ (det M') = 0`. -/
theorem det_eq_zero_of_common_root_of_weights {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    (f g : R[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : m ≠ 0 ∨ n ≠ 0)
    (M' : Matrix (Fin (m + n)) (Fin (m + n)) R) (L C L' C' : Fin (m + n) → R)
    (hw : ∀ a b, L a * Polynomial.sylvester f g m n a b * C b = L' a * M' a b * C' b)
    (hL : ∀ a, φ (L' a) ≠ 0) (hC : ∀ b, φ (C' b) ≠ 0)
    (x : K) (hfx : (f.map φ).eval x = 0) (hgx : (g.map φ).eval x = 0) : φ M'.det = 0 := by
  have hres : φ (Polynomial.resultant f g m n) = 0 := by
    obtain ⟨p, q, -, -, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (f.map φ) (g.map φ)
      (le_trans Polynomial.natDegree_map_le hf) (le_trans Polynomial.natDegree_map_le hg) hm
    have h' := congrArg (Polynomial.eval x) h
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hfx, hgx, zero_mul,
      add_zero] at h'
    rw [Polynomial.resultant_map_map] at h'
    exact h'.symm
  have hs := det_scale_eq (Polynomial.sylvester f g m n) M' L C L' C' hw
  have hs' := congrArg φ hs
  rw [show (Polynomial.sylvester f g m n).det = Polynomial.resultant f g m n from rfl] at hs'
  simp only [map_mul, hres, mul_zero, map_prod] at hs'
  have h1 : ∏ a, φ (L' a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hL a
  have h2 : ∏ b, φ (C' b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hC b
  exact (mul_eq_zero.mp hs'.symm).resolve_left (mul_ne_zero h1 h2)

/-! ## Verified fraction-free elimination on integer lists -/

/-- The `n × n` integer matrix read from a list of rows (missing entries are `0`). -/
def toMat (n : ℕ) (L : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0

/-- New row `(p * x - h * y) / d`, truncated to the length of the first list. -/
def rowStep (p h d : ℤ) : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => ((p * x - h * ys.headD 0) / d) :: rowStep p h d xs ys.tail

/-- Exactness check `d * q = p * x - h * y` entrywise (equal lengths required). -/
def rowOk (p h d : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | x :: xs, y :: ys, q :: qs => (d * q == p * x - h * y) && rowOk p h d xs ys qs
  | [], [], [] => true
  | _, _, _ => false

lemma rowOk_getD (p h d : ℤ) : ∀ (xs ys qs : List ℤ), rowOk p h d xs ys qs = true →
    ∀ j, d * qs.getD j 0 = p * xs.getD j 0 - h * ys.getD j 0
  | [], [], [], _, j => by simp
  | x :: xs, y :: ys, q :: qs, hk, j => by
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq] at hk
    cases j with
    | zero => simpa using hk.1
    | succ j => simpa using rowOk_getD p h d xs ys qs hk.2 j
  | [], [], _ :: _, hk, _ => by simp [rowOk] at hk
  | [], _ :: _, _, hk, _ => by simp [rowOk] at hk
  | _ :: _, [], _, hk, _ => by simp [rowOk] at hk
  | _ :: _, _ :: _, [], hk, _ => by simp [rowOk] at hk

def stepRow (p d : ℤ) (r0 : List ℤ) : List ℤ → List ℤ
  | [] => []
  | h :: t => rowStep p h d t r0

def stepOk (p d : ℤ) (r0 : List ℤ) : List ℤ → List ℤ → Bool
  | h :: t, q => rowOk p h d t r0 q
  | [], _ => false

def allOk (p d : ℤ) (r0 : List ℤ) : List (List ℤ) → List (List ℤ) → Bool
  | r :: rs, q :: qs => stepOk p d r0 r q && allOk p d r0 rs qs
  | [], [] => true
  | _, _ => false

lemma allOk_spec (p d : ℤ) (r0 : List ℤ) : ∀ (rest B : List (List ℤ)), allOk p d r0 rest B = true →
    B.length = rest.length ∧ ∀ i, i < rest.length → ∀ j,
      d * (B.getD i []).getD j 0 =
        p * (rest.getD i []).getD (j + 1) 0 - (rest.getD i []).getD 0 0 * r0.getD j 0
  | [], [], _ => ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | r :: rs, q :: qs, hk => by
    simp only [allOk, Bool.and_eq_true] at hk
    obtain ⟨hlen, hrec⟩ := allOk_spec p d r0 rs qs hk.2
    refine ⟨by simp [hlen], fun i hi j => ?_⟩
    cases i with
    | zero =>
      cases r with
      | nil => simp [stepOk] at hk
      | cons h t => simpa using rowOk_getD p h d t r0 q hk.1 j
    | succ i => simpa using hrec i (by simpa using hi) j
  | [], _ :: _, hk => by simp [allOk] at hk
  | _ :: _, [], hk => by simp [allOk] at hk

/-- Fraction-free (Bareiss) elimination with fuel; every division is checked to be exact. -/
def bareiss : ℕ → ℤ → List (List ℤ) → Option ℤ
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, _, [] :: _ => none
  | f + 1, d, (p :: r0) :: rest =>
    match rest with
    | [] => some p
    | r1 :: rs =>
      if p = 0 then none else
      if allOk p d r0 (r1 :: rs) ((r1 :: rs).map (stepRow p d r0)) then
        bareiss f p ((r1 :: rs).map (stepRow p d r0)) else none

theorem bareiss_sound : ∀ (f : ℕ) (d : ℤ) (L : List (List ℤ)) (x : ℤ), bareiss f d L = some x →
    d ^ (L.length - 1) * x = (toMat L.length L).det
  | 0, _, _, _, h => by simp [bareiss] at h
  | _ + 1, _, [], _, h => by simp [bareiss] at h
  | _ + 1, _, [] :: _, _, h => by simp [bareiss] at h
  | f + 1, d, (p :: r0) :: rest, x, h => by
    cases rest with
    | nil =>
      simp only [bareiss, Option.some.injEq] at h
      subst h
      simp [toMat, Matrix.det_unique]
    | cons r1 rs =>
      simp only [bareiss] at h
      split_ifs at h with hp hok
      set rest := r1 :: rs with hrest
      set B := rest.map (stepRow p d r0) with hB
      obtain ⟨hlen, hspec⟩ := allOk_spec p d r0 rest B hok
      have ih := bareiss_sound f p B x h
      have hn : rest.length = rs.length + 1 := by simp [hrest]
      have hstep := det_bareiss_step (toMat (rest.length + 1) ((p :: r0) :: rest))
        (toMat rest.length B) d (by
          intro i j
          have := hspec i i.2 j
          simpa [toMat] using this)
      have h00 : toMat (rest.length + 1) ((p :: r0) :: rest) 0 0 = p := by simp [toMat]
      rw [h00] at hstep
      rw [hlen] at ih
      rw [← ih] at hstep
      have hpn : p ^ rest.length ≠ 0 := pow_ne_zero _ hp
      have hpp : p ^ rest.length = p * p ^ (rest.length - 1) := by
        rw [hn]; simp [pow_succ, mul_comm]
      show d ^ rest.length * x = (toMat (rest.length + 1) ((p :: r0) :: rest)).det
      apply mul_right_cancel₀ hpn
      rw [hstep, hpp]; ring

/-! ## Coefficient domination and the packed determinant -/

/-- `g` has nonnegative coefficients dominating those of `f`. -/
def Dom (f g : ℤ[X]) : Prop := ∀ i, |f.coeff i| ≤ g.coeff i

lemma Dom.nonneg {f g : ℤ[X]} (h : Dom f g) (i : ℕ) : 0 ≤ g.coeff i := (abs_nonneg _).trans (h i)

lemma dom_zero : Dom 0 0 := fun i => by simp

lemma dom_one : Dom 1 1 := fun i => by
  rw [Polynomial.coeff_one]; split_ifs <;> simp

lemma Dom.add {f g f' g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f + f') (g + g') := fun i => by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

lemma Dom.neg {f g : ℤ[X]} (h : Dom f g) : Dom (-f) g := fun i => by
  rw [Polynomial.coeff_neg, abs_neg]; exact h i

lemma Dom.mul {f g f' g' : ℤ[X]} (h : Dom f g) (h' : Dom f' g') : Dom (f * f') (g * g') := fun i => by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) (h.nonneg _)

lemma dom_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X]) (h : ∀ i ∈ s, Dom (f i) (g i)) :
    Dom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dom_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma dom_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ[X]) (h : ∀ i ∈ s, Dom (f i) (g i)) :
    Dom (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dom_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Dom.abs_coeff_le_eval_one {f g : ℤ[X]} (h : Dom f g) (i : ℕ) : |f.coeff i| ≤ g.eval 1 := by
  refine (h i).trans ?_
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hi : i ≤ g.natDegree
  · exact Finset.single_le_sum (f := fun k => g.coeff k) (fun k _ => h.nonneg k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    exact Finset.sum_nonneg fun k _ => h.nonneg k

lemma dom_listToPolyInt_self : ∀ (l : List ℤ), (l.all fun c => decide (0 ≤ c)) = true →
    Dom (listToPolyInt l) (listToPolyInt l)
  | [], _ => by simpa [listToPolyInt] using dom_zero
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := dom_listToPolyInt_self cs h.2
    intro i
    simp only [listToPolyInt]
    cases i with
    | zero => simp [abs_of_nonneg h.1]
    | succ i =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add]
      exact ih i

theorem dom_det {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℤ[X]) (h : ∀ a b, Dom (M a b) (G a b)) :
    Dom M.det (∑ σ : Equiv.Perm (Fin n), ∏ a, G (σ a) a) := by
  rw [Matrix.det_apply]
  refine dom_sum _ _ _ fun σ _ => ?_
  have hp : Dom (∏ a, M (σ a) a) (∏ a, G (σ a) a) := dom_prod _ _ _ fun a _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg

lemma perm_sum_le {n : ℕ} (E : Matrix (Fin n) (Fin n) ℤ) (hE : ∀ a b, 0 ≤ E a b) :
    ∑ σ : Equiv.Perm (Fin n), ∏ a, E (σ a) a ≤ ∏ a, ∑ b, E b a := by
  classical
  rw [Finset.prod_univ_sum]
  have himg : ∑ σ : Equiv.Perm (Fin n), ∏ a, E (σ a) a =
      ∑ φ ∈ (Finset.univ.image fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)),
        ∏ a, E (φ a) a := by
    rw [Finset.sum_image]
    intro σ _ τ _ hst
    exact DFunLike.coe_injective hst
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun φ _ => by simp)
    (fun φ _ _ => Finset.prod_nonneg fun a _ => hE _ _)

/-- Coefficient bound for a determinant over `ℤ[X]` from column sums of `eval 1` of dominating
entries. -/
theorem polyCoeffBound_det {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℤ[X])
    (h : ∀ a b, Dom (M a b) (G a b)) (Mb : ℤ) (hMb : ∏ a, ∑ b, (G b a).eval 1 ≤ Mb) :
    PolyCoeffBound Mb M.det := by
  intro i
  refine ((dom_det M G h).abs_coeff_le_eval_one i).trans (le_trans ?_ hMb)
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_prod]
  exact perm_sum_le (Matrix.of fun a b => (G a b).eval 1) fun a b => by
    have := (h a b).abs_coeff_le_eval_one 0
    exact (abs_nonneg _).trans this

/-- **Packed determinant.** If the entries of `M` evaluate at `B` to the integer matrix `L`, the
checked elimination of `L` returns `V`, the digit list `l` evaluates to `V`, and the coefficient
bounds leave room in the base `B`, then `det M = listToPolyInt l`. -/
theorem det_eq_listToPolyInt_of_check {n : ℕ} (M G : Matrix (Fin n) (Fin n) ℤ[X])
    (L : List (List ℤ)) (B Mb V : ℤ) (l : List ℤ)
    (hlen : L.length = n)
    (hL : ∀ i j, (M i j).eval B = (L.getD i.1 []).getD j.1 0)
    (hdom : ∀ a b, Dom (M a b) (G a b)) (hMb : ∏ a, ∑ b, (G b a).eval 1 ≤ Mb)
    (hdet : bareiss n 1 L = some V)
    (hl : evalListInt B l = V) (hlb : (l.all fun c => decide (|c| ≤ Mb)) = true)
    (hB : 2 * (Mb + Mb) < B) : M.det = listToPolyInt l := by
  subst hlen
  have hbd := polyCoeffBound_det M G hdom Mb hMb
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hbd 0)
  refine polyInt_eq_of_kronecker hMb0 hMb0 hB hbd (polyCoeffBound_listToPolyInt hMb0 l hlb) ?_
  rw [eval_listToPolyInt, hl]
  have h1 := bareiss_sound L.length 1 L V hdet
  rw [one_pow, one_mul] at h1
  rw [h1]
  have h2 := RingHom.map_det (Polynomial.evalRingHom B) M
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2]
  congr 1
  ext i j
  simp [toMat, hL i j]

/-! ## Kernel-checkable form -/

/-- Polynomial matrix from ascending digit lists. -/
noncomputable def polyMat (n : ℕ) (D : List (List (List ℤ))) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => listToPolyInt ((D.getD i.1 []).getD j.1 [])

/-- Balanced base-`B` digits (no correctness proof needed: the result is re-evaluated). -/
def balDigits (B : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | L + 1, V =>
    (if 2 * (V % B) < B then V % B else V % B - B) ::
      balDigits B L ((V - (if 2 * (V % B) < B then V % B else V % B - B)) / B)

/-- Digitwise congruence modulo `p`. -/
def digitsModEq (p : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | a :: as, b :: bs => decide ((a - b) % p = 0) && digitsModEq p as bs
  | _, _ => false

lemma map_listToPolyInt_of_digitsModEq (p : ℕ) : ∀ (l l' : List ℤ), digitsModEq p l l' = true →
    (listToPolyInt l).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt l').map (Int.castRingHom (ZMod p))
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [digitsModEq, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := map_listToPolyInt_of_digitsModEq p as bs h.2
    have hab : ((a : ℤ) : ZMod p) = (b : ZMod p) := by
      have hd : ((p : ℤ)) ∣ a - b := Int.dvd_of_emod_eq_zero h.1
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mpr hd
      rw [Int.cast_sub, sub_eq_zero] at this
      exact this
    simp only [listToPolyInt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, ih, Int.coe_castRingHom, hab]
  | [], _ :: _, h => by simp [digitsModEq] at h
  | _ :: _, [], h => by simp [digitsModEq] at h

lemma all_getD {α : Type*} (P : α → Bool) (d : α) (hd : P d = true) :
    ∀ (l : List α), l.all P = true → ∀ i, P (l.getD i d) = true
  | [], _, i => by simpa using hd
  | a :: as, h, i => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using all_getD P d hd as h.2 i

lemma getD_map_default {α β : Type*} (f : α → β) (d : α) :
    ∀ (l : List α) (i : ℕ), (l.map f).getD i (f d) = f (l.getD i d)
  | [], i => by simp
  | a :: as, i => by
    cases i with
    | zero => simp
    | succ i => simp

lemma getD_map_map (g : List ℤ → ℤ) (hg : g [] = 0) (D : List (List (List ℤ))) (i j : ℕ) :
    ((D.map fun r => r.map g).getD i []).getD j 0 = g ((D.getD i []).getD j []) := by
  have h1 := getD_map_default (fun r : List (List ℤ) => r.map g) [] D i
  simp only [List.map_nil] at h1
  rw [h1]
  have h2 := getD_map_default g [] (D.getD i []) j
  rw [hg] at h2
  exact h2

/-- **Kernel-checkable packed determinant modulo `p`.** Every hypothesis is closed and decidable. -/
theorem det_map_eq_of_checks {n : ℕ} (p : ℕ) (D : List (List (List ℤ))) (B Mb V : ℤ) (Ld : ℕ)
    (e : List ℤ) (hlen : D.length = n)
    (hnn : (D.all fun r => r.all fun c => c.all fun x => decide (0 ≤ x)) = true)
    (hMb : ∏ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      evalListInt 1 ((D.getD b []).getD a []) ≤ Mb)
    (hdet : bareiss n 1 (D.map fun r => r.map (evalListInt B)) = some V)
    (hl : evalListInt B (balDigits B Ld V) = V)
    (hlb : ((balDigits B Ld V).all fun c => decide (|c| ≤ Mb)) = true)
    (hB : 2 * (Mb + Mb) < B)
    (hmod : digitsModEq p (balDigits B Ld V) e = true) :
    ((polyMat n D).det).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt e).map (Int.castRingHom (ZMod p)) := by
  have hentry : ∀ i j, ((D.getD i []).getD j []).all (fun x => decide (0 ≤ x)) = true := by
    intro i j
    have h1 := all_getD (fun r : List (List ℤ) => r.all fun c => c.all fun x => decide (0 ≤ x)) []
      (by simp) D hnn i
    exact all_getD (fun c : List ℤ => c.all fun x => decide (0 ≤ x)) [] (by simp) _ h1 j
  have hdet' := det_eq_listToPolyInt_of_check (polyMat n D) (polyMat n D)
    (D.map fun r => r.map (evalListInt B)) B Mb V (balDigits B Ld V)
    (by simpa using hlen)
    (fun i j => by
      rw [getD_map_map (evalListInt B) rfl]
      simp [polyMat, eval_listToPolyInt])
    (fun a b => dom_listToPolyInt_self _ (hentry a.1 b.1))
    (by
      have h1 : ∀ a : Fin n, ∑ b : Fin n, ((polyMat n D) b a).eval 1 =
          ∑ b ∈ Finset.range n, evalListInt 1 ((D.getD b []).getD a.1 []) := by
        intro a
        rw [← Fin.sum_univ_eq_sum_range (fun b => evalListInt 1 ((D.getD b []).getD a.1 [])) n]
        simp [polyMat, eval_listToPolyInt]
      simp only [h1]
      rw [Fin.prod_univ_eq_prod_range
        (fun a => ∑ b ∈ Finset.range n, evalListInt 1 ((D.getD b []).getD a [])) n]
      exact hMb)
    hdet hl hlb hB
  rw [hdet']
  exact map_listToPolyInt_of_digitsModEq p _ _ hmod

end Saari.EqualMass.ElimDet
