import Saari.EqualMassDimOne.TriangleElimExpr
import Saari.EqualMassDimOne.TriangleElimDet

/-!
# Equal-Mass, dimension one: resultant formulas and weighted Sylvester matrices

* `resG2`, `resG4`: division-free resultant formulas of a quadratic with a quadratic / quartic,
  with the cofactor identities showing that they vanish at a common root.
* `wmat`: the Sylvester matrix of two polynomials whose coefficients are monomials in boundary
  factors times stripped coefficients, with row and column weights divided out.  Its determinant
  vanishes at a common root when the boundary factors do not vanish (`wmat_det_eq_zero`) and has
  degree bounded by degree weights (`natDegree_wmat_det_le`).
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet

/-! ## Resultant formulas -/

/-- Resultant of `a w² + b w + c` and `b0 + b1 w + b2 w²` (generic formula). -/
def resG2 {A : Type*} [Add A] [Sub A] [Mul A] (two a b c b0 b1 b2 : A) : A :=
  let P2 := b * b - two * (a * c)
  b0 * (a * a * b0 - a * b * b1 + P2 * b2) + b1 * (c * (a * b1 - b * b2)) + b2 * (c * c * b2)

/-- Resultant of `a w² + b w + c` and `b0 + ⋯ + b4 w⁴` (generic formula). -/
def resG4 {A : Type*} [Add A] [Sub A] [Mul A] (two a b c b0 b1 b2 b3 b4 : A) : A :=
  let ac := a * c
  let P2 := b * b - two * ac
  let Q3 := b * (P2 - ac)
  let P4 := b * Q3 - ac * P2
  let a2 := a * a
  let a3 := a2 * a
  let c2 := c * c
  b0 * (a2 * a2 * b0 - a3 * b * b1 + a2 * P2 * b2 - a * Q3 * b3 + P4 * b4)
    + b1 * (c * (a3 * b1 - a2 * b * b2 + a * P2 * b3 - Q3 * b4))
    + b2 * (c2 * (a2 * b2 - a * b * b3 + P2 * b4))
    + b3 * (c2 * c * (a * b3 - b * b4))
    + b4 * (c2 * c2 * b4)

theorem resG2_eq_zero {K : Type*} [CommRing K] (a b c b0 b1 b2 w : K)
    (hf : a * w ^ 2 + b * w + c = 0) (hg : b0 + b1 * w + b2 * w ^ 2 = 0) :
    resG2 2 a b c b0 b1 b2 = 0 := by
  simp only [resG2]
  linear_combination (-a*b0*b2 + a*b1^2 + a*b1*b2*w - b*b1*b2 - b*b2^2*w + b2^2*c) * hf +
    (a^2*b0 - a^2*b1*w - a*b*b1 + a*b*b2*w - a*b2*c + b^2*b2) * hg

theorem resG4_eq_zero {K : Type*} [CommRing K] (a b c b0 b1 b2 b3 b4 w : K)
    (hf : a * w ^ 2 + b * w + c = 0)
    (hg : b0 + b1 * w + b2 * w ^ 2 + b3 * w ^ 3 + b4 * w ^ 4 = 0) :
    resG4 2 a b c b0 b1 b2 b3 b4 = 0 := by
  simp only [resG4]
  linear_combination (-a^3*b0*b2 - a^3*b0*b3*w - a^3*b0*b4*w^2 + a^3*b1^2 + a^3*b1*b2*w + a^3*b1*b3*w^2 + a^3*b1*b4*w^3 + a^2*b*b0*b3 + a^2*b*b0*b4*w - a^2*b*b1*b2 - a^2*b*b2^2*w - a^2*b*b2*b3*w^2 - a^2*b*b2*b4*w^3 + a^2*b0*b4*c - 2*a^2*b1*b3*c - a^2*b1*b4*c*w + a^2*b2^2*c + a^2*b2*b4*c*w^2 - a^2*b3^2*c*w^2 - a^2*b3*b4*c*w^3 - a*b^2*b0*b4 + a*b^2*b1*b3 + a*b^2*b2*b3*w + a*b^2*b3^2*w^2 + a*b^2*b3*b4*w^3 + 3*a*b*b1*b4*c - a*b*b2*b3*c + 2*a*b*b2*b4*c*w - a*b*b3^2*c*w + a*b*b3*b4*c*w^2 + 2*a*b*b4^2*c*w^3 - 2*a*b2*b4*c^2 + a*b3^2*c^2 - a*b4^2*c^2*w^2 - b^3*b1*b4 - b^3*b2*b4*w - b^3*b3*b4*w^2 - b^3*b4^2*w^3 + b^2*b2*b4*c + b^2*b3*b4*c*w + b^2*b4^2*c*w^2 - b*b3*b4*c^2 - b*b4^2*c^2*w + b4^2*c^3) * hf +
    (a^4*b0 - a^4*b1*w - a^3*b*b1 + a^3*b*b2*w - a^3*b2*c + a^3*b3*c*w + a^2*b^2*b2 - a^2*b^2*b3*w + 2*a^2*b*b3*c - 2*a^2*b*b4*c*w + a^2*b4*c^2 - a*b^3*b3 + a*b^3*b4*w - 3*a*b^2*b4*c + b^4*b4) * hg

/-! ## Finite loops -/

/-- `f 0 && ⋯ && f (N-1)`. -/
def allC (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | N + 1 => allC f N && f N

lemma allC_spec {f : ℕ → Bool} : ∀ {N : ℕ}, allC f N = true → ∀ i < N, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N + 1, h, i, hi => by
    simp only [allC, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact allC_spec h.1 i h'
    · exact h.2

/-- `f 0 + ⋯ + f (N-1)`. -/
def sumC {A : Type*} [AddMonoid A] (f : ℕ → A) : ℕ → A
  | 0 => 0
  | N + 1 => sumC f N + f N

lemma sumC_eq {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∀ N, sumC f N = ∑ i ∈ Finset.range N, f i
  | 0 => by simp [sumC]
  | N + 1 => by rw [sumC, sumC_eq f N, Finset.sum_range_succ]

section Mon
variable {R : Type*} [CommRing R]

/-- `∏_{i<N} s i ^ e i`. -/
def monC (s : ℕ → R) (e : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | N + 1 => monC s e N * s N ^ e N

lemma monC_add (s : ℕ → R) (e e' : ℕ → ℕ) :
    ∀ N, monC s (fun i => e i + e' i) N = monC s e N * monC s e' N
  | 0 => by simp [monC]
  | N + 1 => by simp only [monC, monC_add s e e' N, pow_add]; ring

lemma monC_congr (s : ℕ → R) {e e' : ℕ → ℕ} :
    ∀ N, (∀ i < N, e i = e' i) → monC s e N = monC s e' N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [monC, monC_congr s N (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

lemma monC_congr_left {s s' : ℕ → R} (e : ℕ → ℕ) :
    ∀ N, (∀ i < N, s i = s' i) → monC s e N = monC s' e N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [monC, monC_congr_left e N (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h N (Nat.lt_succ_self N)]

lemma map_monC {S : Type*} [CommRing S] (φ : R →+* S) (s : ℕ → R) (e : ℕ → ℕ) :
    ∀ N, φ (monC s e N) = monC (fun i => φ (s i)) e N
  | 0 => by simp [monC]
  | N + 1 => by simp only [monC, map_mul, map_pow, map_monC φ s e N]

lemma monC_ne_zero [NoZeroDivisors R] [Nontrivial R] (s : ℕ → R) (e : ℕ → ℕ) :
    ∀ N, (∀ i < N, s i ≠ 0) → monC s e N ≠ 0
  | 0, _ => by simp [monC]
  | N + 1, h => by
    simp only [monC]
    exact mul_ne_zero (monC_ne_zero s e N fun i hi => h i (Nat.lt_succ_of_lt hi))
      (pow_ne_zero _ (h N (Nat.lt_succ_self N)))

lemma natDegree_monC_le (s : ℕ → R[X]) (e d : ℕ → ℕ) :
    ∀ N, (∀ i < N, (s i).natDegree ≤ d i) →
      (monC s e N).natDegree ≤ sumC (fun i => e i * d i) N
  | 0, _ => by simp [monC, sumC]
  | N + 1, h => by
    simp only [monC, sumC]
    refine natDegree_mul_le.trans (add_le_add
      (natDegree_monC_le s e d N fun i hi => h i (Nat.lt_succ_of_lt hi)) ?_)
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (h N (Nat.lt_succ_self N)))

/-! ## Polynomials from coefficient lists -/

/-- Polynomial with ascending coefficient list. -/
noncomputable def lpoly : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * lpoly cs

lemma coeff_lpoly : ∀ (cs : List R) (k : ℕ), (lpoly cs).coeff k = cs.getD k 0
  | [], k => by simp [lpoly]
  | c :: cs, 0 => by simp [lpoly]
  | c :: cs, k + 1 => by
    rw [lpoly, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, coeff_lpoly cs k]
    simp

lemma natDegree_lpoly_le (cs : List R) (m : ℕ) (h : cs.length ≤ m + 1) :
    (lpoly cs).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_lpoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma eval_lpoly (x : R) : ∀ cs : List R, (lpoly cs).eval x = lev x cs
  | [] => by simp [lpoly, lev]
  | c :: cs => by simp [lpoly, lev, eval_lpoly x cs]

/-! ## Sylvester entries -/

/-- Position `(a, b)` of the Sylvester matrix: `some (true, k)` is the coefficient `k` of `g`,
`some (false, k)` the coefficient `k` of `f`, `none` a structural zero. -/
def sidx (m n a b : ℕ) : Option (Bool × ℕ) :=
  if b < m then (if b ≤ a ∧ a ≤ b + n then some (true, a - b) else none)
  else (if b - m ≤ a ∧ a ≤ b then some (false, a - (b - m)) else none)

lemma sidx_true {m n a b k : ℕ} (h : sidx m n a b = some (true, k)) : k ≤ n := by
  unfold sidx at h
  split_ifs at h <;> simp at h
  omega

lemma sidx_false {m n a b k : ℕ} (h : sidx m n a b = some (false, k)) : k ≤ m := by
  unfold sidx at h
  split_ifs at h <;> simp at h
  omega

lemma sylvester_eq (f g : R[X]) (m n : ℕ) (a b : Fin (m + n)) :
    sylvester f g m n a b = match sidx m n a b with
      | none => 0
      | some (true, k) => g.coeff k
      | some (false, k) => f.coeff k := by
  induction b using Fin.addCases with
  | left j =>
    have hj : sidx m n a (Fin.castAdd n j) =
        if (j : ℕ) ≤ a ∧ (a : ℕ) ≤ j + n then some (true, (a : ℕ) - j) else none := by
      simp [sidx]
    rw [hj]
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    split_ifs <;> rfl
  | right j =>
    have hj : sidx m n a (Fin.natAdd m j) =
        if (j : ℕ) ≤ a ∧ (a : ℕ) ≤ j + m then some (false, (a : ℕ) - j) else none := by
      simp [sidx, add_comm]
    rw [hj]
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    split_ifs <;> rfl

end Mon

/-! ## Weighted Sylvester matrices -/

/-- Exponent tables: `vf k i`, `vg k i` are the exponents of the boundary factor `i` in the
coefficient `k` of `f`, `g`; `r a i` are row weights and `cn b i` negated column weights. -/
structure WT where
  m : ℕ
  n : ℕ
  N : ℕ
  vf : ℕ → ℕ → ℕ
  vg : ℕ → ℕ → ℕ
  r : ℕ → ℕ → ℕ
  cn : ℕ → ℕ → ℕ

namespace WT

/-- Exponents of the coefficient `k`. -/
def v (W : WT) (isg : Bool) (k : ℕ) : ℕ → ℕ := bif isg then W.vg k else W.vf k

/-- Residual exponents of the entry `(a, b)`. -/
def sl (W : WT) (isg : Bool) (k a b : ℕ) : ℕ → ℕ := fun i => W.v isg k i + W.cn b i - W.r a i

/-- The weights are admissible: all residual exponents are nonnegative. -/
def ok (W : WT) : Bool :=
  allC (fun a => allC (fun b =>
    match sidx W.m W.n a b with
    | none => true
    | some (isg, k) => allC (fun i => decide (W.r a i ≤ W.v isg k i + W.cn b i)) W.N)
    (W.m + W.n)) (W.m + W.n)

/-- The degree weights dominate the entry degrees. -/
def degOK (W : WT) (dAf dAg dS : ℕ → ℕ) (ρ γ : ℕ → ℤ) : Bool :=
  allC (fun a => allC (fun b =>
    match sidx W.m W.n a b with
    | none => true
    | some (isg, k) => decide ((((bif isg then dAg k else dAf k) +
        sumC (fun i => W.sl isg k a b i * dS i) W.N : ℕ) : ℤ) ≤ ρ a + γ b))
    (W.m + W.n)) (W.m + W.n)

end WT

section WMat
variable {R : Type*} [CommRing R]

/-- The weighted Sylvester matrix. -/
def wmat (W : WT) (Af Ag s : ℕ → R) : Matrix (Fin (W.m + W.n)) (Fin (W.m + W.n)) R :=
  Matrix.of fun a b => match sidx W.m W.n a b with
    | none => 0
    | some (isg, k) => (bif isg then Ag k else Af k) * monC s (W.sl isg k a b) W.N

lemma map_wmat {S : Type*} [CommRing S] (φ : R →+* S) (W : WT) (Af Ag s : ℕ → R) :
    (wmat W Af Ag s).map φ = wmat W (fun k => φ (Af k)) (fun k => φ (Ag k)) (fun i => φ (s i)) := by
  ext a b
  simp only [wmat, Matrix.map_apply, Matrix.of_apply]
  cases h : sidx W.m W.n a b with
  | none => simp
  | some x =>
    obtain ⟨isg, k⟩ := x
    cases isg <;> simp [map_monC]

lemma map_det_wmat {S : Type*} [CommRing S] (φ : R →+* S) (W : WT) (Af Ag s : ℕ → R) :
    φ (wmat W Af Ag s).det =
      (wmat W (fun k => φ (Af k)) (fun k => φ (Ag k)) (fun i => φ (s i))).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_wmat]

/-- **Degree bound** for the determinant of a weighted Sylvester matrix over `R[X]`. -/
theorem natDegree_wmat_det_le (W : WT) (Af Ag s : ℕ → R[X]) (dAf dAg dS : ℕ → ℕ) (ρ γ : ℕ → ℤ)
    (Nb : ℕ) (hAf : ∀ k ≤ W.m, (Af k).natDegree ≤ dAf k)
    (hAg : ∀ k ≤ W.n, (Ag k).natDegree ≤ dAg k) (hS : ∀ i < W.N, (s i).natDegree ≤ dS i)
    (hdeg : W.degOK dAf dAg dS ρ γ = true)
    (hsum : sumC ρ (W.m + W.n) + sumC γ (W.m + W.n) ≤ (Nb : ℤ)) :
    (wmat W Af Ag s).det.natDegree ≤ Nb := by
  have hent : ∀ a b : Fin (W.m + W.n), wmat W Af Ag s a b = 0 ∨
      (((wmat W Af Ag s a b).natDegree : ℕ) : ℤ) ≤ ρ a.1 + γ b.1 := by
    intro a b
    have hab := allC_spec (allC_spec hdeg a.1 a.2) b.1 b.2
    have hE : wmat W Af Ag s a b = (match sidx W.m W.n a.1 b.1 with
      | none => 0
      | some (isg, k) => (bif isg then Ag k else Af k) * monC s (W.sl isg k a.1 b.1) W.N) := rfl
    rw [hE]
    cases h : sidx W.m W.n a.1 b.1 with
    | none => exact Or.inl rfl
    | some x =>
      obtain ⟨isg, k⟩ := x
      rw [h] at hab
      simp only [decide_eq_true_eq] at hab
      have hm := natDegree_monC_le s (W.sl isg k a.1 b.1) dS W.N hS
      have hA : ((bif isg then Ag k else Af k) : R[X]).natDegree ≤
          (bif isg then dAg k else dAf k) := by
        cases isg
        · exact hAf k (sidx_false h)
        · exact hAg k (sidx_true h)
      exact Or.inr (le_trans (Int.ofNat_le.mpr (natDegree_mul_le.trans (add_le_add hA hm))) hab)
  have hsum' : ∑ a : Fin (W.m + W.n), ρ a.1 + ∑ b : Fin (W.m + W.n), γ b.1 ≤ (Nb : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range ρ, Fin.sum_univ_eq_sum_range γ, ← sumC_eq, ← sumC_eq]
    exact hsum
  exact natDegree_det_le_of_weights (wmat W Af Ag s) (fun a => ρ a.1) (fun b => γ b.1) hent Nb hsum'

end WMat

/-- **Vanishing** of the weighted Sylvester determinant at a common root, when the boundary
factors do not vanish. -/
theorem wmat_det_eq_zero {K : Type*} [Field K] (W : WT) (hW : W.ok = true)
    (hmn : W.m ≠ 0 ∨ W.n ≠ 0) (Af Ag s : ℕ → K) (hs : ∀ i < W.N, s i ≠ 0) (cf cg : List K)
    (hcf : cf.length ≤ W.m + 1) (hcg : cg.length ≤ W.n + 1)
    (hf : ∀ k ≤ W.m, cf.getD k 0 = monC s (W.vf k) W.N * Af k)
    (hg : ∀ k ≤ W.n, cg.getD k 0 = monC s (W.vg k) W.N * Ag k)
    (x : K) (hfx : lev x cf = 0) (hgx : lev x cg = 0) : (wmat W Af Ag s).det = 0 := by
  have key := det_eq_zero_of_common_root_of_weights (RingHom.id K) (lpoly cf) (lpoly cg) W.m W.n
    (natDegree_lpoly_le cf W.m hcf) (natDegree_lpoly_le cg W.n hcg) hmn (wmat W Af Ag s)
    (fun _ => 1) (fun _ => 1) (fun a => monC s (W.r a) W.N) (fun b => (monC s (W.cn b) W.N)⁻¹)
    ?_ ?_ ?_ x (by simpa [eval_lpoly] using hfx) (by simpa [eval_lpoly] using hgx)
  · simpa using key
  · intro a b
    have hab := allC_spec (allC_spec hW a a.2) b b.2
    rw [sylvester_eq]
    simp only [wmat, Matrix.of_apply, one_mul, mul_one]
    cases h : sidx W.m W.n a b with
    | none => simp
    | some y =>
      obtain ⟨isg, k⟩ := y
      rw [h] at hab
      have hok := allC_spec hab
      simp only [decide_eq_true_eq] at hok
      have hne := monC_ne_zero s (W.cn b) W.N hs
      have e : monC s (W.r a) W.N * monC s (W.sl isg k a b) W.N =
          monC s (W.v isg k) W.N * monC s (W.cn b) W.N := by
        rw [← monC_add, ← monC_add]
        refine monC_congr s W.N fun i hi => ?_
        have := hok i hi
        simp only [WT.sl]
        omega
      cases isg
      · simp only [coeff_lpoly, hf k (sidx_false h), Bool.cond_false]
        rw [eq_mul_inv_iff_mul_eq₀ hne,
          show monC s (W.r a) W.N * (Af k * monC s (W.sl false k a b) W.N) =
            Af k * (monC s (W.r a) W.N * monC s (W.sl false k a b) W.N) by ring, e]
        simp only [WT.v, Bool.cond_false]
        ring
      · simp only [coeff_lpoly, hg k (sidx_true h), Bool.cond_true]
        rw [eq_mul_inv_iff_mul_eq₀ hne,
          show monC s (W.r a) W.N * (Ag k * monC s (W.sl true k a b) W.N) =
            Ag k * (monC s (W.r a) W.N * monC s (W.sl true k a b) W.N) by ring, e]
        simp only [WT.v, Bool.cond_true]
        ring
  · intro a
    simpa using monC_ne_zero s (W.r a) W.N hs
  · intro b
    simpa using monC_ne_zero s (W.cn b) W.N hs

end Elim
end Saari.EqualMass
