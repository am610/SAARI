import Saari.EqualMassDimOne.TriangleElimSylv

/-!
# Equal-Mass, dimension one: bivariate lifts and reduction of weighted Sylvester matrices
modulo a split prime

* `biP`: the element of `ℤ[α][q]` with `α`-components given by ascending `q`-coefficient lists;
  its value at a point, its reduction at a root modulo `p` (`redAt`), its degree.
* `entP_eq`: Kronecker certificate for one entry `ā · ∏ s̄_i ^ e_i` over `ℤ[X]`.
* `map_det_wmat_mod`: the reduction of the weighted Sylvester determinant is the determinant of
  the kernel-computed matrix of digit lists `modD`.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
open RP ElimDet

/-! ## Bivariate lifts -/

/-- `∑_c α^c · l_c(q)` in `ℤ[α][q]`. -/
noncomputable def biP : List (List ℤ) → ℤ[X][X]
  | [] => 0
  | l :: ls => (listToPolyInt l).map C + C X * biP ls

section Eval
variable {K : Type*} [CommRing K]

lemma eval₂_biP (x q : K) : ∀ comps : List (List ℤ),
    (biP comps).eval₂ (eval₂RingHom (Int.castRingHom K) x) q = qval x q comps
  | [] => by simp [biP, qval, lev]
  | l :: ls => by
    have ih := eval₂_biP x q ls
    rw [qval] at ih ⊢
    have hc : (eval₂RingHom (Int.castRingHom K) x).comp C = Int.castRingHom K :=
      RingHom.ext_int _ _
    simp only [biP, eval₂_add, eval₂_mul, eval₂_C, eval₂_map, hc, coe_eval₂RingHom, eval₂_X,
      ih, eval₂_listToPolyInt_evL1, List.map_cons, lev]

end Eval

lemma coeff_biP_eq_zero : ∀ (comps : List (List ℤ)) (n : ℕ), (∀ l ∈ comps, l.length ≤ n) →
    ∀ i, n ≤ i → (biP comps).coeff i = 0
  | [], _, _, _, _ => by simp [biP]
  | l :: ls, n, h, i, hi => by
    simp only [biP, coeff_add, coeff_map, coeff_C_mul,
      coeff_biP_eq_zero ls n (fun l' hl' => h l' (by simp [hl'])) i hi,
      coeff_listToPolyInt_eq_zero_of_ge l ((h l (by simp)).trans hi)]
    simp

lemma natDegree_biP_le (comps : List (List ℤ)) (n : ℕ) (h : ∀ l ∈ comps, l.length ≤ n + 1) :
    (biP comps).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  exact coeff_biP_eq_zero comps (n + 1) h N hN

/-! ## Reduction at a root modulo `p` -/

/-- `∑_c r^c · l_c` coefficientwise. -/
def redAt (r : ℤ) : List (List ℤ) → List ℤ
  | [] => []
  | l :: ls => ladd l (lsmul r (redAt r ls))

lemma listToPolyInt_eq_lev (l : List ℤ) : listToPolyInt l = lev X (l.map C) := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [listToPolyInt, List.map_cons, lev, ih]

lemma listToPolyInt_ladd (a b : List ℤ) :
    listToPolyInt (ladd a b) = listToPolyInt a + listToPolyInt b := by
  simp only [listToPolyInt_eq_lev]
  rw [map_ladd (R := ℤ) (S := ℤ[X]) C, lev_ladd]

lemma listToPolyInt_lsmul (c : ℤ) (a : List ℤ) :
    listToPolyInt (lsmul c a) = C c * listToPolyInt a := by
  simp only [listToPolyInt_eq_lev]
  rw [map_lsmul (R := ℤ) (S := ℤ[X]) C, lev_lsmul]

section ModP
variable (p : ℕ)

lemma map_listToPolyInt_emod (l : List ℤ) :
    (listToPolyInt (l.map (· % (p : ℤ)))).map (Int.castRingHom (ZMod p)) =
      (listToPolyInt l).map (Int.castRingHom (ZMod p)) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, listToPolyInt, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, ih, eq_intCast (Int.castRingHom (ZMod p)), ZMod.intCast_mod]

lemma map_biP (r : ℤ) : ∀ comps : List (List ℤ),
    (biP comps).map (eval₂RingHom (Int.castRingHom (ZMod p)) (r : ZMod p)) =
      (listToPolyInt (redAt r comps)).map (Int.castRingHom (ZMod p))
  | [] => by simp [biP, redAt, listToPolyInt]
  | l :: ls => by
    have hc : (eval₂RingHom (Int.castRingHom (ZMod p)) (r : ZMod p)).comp C =
        Int.castRingHom (ZMod p) := RingHom.ext_int _ _
    simp only [biP, redAt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hc,
      Polynomial.map_C, coe_eval₂RingHom, eval₂_X, map_biP r ls, listToPolyInt_ladd,
      listToPolyInt_lsmul, eq_intCast (Int.castRingHom (ZMod p))]

/-- Reduced nonnegative digit list of a component list at the root `r`. -/
def redP (r : ℤ) (comps : List (List ℤ)) : List ℤ := (redAt r comps).map (· % (p : ℤ))

lemma map_biP_redP (r : ℤ) (comps : List (List ℤ)) :
    (biP comps).map (eval₂RingHom (Int.castRingHom (ZMod p)) (r : ZMod p)) =
      (listToPolyInt (redP p r comps)).map (Int.castRingHom (ZMod p)) := by
  rw [redP, map_listToPolyInt_emod, map_biP]

end ModP

/-! ## Kronecker certificate for one entry -/

/-- All entries nonnegative. -/
def nonneg (l : List ℤ) : Bool := l.all fun c => decide (0 ≤ c)

/-- Packed value of `ā · ∏ s̄_i ^ e_i` at `X = B`. -/
def entV (B : ℤ) (a : List ℤ) (sb : ℕ → List ℤ) (e : ℕ → ℕ) (N : ℕ) : ℤ :=
  evalListInt B a * monC (fun i => evalListInt B (sb i)) e N

/-- The polynomial `ā · ∏ s̄_i ^ e_i`. -/
noncomputable def entP (a : List ℤ) (sb : ℕ → List ℤ) (e : ℕ → ℕ) (N : ℕ) : ℤ[X] :=
  listToPolyInt a * monC (fun i => listToPolyInt (sb i)) e N

lemma eval_entP (B : ℤ) (a : List ℤ) (sb : ℕ → List ℤ) (e : ℕ → ℕ) (N : ℕ) :
    (entP a sb e N).eval B = entV B a sb e N := by
  have h := map_monC (evalRingHom B) (fun i => listToPolyInt (sb i)) e N
  simp only [coe_evalRingHom, eval_listToPolyInt] at h
  rw [entP, entV, eval_mul, eval_listToPolyInt, h]

lemma dom_pow {f g : ℤ[X]} (h : Dom f g) : ∀ n : ℕ, Dom (f ^ n) (g ^ n)
  | 0 => by simpa using dom_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (dom_pow h n).mul h

lemma dom_monC (s g : ℕ → ℤ[X]) (e : ℕ → ℕ) : ∀ N, (∀ i < N, Dom (s i) (g i)) →
    Dom (monC s e N) (monC g e N)
  | 0, _ => by simpa [monC] using dom_one
  | N + 1, h => by
    simp only [monC]
    exact (dom_monC s g e N fun i hi => h i (Nat.lt_succ_of_lt hi)).mul
      (dom_pow (h N (Nat.lt_succ_self N)) _)

/-- Entry check: `d` re-evaluates to the packed value and the base leaves room. -/
def entOK (B : ℤ) (a : List ℤ) (sb : ℕ → List ℤ) (e : ℕ → ℕ) (N : ℕ) (d : List ℤ) : Bool :=
  decide (evalListInt B d = entV B a sb e N) &&
    (d.all fun c => decide (|c| ≤ entV 1 a sb e N)) &&
    decide (2 * (entV 1 a sb e N + entV 1 a sb e N) < B)

theorem entP_eq {B : ℤ} {a : List ℤ} {sb : ℕ → List ℤ} {e : ℕ → ℕ} {N : ℕ} {d : List ℤ}
    (ha : nonneg a = true) (hs : ∀ i < N, nonneg (sb i) = true)
    (h : entOK B a sb e N d = true) : entP a sb e N = listToPolyInt d := by
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hdom : Dom (entP a sb e N) (entP a sb e N) :=
    (dom_listToPolyInt_self a ha).mul
      (dom_monC _ _ e N fun i hi => dom_listToPolyInt_self (sb i) (hs i hi))
  have hP : PolyCoeffBound (entV 1 a sb e N) (entP a sb e N) := fun i => by
    rw [← eval_entP]; exact hdom.abs_coeff_le_eval_one i
  have hM : 0 ≤ entV 1 a sb e N := (abs_nonneg _).trans (hP 0)
  refine polyInt_eq_of_kronecker hM hM h3 hP (polyCoeffBound_listToPolyInt hM d h2) ?_
  rw [eval_entP, eval_listToPolyInt, h1]

/-- Kernel-computed reduced digits of one entry. -/
def entDig (B : ℤ) (a : List ℤ) (sb : ℕ → List ℤ) (e : ℕ → ℕ) (N : ℕ) : List ℤ :=
  balDigits B (a.length + sumC (fun i => e i * ((sb i).length - 1)) N) (entV B a sb e N)

section ModMat
variable (W : WT) (p : ℕ) (B : ℤ) (af ag sb : ℕ → List ℤ)

/-- Reduced digit list of the entry `(a, b)`. -/
def modEntry (a b : ℕ) : List ℤ :=
  match sidx W.m W.n a b with
  | none => []
  | some (isg, k) =>
    (entDig B (bif isg then ag k else af k) sb (W.sl isg k a b) W.N).map (· % (p : ℤ))

/-- The matrix of reduced digit lists. -/
def modD : List (List (List ℤ)) :=
  (List.range (W.m + W.n)).map fun a => (List.range (W.m + W.n)).map fun b => modEntry W p B af ag sb a b

/-- All entry certificates. -/
def modOK : Bool :=
  allC (fun k => nonneg (af k)) (W.m + 1) && allC (fun k => nonneg (ag k)) (W.n + 1) &&
    allC (fun i => nonneg (sb i)) W.N &&
    allC (fun a => allC (fun b =>
      match sidx W.m W.n a b with
      | none => true
      | some (isg, k) => entOK B (bif isg then ag k else af k) sb (W.sl isg k a b) W.N
          (entDig B (bif isg then ag k else af k) sb (W.sl isg k a b) W.N))
      (W.m + W.n)) (W.m + W.n)

lemma getD_map_range {α : Type*} (f : ℕ → α) (d : α) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **Reduction of the weighted Sylvester determinant.** -/
theorem map_det_wmat_mod {R : Type*} [CommRing R] (ψ : R →+* (ZMod p)[X]) (Af Ag s : ℕ → R)
    (hAf : ∀ k ≤ W.m, ψ (Af k) = (listToPolyInt (af k)).map (Int.castRingHom (ZMod p)))
    (hAg : ∀ k ≤ W.n, ψ (Ag k) = (listToPolyInt (ag k)).map (Int.castRingHom (ZMod p)))
    (hS : ∀ i < W.N, ψ (s i) = (listToPolyInt (sb i)).map (Int.castRingHom (ZMod p)))
    (hok : modOK W B af ag sb = true) :
    ψ (wmat W Af Ag s).det =
      ((polyMat (W.m + W.n) (modD W p B af ag sb)).det).map (Int.castRingHom (ZMod p)) := by
  simp only [modOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  rw [map_det_wmat, ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun a b => ?_
  have hab := allC_spec (allC_spec h4 a.1 a.2) b.1 b.2
  have hE : wmat W (fun k => ψ (Af k)) (fun k => ψ (Ag k)) (fun i => ψ (s i)) a b =
      (match sidx W.m W.n a.1 b.1 with
      | none => 0
      | some (isg, k) => (bif isg then ψ (Ag k) else ψ (Af k)) *
          monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) W.N) := rfl
  have hD : (polyMat (W.m + W.n) (modD W p B af ag sb)).map (mapRingHom (Int.castRingHom (ZMod p)))
      a b = (listToPolyInt (modEntry W p B af ag sb a.1 b.1)).map (Int.castRingHom (ZMod p)) := by
    simp only [Matrix.map_apply, polyMat, Matrix.of_apply, modD, coe_mapRingHom]
    rw [getD_map_range _ _ _ _ a.2, getD_map_range _ _ _ _ b.2]
  rw [hE, hD, modEntry]
  cases h : sidx W.m W.n a.1 b.1 with
  | none => simp [listToPolyInt]
  | some x =>
    obtain ⟨isg, k⟩ := x
    rw [h] at hab
    have hA : (bif isg then ψ (Ag k) else ψ (Af k)) =
        (listToPolyInt (bif isg then ag k else af k)).map (Int.castRingHom (ZMod p)) := by
      cases isg
      · exact hAf k (sidx_false h)
      · exact hAg k (sidx_true h)
    have hnn : nonneg (bif isg then ag k else af k) = true := by
      cases isg
      · exact allC_spec h1 k (Nat.lt_succ_of_le (sidx_false h))
      · exact allC_spec h2 k (Nat.lt_succ_of_le (sidx_true h))
    have hm : monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) W.N =
        (monC (fun i => listToPolyInt (sb i)) (W.sl isg k a.1 b.1) W.N).map
          (Int.castRingHom (ZMod p)) := by
      rw [← coe_mapRingHom, map_monC]
      exact monC_congr_left _ _ fun i hi => by rw [hS i hi, coe_mapRingHom]
    show (bif isg then ψ (Ag k) else ψ (Af k)) *
      monC (fun i => ψ (s i)) (W.sl isg k a.1 b.1) W.N = _
    rw [hA, hm, ← Polynomial.map_mul, map_listToPolyInt_emod,
      ← entP_eq hnn (allC_spec h3) hab]
    rfl

end ModMat

end Elim
end Saari.EqualMass
