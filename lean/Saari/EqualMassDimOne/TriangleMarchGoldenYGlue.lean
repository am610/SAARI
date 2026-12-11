import Saari.EqualMassDimOne.TriangleMarchGoldenYData
import Saari.EqualMassDimOne.TriangleMarchIndepInterp
import Saari.EqualMassDimOne.TriangleMarchLink

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass: the golden jet annihilates `F_2, …, F_5`, from node traces (`0 sorry`)

`golden_F_of_traces`: from the read-back check of the tested relations (`recsOK`) and a `Trace` of
the march program `GoldenY.prog` at each of the `27` integer nodes `(h0, w0)`, every triangle jet
in the golden gauge satisfies `F_m(α, 3 q, h, w) = 0`, `m = 2, …, 5` (the literals
`Elim.GoldenData.Fp`).  The tested relations are Laurent polynomials in `(h, w)` supported in the
`27` monomials `Ul`, so they vanish identically (`NC.interp_items`, profile independent); the base
registers are identified with the data of the jet and `march_link` is applied.  Machine-generated
(the number-field part follows `…MarchGolden`).
-/

-- sequential elaboration: keeps the number of threads (1 GB of address space each) small
set_option Elab.async false

namespace Saari.EqualMass
namespace RP
namespace GoldenY

open NC FiniteInertialLaurentModel

def dF (k : ℕ) : ℤ × ℤ := dirs.getD k (0, 0)
def sfF (b : MAtom) (k : ℕ) : ℤ := (sf b).getD k 0
def sUF : List (ℕ → ℤ) := sUl.map fun l k => l.getD k 0
/-- The monomials `h^e w^j` of the tested relations. -/
def Ul : List (ℤ × ℕ) := supp.map fun p => ((p.1 : ℤ) - 6, p.2)
def fac : List ℕ := List.range 13

/-- A literal without `h`, `w`. -/
def isConst (a : Lit) : Bool := a.all fun r => match r with
  | [[_]] => true
  | _ => false

lemma litVal_const {K : Type*} [CommRing K] (x q h w h' w' : K) (a : Lit) (hc : isConst a = true) :
    litVal x q h w a = litVal x q h' w' a := by
  unfold litVal
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have := List.all_eq_true.mp hc r hr
  split at this
  · simp [evL3, evL2]
  · simp at this

set_option maxHeartbeats 0 in
theorem scope_ok : scopeOK gens (toUs marchItems) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem gen_ok : gens.all (genOK 6 dF sfF prog fac 4 num dexp) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem items_ok :
    marchItems.all (itemOK 6 sfF sUF ((toUs marchItems).map UStep.piv ++ gens)) = true := by
  decide +kernel
theorem litreg_ok : (fac ++ gens.map num).all (isLitAt prog) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem uni_ok : uniOK Ul nodes Winv 6 181440 = true := by decide +kernel
theorem U_nodup : Ul.Nodup := by decide +kernel
theorem const_ok :
    ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12].all fun f => isConst (litAt prog f)) = true := by
  decide +kernel
theorem U_shift : ∀ u ∈ Ul, 0 ≤ ((6 : ℕ) : ℤ) + u.1 := by decide +kernel
theorem nodes_ne : ∀ nn ∈ nodes, nn.1 ≠ 0 := by decide +kernel

theorem U_hull_0 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,0,0,0,0,0] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 0 := h 5 (by norm_num)
  have he1 : 0 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 0 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_1 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,0,1,-1,1,-1] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 1 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 1 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ -1 := h 5 (by norm_num)
  have he1 : 0 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_2 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,0,1,0,1,0] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 1 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 1 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 0 := h 5 (by norm_num)
  have he1 : 0 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 1 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_3 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,2,2,0,0,7] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 2 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 2 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 7 := h 5 (by norm_num)
  have he1 : -2 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_4 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,3,2,0,0,12] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 3 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 2 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 12 := h 5 (by norm_num)
  have he1 : -3 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_5 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,4,4,0,0,14] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 4 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 4 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 14 := h 5 (by norm_num)
  have he1 : -4 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_6 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,5,4,0,0,20] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 5 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 4 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 20 := h 5 (by norm_num)
  have he1 : -5 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_7 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([0,6,6,0,0,21] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 0 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ 6 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 6 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ 21 := h 5 (by norm_num)
  have he1 : -6 ≤ e := by omega
  have he2 : e ≤ 0 := by omega
  have hj : j ≤ 6 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull_8 (p : ℤ × ℕ) (h : ∀ k < 6, dot (dF k) p ≤ ([2,-2,0,0,2,-8] : List ℤ).getD k 0) : p ∈ Ul := by
  obtain ⟨e, j⟩ := p
  have h0 : (1 : ℤ) * e + 0 * (j : ℤ) ≤ 2 := h 0 (by norm_num)
  have h1 : (-1 : ℤ) * e + 0 * (j : ℤ) ≤ -2 := h 1 (by norm_num)
  have h2 : (0 : ℤ) * e + 1 * (j : ℤ) ≤ 0 := h 2 (by norm_num)
  have h4 : (1 : ℤ) * e + 1 * (j : ℤ) ≤ 2 := h 4 (by norm_num)
  have h5 : (-4 : ℤ) * e + (-1) * (j : ℤ) ≤ -8 := h 5 (by norm_num)
  have he1 : 2 ≤ e := by omega
  have he2 : e ≤ 2 := by omega
  have hj : j ≤ 0 := by omega
  interval_cases e <;> interval_cases j <;> first | (exfalso; omega) | decide

theorem U_hull : ∀ s ∈ sUF, ∀ p : ℤ × ℕ, (∀ k < 6, dot (dF k) p ≤ s k) → p ∈ Ul := by
  intro s hs
  simp only [sUF, sUl, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact U_hull_0
  · exact U_hull_1
  · exact U_hull_2
  · exact U_hull_3
  · exact U_hull_4
  · exact U_hull_5
  · exact U_hull_6
  · exact U_hull_7
  · exact U_hull_8

lemma prog_small (r : ℕ) (a : Lit) (h : lits[r]? = some a) : prog[r]? = some (.lit a) := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold prog
  rw [List.getElem?_append_left (by rw [List.length_map, List.length_append]; omega),
    List.getElem?_map, List.getElem?_append_left hlt, h]
  rfl

lemma lits_length : lits.length = 53 := by decide

lemma prog_big (j : ℕ) (a : Lit) (h : flits[j]? = some a) : prog[53 + j]? = some (.lit a) := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold prog
  rw [List.getElem?_append_left (by rw [List.length_map, List.length_append, lits_length]; omega),
    List.getElem?_map, List.getElem?_append_right (by rw [lits_length]; omega),
    show 53 + j - lits.length = j from by rw [lits_length]; omega, h]
  rfl

lemma litAt_of (r : ℕ) (a : Lit) (h : prog[r]? = some (.lit a)) : litAt prog r = a := by
  unfold litAt
  rw [h]

section Main
variable {K : Type*} [Field K] [CharZero K]

lemma lkv_small (r : ℕ) (l : Lit) (h : lits[r]? = some l) (x q h' w' : K) :
    lkv prog x q h' w' r = litVal x q h' w' l := by
  unfold lkv
  rw [litAt_of r l (prog_small r l h)]

lemma golden_inv {α : K} (hα : α ^ 2 - α - 1 = 0) : α⁻¹ = α - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination hα)

/-- **Golden profile, from the read-back check and traces of the program at the nodes.** -/
theorem golden_F_of_traces {recs : List TRec}
    (hR : recsOK (lookI (mkIdx prog)) 13 100000 (List.range 13) num dexp marchItems recs = true)
    (hTr : ∀ nn ∈ nodes, ∀ x q : K, evL1 x Pl = 0 →
      ∃ kv : ℕ → K, Trace x q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv)
    (T : TriJet K) (α : K) (hα : α ^ 2 - α - 1 = 0) (hI : T.I = goldenInit α) :
    ∀ m, 2 ≤ m → m ≤ 5 →
      litVal α T.q T.h T.w (unpackLit (Elim.GoldenData.Fp.getD (m - 2) (0, []))) = 0 := by
  intro m hm2 hm5
  have hx : evL1 α Pl = 0 := by
    simp only [Pl, evL1]
    push_cast
    linear_combination hα
  have kl : ∀ (r : ℕ) (l : Lit), lits[r]? = some l → ∀ h' w' : K,
      lkv prog α T.q h' w' r = litVal α T.q h' w' l := fun r l h h' w' => lkv_small r l h α T.q h' w'
  have h4 : ∀ h w : K, lkv prog α T.q h w 4 = h * lkv prog α T.q 1 0 4 := by
    intro h w
    rw [kl 4 _ rfl, kl 4 _ rfl]
    simp [litVal, lev, evL3, evL2, evL1]
  have hconst : ∀ f ∈ fac, f ≠ 4 → ∀ h w : K, lkv prog α T.q h w f = lkv prog α T.q 1 0 f := by
    intro f hf hne h w
    have hf' : f ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12] := by
      have : f < 13 := List.mem_range.mp hf
      interval_cases f <;> simp at hne ⊢
    exact litVal_const _ _ _ _ _ _ _ (List.all_eq_true.mp const_ok f hf')
  -- the boundary factors
  have hb := T.hbound
  rw [hI, goldenInit_cRatio α hα, golden_inv hα] at hb
  simp only [triangleBoundary, one_mul, mul_one, ne_eq, mul_eq_zero, not_or] at hb
  obtain ⟨⟨⟨⟨⟨⟨hq, hq1⟩, hqt⟩, hq2t⟩, he⟩, hfa⟩, hg⟩ := hb
  have k5 : lkv prog α T.q 1 0 5 = T.q := by rw [kl 5 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
  have k6 : lkv prog α T.q 1 0 6 = T.q - 1 := by
    rw [kl 6 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k7 : lkv prog α T.q 1 0 7 = T.q - α := by
    rw [kl 7 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k8 : lkv prog α T.q 1 0 8 = T.q - (α - 1) := by
    rw [kl 8 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k9 : lkv prog α T.q 1 0 9 = T.q + α - 2 := by
    rw [kl 9 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k10 : lkv prog α T.q 1 0 10 = T.q ^ 2 - (α - 1) := by
    rw [kl 10 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k11 : lkv prog α T.q 1 0 11 = T.q ^ 2 - 2 * (α - 1) * T.q + (α - 1) := by
    rw [kl 11 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have k12 : lkv prog α T.q 1 0 12 = 3 * T.q ^ 4 + 10 * T.q ^ 2 - 4 * T.q + 6 +
      α * (-4 * T.q ^ 3 - 2 * T.q ^ 2 - 3) := by
    rw [kl 12 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]; ring
  have hfac : ∀ f ∈ fac, lkv prog α T.q 1 0 f ≠ 0 := by
    intro f hf
    have : f < 13 := List.mem_range.mp hf
    interval_cases f
    · rw [kl 0 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 1 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 2 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 3 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 4 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [k5]; exact hq
    · rw [k6]; exact hq1
    · rw [k7]; intro h0; apply he; linear_combination (T.q + α - 2) * h0 + hα
    · rw [k8]; exact hqt
    · rw [k9]; intro h0; apply he; linear_combination (T.q - α) * h0 + hα
    · rw [k10]; exact hq2t
    · rw [k11]; intro h0; apply hfa; linear_combination h0
    · rw [k12]; intro h0; apply hg
      linear_combination (1 / 3) * h0 + (4 * T.q ^ 2 - 4 * T.q + 3) / 3 * hα
  have hT : ∀ nn ∈ nodes, ∃ kv : ℕ → K, Trace α T.q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv :=
    fun nn hnn => hTr nn hnn α T.q hx
  obtain ⟨e', hit, hg'⟩ := interp_items scope_ok gen_ok items_ok hR litreg_ok U_hull U_nodup
    (by decide) (by norm_num) U_shift uni_ok nodes_ne α T.q hT h4 hconst hfac T.h T.w T.hh
  have hkv : ∀ f ∈ fac, lkv prog α T.q T.h T.w f ≠ 0 := by
    intro f hf
    by_cases h4' : f = 4
    · subst h4'
      rw [h4]
      exact mul_ne_zero T.hh (hfac 4 hf)
    · rw [hconst f hf h4']
      exact hfac f hf
  have fe : ∀ (b : MAtom) (r : ℕ) (v : List ℕ), num b = r → dexp b = v →
      fenv (lkv prog α T.q T.h T.w) fac num dexp b =
        lkv prog α T.q T.h T.w r / mval (lkv prog α T.q T.h T.w) fac v := fun b r v hn hd => by
    rw [fenv, hn, hd]
  have m0 : mval (lkv prog α T.q T.h T.w) fac [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = 1 := by
    simp [mval, fac, List.range_succ]
  have k1 : lkv prog α T.q T.h T.w 1 = 3 := by
    rw [kl 1 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
  have m3 : mval (lkv prog α T.q T.h T.w) fac [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = 3 := by
    simp [mval, fac, List.range_succ, k1]
  have hbase : ∀ b ∈ baseAtoms, envT T b = e' b := by
    intro b hb
    simp only [baseAtoms, e3, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hg' aq (by decide), fe aq 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 5 _ rfl, envT_aq, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg' ah (by decide), fe ah 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 4 _ rfl, envT_ah, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg' aw (by decide), fe aw 26 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 26 _ rfl, envT_aw, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg' (aX 0 0) (by decide), fe (aX 0 0) 27 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 27 _ rfl, envT_aX, T.hX0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aX 1 0) (by decide), fe (aX 1 0) 28 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 28 _ rfl, envT_aX, T.hX0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aX 2 0) (by decide), fe (aX 2 0) 29 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 29 _ rfl, envT_aX, T.hX0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aY 0 0) (by decide), fe (aY 0 0) 30 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 30 _ rfl, envT_aY, T.hY0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aY 1 0) (by decide), fe (aY 1 0) 31 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 31 _ rfl, envT_aY, T.hY0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aY 2 0) (by decide), fe (aY 2 0) 32 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m3, kl 32 _ rfl, envT_aY, T.hY0f, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, centeredCol]
      ring
    · rw [hg' (aRI 0 0) (by decide), fe (aRI 0 0) 33 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 33 _ rfl, envT_aRI, jrI_zero, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, TriInit.zOf]
      ring
    · rw [hg' (aRI 1 0) (by decide), fe (aRI 1 0) 34 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 34 _ rfl, envT_aRI, jrI_zero, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, TriInit.zOf]
    · rw [hg' (aRI 2 0) (by decide), fe (aRI 2 0) 35 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 35 _ rfl, envT_aRI, jrI_zero, hI]
      simp [litVal, lev, evL3, evL2, evL1, goldenInit, TriInit.zOf]
  have key := march_link T e' hit hbase
  have fin : ∀ j : ℕ, j < 4 → e' (aF (j + 2)) = 0 → num (aF (j + 2)) = 53 + j →
      aF (j + 2) ∈ gens →
      litVal α T.q T.h T.w (unpackLit (Elim.GoldenData.Fp.getD j (0, []))) = 0 := by
    intro j hj hF hnum hmem
    rw [hg' _ hmem, fenv, div_eq_zero_iff] at hF
    have hF' := hF.resolve_right (mval_ne_zero _ _ _ hkv)
    have hfl : flits[j]? = some (scaleQ 1 (unpackLit (Elim.GoldenData.Fp.getD j (0, [])))) := by
      interval_cases j <;> rfl
    rw [hnum] at hF'
    unfold lkv at hF'
    rw [litAt_of _ _ (prog_big j _ hfl), litVal_scaleQ] at hF'
    push_cast at hF'
    rw [one_mul] at hF'
    exact hF'
  interval_cases m
  · exact fin 0 (by norm_num) (key 2 (by simp)) (by decide) (by decide)
  · exact fin 1 (by norm_num) (key 3 (by simp)) (by decide) (by decide)
  · exact fin 2 (by norm_num) (key 4 (by simp)) (by decide) (by decide)
  · exact fin 3 (by norm_num) (key 5 (by simp)) (by decide) (by decide)

end Main

end GoldenY
end RP
end Saari.EqualMass
