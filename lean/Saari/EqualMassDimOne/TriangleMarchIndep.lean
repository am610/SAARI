import Saari.EqualMassDimOne.TriangleMarchIndepData
import Saari.EqualMassDimOne.TriangleMarchIndepInterp
import Saari.EqualMassDimOne.TriangleMarchLink
import Saari.EqualMassDimOne.TriangleElimIndepLink

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass: the independent jet annihilates `F_2, …, F_5`, from the node checks (`0 sorry`)

`indepFVanish_of_checks : recsOK … marchItems recs = true → (∀ nn ∈ nodes, okN nn.1 nn.2 = true) →
Elim.IndepFVanish K`, and `indepFVanish_of_traces` with the node runs replaced by their consequence
(a `Trace` of the program at every node).

The march program `IndepMarch.prog` (module `…MarchIndepData`) is checked exactly over
`ℤ[α]/(P)[q]` at the `27` integer nodes `(h0, w0)` (`okN`, module `…MarchIndepCheck`); the tested
relations are Laurent polynomials in `(h, w)` supported in the `27` monomials `Ul`, so they vanish
identically (`NC.interp_items`).  The base registers are identified with the data of the jet and
`march_link` is applied, as in the golden profile.

The two hypotheses are closed `Bool` computations (kernel checks): the read-back check `okR` of the
tested relations and the `27` node runs `okN h0 w0`.
-/

namespace Saari.EqualMass
namespace RP
namespace IndepMarch

open NC FiniteInertialLaurentModel

def dF (k : ℕ) : ℤ × ℤ := dirs.getD k (0, 0)
def sfF (b : MAtom) (k : ℕ) : ℤ := (sf b).getD k 0
def sUF : List (ℕ → ℤ) := sUl.map fun l k => l.getD k 0
/-- The monomials `h^e w^j` of the tested relations. -/
def Ul : List (ℤ × ℕ) := supp.map fun p => ((p.1 : ℤ) - 6, p.2)
def fac : List ℕ := List.range 12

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
theorem const_ok : ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11].all fun f => isConst (litAt prog f)) = true := by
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

lemma lits_length : lits.length = 50 := by decide

lemma prog_big (j : ℕ) (a : Lit) (h : flits[j]? = some a) : prog[50 + j]? = some (.lit a) := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  unfold prog
  rw [List.getElem?_append_left (by rw [List.length_map, List.length_append, lits_length]; omega),
    List.getElem?_map, List.getElem?_append_right (by rw [lits_length]; omega),
    show 50 + j - lits.length = j from by rw [lits_length]; omega, h]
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

/-- **Independent profile, from the read-back check and traces of the program at the nodes.** -/
theorem indepFVanish_of_traces {recs : List TRec}
    (hR : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp marchItems recs = true)
    (hTr : ∀ nn ∈ nodes, ∀ x q : K, evL1 x Pl = 0 →
      ∃ kv : ℕ → K, Trace x q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv) :
    Elim.IndepFVanish K := by
  intro T a ha hI m hm2 hm5
  have hx : evL1 a Pl = 0 := by
    simp only [Pl, evL1]
    push_cast
    linear_combination ha
  have kl : ∀ (r : ℕ) (l : Lit), lits[r]? = some l → ∀ h' w' : K,
      lkv prog a T.q h' w' r = litVal a T.q h' w' l := fun r l h h' w' => lkv_small r l h a T.q h' w'
  have h4 : ∀ h w : K, lkv prog a T.q h w 4 = h * lkv prog a T.q 1 0 4 := by
    intro h w
    rw [kl 4 _ rfl, kl 4 _ rfl]
    simp [litVal, lev, evL3, evL2, evL1]
  have hconst : ∀ f ∈ fac, f ≠ 4 → ∀ h w : K, lkv prog a T.q h w f = lkv prog a T.q 1 0 f := by
    intro f hf hne h w
    have hf' : f ∈ [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11] := by
      have : f < 12 := List.mem_range.mp hf
      interval_cases f <;> simp at hne ⊢
    exact litVal_const _ _ _ _ _ _ _ (List.all_eq_true.mp const_ok f hf')
  have hfac : ∀ f ∈ fac, lkv prog a T.q 1 0 f ≠ 0 := by
    have hb := Elim.indep_boundary T a ha hI
    intro f hf
    have : f < 12 := List.mem_range.mp hf
    interval_cases f
    · rw [kl 0 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 1 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 2 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 3 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · rw [kl 4 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
    · have hv : (9 : K) * lkv prog a T.q 1 0 5 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 0) := by
        rw [kl 5 _ rfl, show Elim.IndepData.prof.S 0 = [[0,1]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 0 (show 0 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (9 : K) * lkv prog a T.q 1 0 6 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 1) := by
        rw [kl 6 _ rfl, show Elim.IndepData.prof.S 1 = [[-9,1]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 1 (show 1 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (3 : K) * lkv prog a T.q 1 0 7 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 2) := by
        rw [kl 7 _ rfl, show Elim.IndepData.prof.S 2 = [[-192,1],[-750],[-951],[-18],[951],[750],[987],[714],[-468],[-984],[-528],[-96]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 2 (show 2 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (27 : K) * lkv prog a T.q 1 0 8 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 3) := by
        rw [kl 8 _ rfl, show Elim.IndepData.prof.S 3 = [[-1728,0,1],[-6750],[-8559],[-162],[8559],[6750],[8883],[6426],[-4212],[-8856],[-4752],[-864]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 3 (show 3 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (27 : K) * lkv prog a T.q 1 0 9 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 4) := by
        rw [kl 9 _ rfl, show Elim.IndepData.prof.S 4 = [[1728,-18,1],[6750],[8559],[162],[-8559],[-6750],[-8883],[-6426],[4212],[8856],[4752],[864]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 4 (show 4 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (27 : K) * lkv prog a T.q 1 0 10 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 5) := by
        rw [kl 10 _ rfl, show Elim.IndepData.prof.S 5 = [[1728,-384,1],[6750,-1500],[8559,-1902],[162,-36],[-8559,1902],[-6750,1500],[-8883,1974],[-6426,1428],[4212,-936],[8856,-1968],[4752,-1056],[864,-192]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 5 (show 5 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
    · have hv : (729 : K) * lkv prog a T.q 1 0 11 = Elim.qval a (9 * T.q) (Elim.IndepData.prof.S 6) := by
        rw [kl 11 _ rfl, show Elim.IndepData.prof.S 6 = [[212139,-52164,4752,-268,1],[861678,-208656,18684,-1000],[1113183,-267624,24030,-1268],[39366,-7776,756,-24],[-1132866,270540,-24354,1268],[-914166,216432,-19548,1000],[-1126305,273456,-24462,1316],[-782946,193104,-17172,952],[551124,-132192,11880,-624],[1124118,-272808,24408,-1312],[601425,-146124,13068,-704],[109350,-26568,2376,-128]] from rfl]
        simp only [Elim.qval, litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
        push_cast
        ring
      intro h0
      exact hb 6 (show 6 < 7 by norm_num) (by rw [← hv, h0, mul_zero])
  have hT : ∀ nn ∈ nodes, ∃ kv : ℕ → K, Trace a T.q ((nn.1 : ℤ) : K) ((nn.2 : ℤ) : K) prog kv :=
    fun nn hnn => hTr nn hnn a T.q hx
  obtain ⟨e', hit, hg⟩ := interp_items scope_ok gen_ok items_ok hR litreg_ok U_hull U_nodup
    (by decide) (by norm_num) U_shift uni_ok nodes_ne a T.q hT h4 hconst hfac T.h T.w T.hh
  have hkv : ∀ f ∈ fac, lkv prog a T.q T.h T.w f ≠ 0 := by
    intro f hf
    by_cases h4' : f = 4
    · subst h4'
      rw [h4]
      exact mul_ne_zero T.hh (hfac 4 hf)
    · rw [hconst f hf h4']
      exact hfac f hf
  -- the profile data in the number field
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  have hR0 : (a^3 - (-1-a)^3) ≠ 0 := by
    intro h0
    have h9 : ((9 : ℕ) : K) = 0 := by
      push_cast
      linear_combination ((-2730 : K)*a^11 + (-15015 : K)*a^10 + (-27983 : K)*a^9 + (-13311 : K)*a^8 + (20302 : K)*a^7 + (28070 : K)*a^6 + (21460 : K)*a^5 + (27491 : K)*a^4 + (-95 : K)*a^3 + (-27247 : K)*a^2 + (-21870 : K)*a + (-5452 : K)) * h0 - ((-5460 : K)*a^2 + (-5460 : K)*a + (-5461 : K)) * ha
    exact absurd h9 (Nat.cast_ne_zero.mpr (by norm_num))
  have hR1 : (a^3*((-1-a)^3 - 1)) ≠ 0 := by
    intro h0
    have h9 : ((9 : ℕ) : K) = 0 := by
      push_cast
      linear_combination ((147 : K)*a^11 + (849 : K)*a^10 + (1717 : K)*a^9 + (1065 : K)*a^8 + (-1013 : K)*a^7 + (-1852 : K)*a^6 + (-1466 : K)*a^5 + (-1684 : K)*a^4 + (-329 : K)*a^3 + (1577 : K)*a^2 + (1563 : K)*a + (488 : K)) * h0 - ((-147 : K)*a^5 + (-408 : K)*a^4 + (-346 : K)*a^3 + (-207 : K)*a^2 + (54 : K)*a + (-9 : K)) * ha
    exact absurd h9 (Nat.cast_ne_zero.mpr (by norm_num))
  have hX : ((92/3 : K)*a^11 + (506/3 : K)*a^10 + (940/3 : K)*a^9 + (145 : K)*a^8 + (-700/3 : K)*a^7 + (-938/3 : K)*a^6 + (-700/3 : K)*a^5 + (-920/3 : K)*a^4 + (4 : K)*a^3 + (938/3 : K)*a^2 + (712/3 : K)*a + (166/3 : K)) * (a^2 * (a^3*((-1-a)^3 - 1))) = (a^3 - (-1-a)^3) := by
    linear_combination ((-92/3 : K)*a^7 + (-230/3 : K)*a^6 + (-158/3 : K)*a^5 + (-33 : K)*a^4 + (17 : K)*a^3 + (-8 : K)*a^2 + (3 : K)*a + (-1 : K)) * ha
  have hY : ((-128/3 : K)*a^11 + (-704/3 : K)*a^10 + (-1312/3 : K)*a^9 + (-208 : K)*a^8 + (952/3 : K)*a^7 + (1316/3 : K)*a^6 + (1006/3 : K)*a^5 + (1289/3 : K)*a^4 + (-2 : K)*a^3 + (-1280/3 : K)*a^2 + (-1024/3 : K)*a + (-256/3 : K)) * (a^3 - (-1-a)^3) = (a^3*((-1-a)^3 - 1)) := by
    linear_combination ((-256/3 : K)*a^2 + (-256/3 : K)*a + (-256/3 : K)) * ha
  have eDx0 : indepDx a 0 = 1 := by
    show ((1 : K)⁻¹) ^ 2 * (a^3 - (-1-a)^3) / (a^3 - (-1-a)^3) = 1
    rw [inv_one, one_pow, one_mul, div_self hR0]
  have eDx1 : indepDx a 1 = (92/3 : K)*a^11 + (506/3 : K)*a^10 + (940/3 : K)*a^9 + (145 : K)*a^8 + (-700/3 : K)*a^7 + (-938/3 : K)*a^6 + (-700/3 : K)*a^5 + (-920/3 : K)*a^4 + (4 : K)*a^3 + (938/3 : K)*a^2 + (712/3 : K)*a + (166/3 : K) := by
    show (a⁻¹) ^ 2 * (a^3 - (-1-a)^3) / (a^3*((-1-a)^3 - 1)) = _
    rw [← hX]
    generalize (a^3*((-1-a)^3 - 1)) = r1 at hR1 ⊢
    field_simp
  have eDy0 : indepDy a 0 = 1 := by
    show (a^3 - (-1-a)^3) / (a^3 - (-1-a)^3) = 1
    exact div_self hR0
  have eDy1 : indepDy a 1 = (-128/3 : K)*a^11 + (-704/3 : K)*a^10 + (-1312/3 : K)*a^9 + (-208 : K)*a^8 + (952/3 : K)*a^7 + (1316/3 : K)*a^6 + (1006/3 : K)*a^5 + (1289/3 : K)*a^4 + (-2 : K)*a^3 + (-1280/3 : K)*a^2 + (-1024/3 : K)*a + (-256/3 : K) := by
    show (a^3*((-1-a)^3 - 1)) / (a^3 - (-1-a)^3) = _
    rw [div_eq_iff hR0, hY]
  have fe : ∀ (b : MAtom) (r : ℕ) (v : List ℕ), num b = r → dexp b = v →
      fenv (lkv prog a T.q T.h T.w) fac num dexp b =
        lkv prog a T.q T.h T.w r / mval (lkv prog a T.q T.h T.w) fac v := fun b r v hn hd => by
    rw [fenv, hn, hd]
  have m0 : mval (lkv prog a T.q T.h T.w) fac [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = 1 := by
    simp [mval, fac, List.range_succ]
  have k1 : lkv prog a T.q T.h T.w 1 = 3 := by
    rw [kl 1 _ rfl]; simp [litVal, lev, evL3, evL2, evL1]
  have m9 : mval (lkv prog a T.q T.h T.w) fac [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = 9 := by
    simp [mval, fac, List.range_succ, k1]
    norm_num
  have hbase : ∀ b ∈ baseAtoms, envT T b = e' b := by
    intro b hb
    simp only [baseAtoms, e3, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hg aq (by decide), fe aq 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 5 _ rfl, envT_aq, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg ah (by decide), fe ah 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 4 _ rfl, envT_ah, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg aw (by decide), fe aw 23 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 23 _ rfl, envT_aw, div_one]
      simp [litVal, lev, evL3, evL2, evL1]
    · rw [hg (aX 0 0) (by decide), fe (aX 0 0) 24 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 24 _ rfl, envT_aX, T.hX0f, hI]
      show (-2 * indepDx a 0 - indepDx a 1) / 3 = _
      rw [eDx0, eDx1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aX 1 0) (by decide), fe (aX 1 0) 25 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 25 _ rfl, envT_aX, T.hX0f, hI]
      show (indepDx a 0 - indepDx a 1) / 3 = _
      rw [eDx0, eDx1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aX 2 0) (by decide), fe (aX 2 0) 26 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 26 _ rfl, envT_aX, T.hX0f, hI]
      show (indepDx a 0 + 2 * indepDx a 1) / 3 = _
      rw [eDx0, eDx1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aY 0 0) (by decide), fe (aY 0 0) 27 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 27 _ rfl, envT_aY, T.hY0f, hI]
      show (-2 * indepDy a 0 - indepDy a 1) / 3 = _
      rw [eDy0, eDy1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aY 1 0) (by decide), fe (aY 1 0) 28 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 28 _ rfl, envT_aY, T.hY0f, hI]
      show (indepDy a 0 - indepDy a 1) / 3 = _
      rw [eDy0, eDy1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aY 2 0) (by decide), fe (aY 2 0) 29 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m9, kl 29 _ rfl, envT_aY, T.hY0f, hI]
      show (indepDy a 0 + 2 * indepDy a 1) / 3 = _
      rw [eDy0, eDy1]
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aRI 0 0) (by decide), fe (aRI 0 0) 30 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 30 _ rfl, envT_aRI, jrI_zero, hI, div_one]
      show (1 : K) = _
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aRI 1 0) (by decide), fe (aRI 1 0) 31 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 31 _ rfl, envT_aRI, jrI_zero, hI, div_one]
      show a = _
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
    · rw [hg (aRI 2 0) (by decide), fe (aRI 2 0) 32 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide) (by decide), m0, kl 32 _ rfl, envT_aRI, jrI_zero, hI, div_one]
      show -1 - a = _
      simp only [litVal, lev, evL3, evL2, evL1, List.map_cons, List.map_nil]
      push_cast
      ring
  have key := march_link T e' hit hbase
  have fin : ∀ j : ℕ, j < 4 → e' (aF (j + 2)) = 0 → num (aF (j + 2)) = 50 + j →
      aF (j + 2) ∈ gens →
      litVal a (9 * T.q) T.h T.w (unpackLit (FDataIndep.F.getD j (0, []))) = 0 := by
    intro j hj hF hnum hmem
    rw [hg _ hmem, fenv, div_eq_zero_iff] at hF
    have hF' := hF.resolve_right (mval_ne_zero _ _ _ hkv)
    have hfl : flits[j]? = some (scaleQ 9 (unpackLit (FDataIndep.F.getD j (0, [])))) := by
      interval_cases j <;> rfl
    rw [hnum] at hF'
    unfold lkv at hF'
    rw [litAt_of _ _ (prog_big j _ hfl), litVal_scaleQ] at hF'
    push_cast at hF'
    exact hF'
  rw [Elim.IndepData.prof_F m hm2 hm5]
  interval_cases m
  · exact fin 0 (by norm_num) (key 2 (by simp)) (by decide) (by decide)
  · exact fin 1 (by norm_num) (key 3 (by simp)) (by decide) (by decide)
  · exact fin 2 (by norm_num) (key 4 (by simp)) (by decide) (by decide)
  · exact fin 3 (by norm_num) (key 5 (by simp)) (by decide) (by decide)

/-- **Independent profile, from the kernel checks**: the read-back check of the tested relations
and the `27` node runs. -/
theorem indepFVanish_of_checks {recs : List TRec}
    (hR : recsOK (lookI (mkIdx prog)) 12 100000 (List.range 12) num dexp marchItems recs = true)
    (hN : ∀ nn ∈ nodes, okN nn.1 nn.2 = true) : Elim.IndepFVanish K :=
  indepFVanish_of_traces hR fun nn hnn x q hx => checkN_sound (hN nn hnn) x q hx

end Main

end IndepMarch
end RP
end Saari.EqualMass
