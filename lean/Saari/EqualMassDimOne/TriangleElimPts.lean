import Saari.EqualMassDimOne.TriangleElimSplitChk
import Mathlib.LinearAlgebra.Lagrange

/-!
# Equal-Mass, dimension one: the packed resultant from its values at small integers

The resultant `G_j` is a polynomial in `h` of degree at most `dh j` (`Hb_r2`, `Hb_r4`), and so is
`∑ X_k h^k`, where `X_k` is the product of the certified quotient `A_{j,k}` with the boundary powers.
If the two agree at `dh j + 1` integers (`ptC`, one kernel check for each integer), they agree at
`h = 2^(L D)`, so that `Vx = Fast.VF` (`Vx_eq`).  Each value costs a small fraction of the packed
resultant.
-/

namespace Saari.EqualMass
namespace Elim
namespace Split
open RP ElimDet Cert Fast Mem

/-! ### Lengths of the digit lists -/

/-- Every component has `h`-degree at most `d`. -/
def Hb (d : ℕ) (a : List (List Sg)) : Prop := ∀ l ∈ a, l.length ≤ d + 1

lemma length_addl : ∀ x y : List Sg, (addl x y).length = max x.length y.length
  | [], y => by simp [addl]
  | x :: xs, [] => by simp [addl]
  | x :: xs, y :: ys => by
    rw [addl, List.length_cons, length_addl xs ys, List.length_cons, List.length_cons]; omega

lemma length_pmulD : ∀ x y : List Sg, (pmulD x y).length ≤ x.length + y.length - 1
  | [], _ => by simp [pmulD]
  | _ :: _, [] => by simp [pmulD]
  | x :: xs, y :: ys => by
    have := length_pmulD xs (y :: ys)
    rw [pmulD, fsl_eq, List.length_cons, length_addl, List.length_map]
    simp only [List.length_cons] at this ⊢
    omega

namespace Hb
variable {d m n : ℕ} {a b : List (List Sg)}

lemma mono (h : Hb m a) (hd : m ≤ d) : Hb d a := fun l hl => (h l hl).trans (by omega)

lemma getD (h : Hb d a) (i : ℕ) : (a.getD i []).length ≤ d + 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : a[i]? with
  | none => simp
  | some l => exact h l (List.mem_of_getElem? e)

lemma ladd' : ∀ {a b : List (List Sg)}, Hb d a → Hb d b → Hb d (laddH a b)
  | [], b, _, hb => by simpa [laddH] using hb
  | x :: xs, [], ha, _ => by simpa [laddH] using ha
  | x :: xs, y :: ys, ha, hb => by
    intro l hl
    rw [laddH, List.mem_cons] at hl
    rcases hl with rfl | hl
    · rw [length_addl]
      exact max_le (ha x (by simp)) (hb y (by simp))
    · exact ladd' (fun l h => ha l (by simp [h])) (fun l h => hb l (by simp [h])) l hl

lemma neg (h : Hb d a) : Hb d (negH a) := by
  intro l hl
  obtain ⟨l', h', rfl⟩ := List.mem_map.mp hl
  rw [List.length_map]; exact h l' h'

lemma lsub' : ∀ {a b : List (List Sg)}, Hb d a → Hb d b → Hb d (lsubH a b)
  | [], b, _, hb => by rw [lsubH]; exact hb.neg
  | x :: xs, [], ha, _ => by simpa [lsubH] using ha
  | x :: xs, y :: ys, ha, hb => by
    intro l hl
    rw [lsubH, List.mem_cons] at hl
    rcases hl with rfl | hl
    · rw [length_addl, List.length_map]
      exact max_le (ha x (by simp)) (hb y (by simp))
    · exact lsub' (fun l h => ha l (by simp [h])) (fun l h => hb l (by simp [h])) l hl

lemma add (ha : Hb m a) (hb : Hb n b) : Hb (max m n) (laddH a b) :=
  ladd' (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))

lemma sub (ha : Hb m a) (hb : Hb n b) : Hb (max m n) (lsubH a b) :=
  lsub' (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))

lemma mul (Pn : List Sg) (hb : Hb n b) : ∀ {a : List (List Sg)}, Hb m a →
    Hb (m + n) (rmulH Pn a b)
  | [], _ => by intro l hl; simp [rmulH] at hl
  | c :: cs, ha => by
    have hc : c.length ≤ m + 1 := ha c (by simp)
    have ih : Hb (m + n) (rmulH Pn cs b) := mul Pn hb fun l h => ha l (by simp [h])
    simp only [rmulH, fsh_eq, fsl_eq]
    refine ladd' ?_ (ladd' ?_ ?_)
    · intro l hl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      have := hb y hy
      exact (length_pmulD c y).trans (by omega)
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact ih l (List.mem_of_mem_take hl)
    · intro l hl
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hl
      rw [List.length_map]; exact ih.getD _

lemma sg1 (l : List ℤ) : Hb 0 (sg1 l) := by
  intro x hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
  simp

end Hb

theorem Hb_r2 (Pn : List Sg) {two a b c b0 b1 b2 : List (List Sg)} (h2 : Hb 0 two) (ha : Hb 1 a)
    (hb : Hb 1 b) (hc : Hb 3 c) (h0 : Hb 3 b0) (h1 : Hb 1 b1) (h2' : Hb 1 b2) :
    Hb 8 (r2 Pn two a b c b0 b1 b2) := by
  simp only [r2, fsh_eq]
  apply Hb.mono
  · repeat' first
      | exact h2 | exact ha | exact hb | exact hc | exact h0 | exact h1 | exact h2'
      | apply Hb.add | apply Hb.sub | apply Hb.mul
  · decide

theorem Hb_r4 (Pn : List Sg) {two a b c b0 b1 b2 b3 b4 : List (List Sg)} (h2 : Hb 0 two)
    (ha : Hb 1 a) (hb : Hb 1 b) (hc : Hb 3 c) (h0 : Hb 5 b0) (h1 : Hb 3 b1) (h2' : Hb 3 b2)
    (h3 : Hb 1 b3) (h4 : Hb 1 b4) : Hb 14 (r4 Pn two a b c b0 b1 b2 b3 b4) := by
  simp only [r4, fsh_eq]
  apply Hb.mono
  · repeat' first
      | exact h2 | exact ha | exact hb | exact hc | exact h0 | exact h1 | exact h2' | exact h3
      | exact h4 | apply Hb.add | apply Hb.sub | apply Hb.mul
  · decide

/-! ### A polynomial is determined by its values -/

open Polynomial in
/-- The polynomial with a given coefficient list. -/
noncomputable def pol : List ℤ → ℤ[X]
  | [] => 0
  | c :: l => C c + X * pol l

lemma eval_pol (x : ℤ) : ∀ l, (pol l).eval x = lev x l
  | [] => by simp [pol, lev]
  | c :: l => by simp [pol, lev, eval_pol x l]

lemma coeff_pol : ∀ (l : List ℤ) (i : ℕ), l.length ≤ i → (pol l).coeff i = 0
  | [], _, _ => by simp [pol]
  | c :: l, 0, h => by simp at h
  | c :: l, i + 1, h => by
    simp only [List.length_cons] at h
    rw [pol, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
      coeff_pol l i (by omega), add_zero]

lemma degree_pol {l : List ℤ} {n : ℕ} (h : l.length ≤ n) : (pol l).degree < n :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun i hi => coeff_pol l i (h.trans hi)

lemma lev_unique {n : ℕ} {p q : List ℤ} (hp : p.length ≤ n) (hq : q.length ≤ n) (s : Finset ℤ)
    (hs : n ≤ s.card) (h : ∀ x ∈ s, lev x p = lev x q) (B : ℤ) : lev B p = lev B q := by
  have hs' : (n : WithBot ℕ) ≤ s.card := by exact_mod_cast hs
  have : pol p = pol q := Polynomial.eq_of_degrees_lt_of_eval_finset_eq s
    ((degree_pol hp).trans_le hs') ((degree_pol hq).trans_le hs')
    fun x hx => by rw [eval_pol, eval_pol, h x hx]
  rw [← eval_pol, ← eval_pol, this]

/-! ### Sums `∑ a_k x^k` of component lists -/

def hornK (x : ℤ) : List (List ℤ) → List ℤ
  | [] => []
  | a :: l => ladd a (lsmul x (hornK x l))

lemma getD_laddZ : ∀ (a b : List ℤ) (i : ℕ), (ladd a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], b, i => by simp [ladd]
  | x :: xs, [], i => by simp [ladd]
  | x :: xs, y :: ys, 0 => by simp [ladd]
  | x :: xs, y :: ys, i + 1 => by simpa [ladd] using getD_laddZ xs ys i

lemma getD_lsmulZ (c : ℤ) : ∀ (l : List ℤ) (i : ℕ), (lsmul c l).getD i 0 = c * l.getD i 0
  | [], i => by simp [lsmul]
  | x :: xs, 0 => by simp [lsmul]
  | x :: xs, i + 1 => by simpa [lsmul] using getD_lsmulZ c xs i

lemma getD_hornK (x : ℤ) (i : ℕ) : ∀ l, (hornK x l).getD i 0 = lev x (l.map fun a => a.getD i 0)
  | [] => by simp [hornK, lev]
  | a :: l => by rw [hornK, getD_laddZ, getD_lsmulZ, getD_hornK x i l, List.map_cons, lev]

lemma length_laddZ : ∀ a b : List ℤ, (ladd a b).length = max a.length b.length
  | [], b => by simp [ladd]
  | x :: xs, [] => by simp [ladd]
  | x :: xs, y :: ys => by
    rw [ladd, List.length_cons, length_laddZ xs ys, List.length_cons, List.length_cons]; omega

lemma length_hornK (x y : ℤ) : ∀ l, (hornK x l).length = (hornK y l).length
  | [] => rfl
  | a :: l => by
    simp only [hornK, length_laddZ, lsmul, List.length_map, length_hornK x y l]

/-- `hornK` on digit lists. -/
def hornH (x : Sg) : List (List (List Sg)) → List (List Sg)
  | [] => []
  | a :: l => fsh (hornH x l) fun r => laddH a (r.map fun c => c.map x.mul)

lemma Vh_hornH (B : ℤ) (x : Sg) : ∀ l : List (List ℤ),
    Vh B (hornH x (l.map sg1)) = hornK x.val l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, hornH, fsh_eq, Vh_laddH, Vh_sg1, hornK, ← Vh_hornH B x l]
    congr 1
    simp only [Vh, lsmul, List.map_map]
    exact List.map_congr_left fun c _ => vl_map_mul B x c

/-- `hornK (2^w)` by shifts. -/
def hornZ (w : ℕ) : List (List ℤ) → List ℤ
  | [] => []
  | [a] => a
  | a :: b :: l => ladd a ((hornZ w (b :: l)).map fun c => shZ c w)

lemma hornZ_eq (w : ℕ) : ∀ l, hornZ w l = hornK ((2 ^ w : ℕ) : ℤ) l
  | [] => rfl
  | [a] => by
    show a = ladd a []
    cases a <;> rfl
  | a :: b :: l => by
    rw [hornZ, hornK, hornZ_eq w (b :: l)]
    congr 1
    exact List.map_congr_left fun c _ => by rw [shZ_eq, mul_comm]

section Defs
variable (Pr : Prof) (X : IX) (Y : FX)

/-! ### Values of the resultant -/

/-- Value of a digit list at `x`. -/
def vlX (x : Sg) : List Sg → Sg
  | [] => .p 0
  | [a] => a
  | a :: b :: l => fs (vlX x (b :: l)) fun r => a.add (x.mul r)

lemma val_vlX (x : Sg) : ∀ l, (vlX x l).val = vl x.val l
  | [] => by simp [vlX, Sg.val]
  | [a] => by simp [vlX]
  | a :: b :: l => by
    rw [vlX, fs_eq, Sg.val_add, Sg.val_mul, val_vlX x (b :: l), vl_cons _ a]

/-- The leaf `lfH` at `h = x`. -/
def lfX (x : Sg) (m i : ℕ) : List (List Sg) := (lfH Pr Y m i).map fun l => [vlX x l]

lemma Vh_lfX (B : ℤ) (x : Sg) (m i : ℕ) : Vh B (lfX Pr Y x m i) = Vh x.val (lfH Pr Y m i) := by
  simp only [Vh, lfX, List.map_map]
  exact List.map_congr_left fun l _ => by simp [val_vlX]

/-- The resultant at `h = x`. -/
def PX (x : Sg) (j : ℕ) : List (List Sg) :=
  if j = 3 then
    r2 (ngP Pr.P) (sg1 (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z) (lfX Pr Y x 2 2)
      (lfX Pr Y x 2 1) (lfX Pr Y x 2 0) (lfX Pr Y x 3 0) (lfX Pr Y x 3 1) (lfX Pr Y x 3 2)
  else
    r4 (ngP Pr.P) (sg1 (slowLeaf [[[[2]]]] : EA Pr.P Pr.L Pr.D Pr.H).z) (lfX Pr Y x 2 2)
      (lfX Pr Y x 2 1) (lfX Pr Y x 2 0) (lfX Pr Y x j 0) (lfX Pr Y x j 1) (lfX Pr Y x j 2)
      (lfX Pr Y x j 3) (lfX Pr Y x j 4)

lemma Vh_PX (B : ℤ) (x : Sg) (j : ℕ) : Vh B (PX Pr Y x j) = Vh x.val (VH Pr Y j) := by
  unfold PX VH
  split_ifs
  · simp only [r2, fsh_eq, Vh_rmulH, Vh_laddH, Vh_lsubH, Vh_lfX, Vh_sg1]
  · simp only [r4, fsh_eq, Vh_rmulH, Vh_laddH, Vh_lsubH, Vh_lfX, Vh_sg1]

/-! ### The products `X_k` and the check at one integer -/

/-- `X_k`, the product of the quotient `A_{j,k}` with the boundary powers. -/
def XTk (T : List (List (List ℤ))) (j k : ℕ) : List ℤ :=
  fcl (32 * k + 2 ^ 23) (X.az j k [] []) fun az => (xzS Pr T j k Pr.N 0 az).getD Pr.N []

def XT (j : ℕ) : List (List ℤ) :=
  (List.range (Pr.dh j + 1)).map fun k => XTk Pr X (TzAllS Pr X) j k

/-- `G_j = ∑ X_k h^k` at `h = x`. -/
def ptC (j : ℕ) (x : ℤ) : Bool :=
  decide ((PX Pr Y (Sg.ofZ x) j).map (vlZ 0) =
    (hornH (Sg.ofZ x) ((XT Pr X j).map sg1)).map (vlZ 0))

/-- The packed resultant from the products `X_k`. -/
def Vx (j : ℕ) : List ℤ := hornZ (Pr.L * Pr.D) (XT Pr X j)

/-- The leaves have `h`-degree at most `d`. -/
def lenOK (m i d : ℕ) : Bool := (Y.pl m).2.all fun rows => Nat.ble (rows.getD i []).length (d + 1)

lemma Hb_lfH {m i d : ℕ} (h : lenOK Y m i d = true) : Hb d (lfH Pr Y m i) := by
  unfold lfH
  split_ifs
  · intro l hl
    obtain ⟨rows, hr, rfl⟩ := List.mem_map.mp hl
    rw [List.length_map]
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h rows hr)
  · intro l hl; simp at hl

/-- Degrees of the leaves. -/
def lenC (j : ℕ) : Bool :=
  lenOK Y 2 0 3 && lenOK Y 2 1 1 && lenOK Y 2 2 1 &&
  bif Nat.beq j 3 then
    Nat.beq (Pr.dh j) 8 && lenOK Y 3 0 3 && lenOK Y 3 1 1 && lenOK Y 3 2 1
  else
    Nat.beq (Pr.dh j) 14 && lenOK Y j 0 5 && lenOK Y j 1 3 && lenOK Y j 2 3 && lenOK Y j 3 1 &&
      lenOK Y j 4 1

end Defs

section Sound
variable {Pr : Prof} {X : IX} {Y : FX}

lemma Hb_VH {j : ℕ} (h : lenC Pr Y j = true) : Hb (Pr.dh j) (VH Pr Y j) := by
  unfold lenC at h
  unfold VH
  by_cases hj : j = 3
  · subst hj
    simp only [Bool.and_eq_true, show Nat.beq 3 3 = true from rfl, Bool.cond_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
    rw [ite_eq_left rfl, Nat.eq_of_beq_eq_true h3]
    exact Hb_r2 _ (Hb.sg1 _) (Hb_lfH Pr Y h2) (Hb_lfH Pr Y h1) (Hb_lfH Pr Y h0)
      (Hb_lfH Pr Y h4) (Hb_lfH Pr Y h5) (Hb_lfH Pr Y h6)
  · have hj' : Nat.beq j 3 = false := by
      cases e : Nat.beq j 3
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hj
    simp only [Bool.and_eq_true, hj', Bool.cond_false] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    rw [ite_eq_right hj, Nat.eq_of_beq_eq_true h3]
    exact Hb_r4 _ (Hb.sg1 _) (Hb_lfH Pr Y h2) (Hb_lfH Pr Y h1) (Hb_lfH Pr Y h0)
      (Hb_lfH Pr Y h4) (Hb_lfH Pr Y h5) (Hb_lfH Pr Y h6) (Hb_lfH Pr Y h7) (Hb_lfH Pr Y h8)

lemma ptC_spec {j : ℕ} {x : ℤ} (h : ptC Pr X Y j x = true) :
    Vh x (VH Pr Y j) = hornK x (XT Pr X j) := by
  have e : ∀ a : List (List Sg), a.map (vlZ 0) = Vh ((2 ^ 0 : ℕ) : ℤ) a := fun a =>
    List.map_congr_left fun l _ => vlZ_eq 0 l
  have h' := of_decide_eq_true h
  rwa [e, e, Vh_PX, Vh_hornH, Sg.val_ofZ] at h'

/-- **The packed resultant from its values at `dh j + 1` integers.** -/
theorem Vx_eq {j : ℕ} (hl : lenC Pr Y j = true) (s : Finset ℤ) (hs : Pr.dh j + 1 ≤ s.card)
    (h : ∀ x ∈ s, ptC Pr X Y j x = true) : Vx Pr X j = VF Pr Y j := by
  have hb := Hb_VH hl
  have hv : VF Pr Y j = Vh ((2 ^ (Pr.L * Pr.D) : ℕ) : ℤ) (VH Pr Y j) := by
    rw [← VS_eq]; exact List.map_congr_left fun l _ => vlZ_eq _ l
  rw [hv, Vx, hornZ_eq]
  generalize ((2 ^ (Pr.L * Pr.D) : ℕ) : ℤ) = B
  obtain ⟨x0, hx0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have hlen : (hornK B (XT Pr X j)).length = (Vh B (VH Pr Y j)).length := by
    rw [length_hornK B x0, ← ptC_spec (h x0 hx0)]; simp [Vh]
  have key : ∀ i, (hornK B (XT Pr X j)).getD i 0 = (Vh B (VH Pr Y j)).getD i 0 := by
    intro i
    rw [getD_hornK, getD_Vh, vl]
    refine lev_unique (n := Pr.dh j + 1) ?_ ?_ s hs (fun x hx => ?_) B
    · simp [XT]
    · rw [List.length_map]; exact hb.getD i
    · rw [← getD_hornK, ← ptC_spec (h x hx), getD_Vh, vl]
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have := key i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

end Sound

end Split
end Elim
end Saari.EqualMass
