import Saari.EqualMassDimOne.TriangleRPCheck

/-!
# Equal-Mass: a kernel-friendly driver for the `R_P` program checker (`0 sorry`)

`checkF` computes the same checks as `RP.check` with a register store that is read in
`O(128)` kernel steps (blocks of `128` registers, newest first), with core integer comparisons
in the literal tests and with the digit test of a quotient done by one mask on a biased natural
number (`chkM`; the balanced splitting of `chk` costs the kernel a long division by
`2 ^ (L * 2 ^ j)` at every node and a recursion over all digits).  `check_of_checkF` reduces it to `RP.check`, so that
`check_sound` applies unchanged.
-/

namespace Saari.EqualMass
namespace RP

/-! ## The block store -/

section Store
variable {V : Type}

/-- Read register `i` of a store with `n` registers: `cur` holds the last `c` registers and
`blks` the completed blocks, everything newest first. -/
def getF (d : V) (n c : ℕ) (cur : List V) (blks : List (List V)) (i : ℕ) : V :=
  if i < n then
    if n - 1 - i < c then cur.getD (n - 1 - i) d
    else (blks.getD ((n - 1 - i - c) / 128) []).getD ((n - 1 - i - c) % 128) d
  else d

structure SInv (acc : List V) (n c : ℕ) (cur : List V) (blks : List (List V)) : Prop where
  hn : n = acc.length
  hc : c = cur.length
  hrev : cur ++ blks.flatten = acc.reverse
  hblk : ∀ b ∈ blks, b.length = 128

lemma SInv_nil : SInv ([] : List V) 0 0 [] [] := ⟨rfl, rfl, rfl, by simp⟩

lemma getD_flatten_uniform (d : V) : ∀ (blks : List (List V)), (∀ b ∈ blks, b.length = 128) →
    ∀ p, blks.flatten.getD p d = (blks.getD (p / 128) []).getD (p % 128) d
  | [], _, p => by simp
  | b :: bs, h, p => by
    have hb : b.length = 128 := h b (by simp)
    have ih := getD_flatten_uniform d bs (fun b' hb' => h b' (by simp [hb']))
    rw [List.flatten_cons]
    by_cases hp : p < 128
    · have h1 : p / 128 = 0 := by omega
      have h2 : p % 128 = p := by omega
      rw [h1, h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : p < b.length),
        List.getElem?_cons_zero, Option.getD_some]
    · have h1 : p / 128 = (p - 128) / 128 + 1 := by omega
      have h2 : p % 128 = (p - 128) % 128 := by omega
      have h3 := ih (p - 128)
      rw [h1, h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega : b.length ≤ p), hb] at h3 ⊢
      exact h3

lemma getF_eq {acc : List V} {n c : ℕ} {cur : List V} {blks : List (List V)}
    (h : SInv acc n c cur blks) (d : V) (i : ℕ) : getF d n c cur blks i = acc.getD i d := by
  obtain ⟨hn, hc, hrev, hblk⟩ := h
  unfold getF
  by_cases hi : i < n
  · rw [ite_eq_left hi]
    have key : acc.getD i d = (cur ++ blks.flatten).getD (n - 1 - i) d := by
      rw [hrev]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_reverse (by omega)]
      congr 2
      omega
    rw [key]
    by_cases hp : n - 1 - i < c
    · rw [ite_eq_left hp]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : n - 1 - i < cur.length)]
    · rw [ite_eq_right hp, ← getD_flatten_uniform d blks hblk]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : cur.length ≤ n - 1 - i), hc]
  · rw [ite_eq_right hi]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : acc.length ≤ i),
      Option.getD_none]

lemma SInv_push {acc : List V} {n c : ℕ} {cur : List V} {blks : List (List V)}
    (h : SInv acc n c cur blks) (v : V) :
    SInv (acc ++ [v]) (n + 1) (c + 1) (v :: cur) blks := by
  obtain ⟨hn, hc, hrev, hblk⟩ := h
  exact ⟨by simp [hn], by simp [hc], by simp [← hrev], hblk⟩

lemma SInv_roll {acc : List V} {n c : ℕ} {cur : List V} {blks : List (List V)}
    (h : SInv acc n c cur blks) (v : V) (hc' : c + 1 = 128) :
    SInv (acc ++ [v]) (n + 1) 0 [] ((v :: cur) :: blks) := by
  obtain ⟨hn, hc, hrev, hblk⟩ := h
  refine ⟨by simp [hn], rfl, by simp [← hrev], ?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · simp [← hc, hc']
  · exact hblk b hb

end Store

/-! ## Core comparisons -/

def absLe (x M : ℤ) : Bool := decide (-M ≤ x) && decide (x ≤ M)

lemma absLe_eq (x M : ℤ) : absLe x M = decide (|x| ≤ M) := by
  unfold absLe
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr abs_le.symm

def chkF (L D H dq dh dt : ℕ) (M : ℤ) : ℤ → ℕ → ℕ → Bool
  | x, s, 0 => decide (x = 0) || (inBox D H dq dh dt s && absLe x M)
  | x, s, j + 1 => decide (x = 0) ||
      (chkF L D H dq dh dt M (Int.bmod x (2 ^ (L * 2 ^ j))) s j &&
       chkF L D H dq dh dt M (Int.bdiv x (2 ^ (L * 2 ^ j))) (s + 2 ^ j) j)

lemma chkF_eq (L D H dq dh dt : ℕ) (M : ℤ) : ∀ (j : ℕ) (x : ℤ) (s : ℕ),
    chkF L D H dq dh dt M x s j = chk L D H dq dh dt M x s j
  | 0, x, s => by simp only [chkF, chk, absLe_eq]
  | j + 1, x, s => by simp only [chkF, chk, chkF_eq L D H dq dh dt M j]

def iabs (c : ℤ) : ℤ := if 0 ≤ c then c else -c

lemma iabs_eq (c : ℤ) : iabs c = |c| := by
  unfold iabs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (not_le.mp h)).symm

def zmaxF (l : List ℤ) : ℤ := l.foldr (fun a b => if a ≤ b then b else a) 0

lemma zmaxF_eq (l : List ℤ) : zmaxF l = zmax l := by
  unfold zmaxF zmax
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, ih, max_def]

def litMF (a : Lit) : ℤ :=
  zmaxF (a.map fun rows => zmaxF (rows.map fun r => zmaxF (r.map fun row =>
    zmaxF (row.map iabs))))

lemma litMF_eq (a : Lit) : litMF a = litM a := by
  unfold litMF litM
  simp only [zmaxF_eq]
  have : iabs = fun c : ℤ => |c| := funext iabs_eq
  rw [this]

def rowsOKF (dq dh : ℕ) (M : ℤ) (rows : List (List (List ℤ))) : Bool :=
  rows.all (fun r => decide (r.length ≤ dh) && r.all (fun row =>
    decide (row.length ≤ dq) && row.all (fun c => absLe c M)))

lemma rowsOKF_eq (dq dh : ℕ) (M : ℤ) (rows : List (List (List ℤ))) :
    rowsOKF dq dh M rows = rowsOK dq dh M rows := by
  unfold rowsOKF rowsOK
  simp only [absLe_eq]

def litOKF (D : ℕ) (a : Lit) : Bool :=
  decide (litQ a ≤ D) && a.all (fun rows => decide (rows.length ≤ litT a) &&
    rowsOKF (litQ a) (litH a) (litMF a) rows)

lemma litOKF_eq (D : ℕ) (a : Lit) : litOKF D a = litOK D a := by
  unfold litOKF litOK
  simp only [rowsOKF_eq, litMF_eq]

def litBndF (D : ℕ) (a : Lit) : Bnd := ⟨litQ a, D * litH a, litT a, litMF a⟩

lemma litBndF_eq (D : ℕ) (a : Lit) : litBndF D a = litBnd D a := by
  unfold litBndF litBnd
  rw [litMF_eq]

/-! ## Balanced splitting -/

/-- A value passing `chk` is smaller than half the modulus of its level. -/
lemma chk_bound {L D H dq dh dt : ℕ} {M : ℤ} (hM : 2 * M < 2 ^ L) :
    ∀ (j : ℕ) (x : ℤ) (s : ℕ), chk L D H dq dh dt M x s j = true →
      2 * |x| < ((2 ^ (L * 2 ^ j) : ℕ) : ℤ)
  | 0, x, s, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [pow_zero, mul_one]
    push_cast
    rcases h with rfl | ⟨_, h⟩
    · simp
    · linarith
  | j + 1, x, s, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h1, h2⟩
    · simp
    · have b1 := chk_bound hM j _ _ h1
      have b2 := chk_bound hM j _ _ h2
      have hx := Int.bmod_add_bdiv x (2 ^ (L * 2 ^ j))
      set m : ℤ := ((2 ^ (L * 2 ^ j) : ℕ) : ℤ) with hm
      have hm2 : ((2 ^ (L * 2 ^ (j + 1)) : ℕ) : ℤ) = m * m := by
        rw [hm, ← Nat.cast_mul, ← pow_add]; congr 2; ring
      rw [hm2]
      have hm0 : 0 ≤ m := by positivity
      have hax : |x| ≤ |Int.bmod x (2 ^ (L * 2 ^ j))| + m * |Int.bdiv x (2 ^ (L * 2 ^ j))| := by
        conv_lhs => rw [← hx]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hm0]
      nlinarith [abs_nonneg (Int.bmod x (2 ^ (L * 2 ^ j))), abs_nonneg (Int.bdiv x (2 ^ (L * 2 ^ j)))]

lemma bmod_bdiv_unique (m : ℕ) (r q : ℤ) (h : 2 * |r| < (m : ℤ)) :
    Int.bmod (r + m * q) m = r ∧ Int.bdiv (r + m * q) m = q := by
  have hr := abs_lt.mp (show |r| < (m : ℤ) - |r| by linarith)
  have hm : (0 : ℤ) < m := by linarith [abs_nonneg r]
  have h1 : Int.bmod (r + m * q) m = r := by
    rw [Int.add_mul_bmod_self_left]
    exact Int.bmod_eq_of_le_mul_two (by linarith [neg_abs_le r, abs_nonneg r, le_abs_self r])
      (by linarith [le_abs_self r])
  refine ⟨h1, ?_⟩
  have h2 := Int.bmod_add_bdiv (r + m * q) m
  rw [h1] at h2
  exact mul_left_cancel₀ hm.ne' (by linarith)

/-! ## The digit test by one mask

`chkM` adds the bias `2 ^ t` to every digit of the box and compares the result with the mask
that has the `t + 1` low bits of every digit of the box set: a constant number of long
operations instead of a recursion over the digits. -/

section Mask
open Finset

/-- `∑ i < n, b ^ i`. -/
def geomN (b n : ℕ) : ℕ := (b ^ n - 1) / (b - 1)

/-- `∑ B ^ s` over the slots `s` of the box `(dq, dh, dt)`, `B = 2 ^ L`. -/
def boxR (L D H dq dh dt : ℕ) : ℕ :=
  geomN (2 ^ L) dq * geomN (2 ^ (L * D)) dh * geomN (2 ^ (L * (D * H))) dt

def chkM (L D H dq dh dt : ℕ) (M x : ℤ) (J : ℕ) : Bool :=
  decide (1 ≤ L) && decide (1 ≤ M) && decide (2 * M < 2 ^ L) && decide (0 < D) && decide (0 < H) &&
    decide (dq ≤ D) && decide (dh ≤ H) && Nat.ble (dt * H * D) (2 ^ J) &&
    decide (0 ≤ x + ((boxR L D H dq dh dt <<< Nat.log2 M.toNat : ℕ) : ℤ)) &&
    Nat.beq ((x + ((boxR L D H dq dh dt <<< Nat.log2 M.toNat : ℕ) : ℤ)).toNat &&&
        ((2 ^ (Nat.log2 M.toNat + 1) - 1) * boxR L D H dq dh dt))
      (x + ((boxR L D H dq dh dt <<< Nat.log2 M.toNat : ℕ) : ℤ)).toNat

/-- The base-`b` digit. -/
def dg (b y s : ℕ) : ℕ := y / b ^ s % b

lemma dg_succ (b y s : ℕ) : dg b y (s + 1) = dg b (y / b) s := by
  unfold dg
  rw [pow_succ', Nat.div_div_eq_div_mul]

lemma dg_expand (b : ℕ) (hb : 0 < b) : ∀ (n y : ℕ), y < b ^ n →
    y = ∑ s ∈ range n, dg b y s * b ^ s
  | 0, y, h => by simp at h; simp [h]
  | n + 1, y, h => by
    have h' : y / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact h
    have ih := dg_expand b hb n (y / b) h'
    rw [sum_range_succ']
    simp only [dg_succ, pow_succ, ← mul_assoc, ← sum_mul, ← ih]
    simp only [dg, pow_zero, Nat.div_one, mul_one]
    exact (Nat.div_add_mod' y b).symm

lemma sum_lt_pow (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ s < n, f s < b) →
    ∑ i ∈ range n, f i * b ^ i < b ^ n
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    rw [sum_range_succ, pow_succ]
    have h1 := sum_lt_pow b n f (fun s hs => hf s (Nat.lt_succ_of_lt hs))
    have h2 : f n * b ^ n ≤ (b - 1) * b ^ n :=
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hf n (Nat.lt_succ_self n)))
    have hb : 0 < b := Nat.zero_lt_of_lt (hf n (Nat.lt_succ_self n))
    calc ∑ i ∈ range n, f i * b ^ i + f n * b ^ n < b ^ n + (b - 1) * b ^ n :=
          Nat.add_lt_add_of_lt_of_le h1 h2
      _ = b ^ n * b := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring

lemma dg_sum (b : ℕ) (hb : 1 < b) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ s < n, f s < b) → ∀ s,
    dg b (∑ i ∈ range n, f i * b ^ i) s = if s < n then f s else 0
  | 0, f, _, s => by simp [dg]
  | n + 1, f, hf, s => by
    have hdiv : (∑ i ∈ range (n + 1), f i * b ^ i) / b = ∑ i ∈ range n, f (i + 1) * b ^ i := by
      rw [sum_range_succ']
      simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (hf 0 (by omega)),
        zero_add]
    cases s with
    | zero =>
      simp only [dg, pow_zero, Nat.div_one, Nat.zero_lt_succ, ite_true]
      rw [sum_range_succ']
      simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ s =>
      rw [dg_succ, hdiv, dg_sum b hb n (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega)) s]
      simp only [Nat.succ_lt_succ_iff]

lemma dg_and (L y a s : ℕ) : dg (2 ^ L) (y &&& a) s = dg (2 ^ L) y s &&& dg (2 ^ L) a s := by
  unfold dg
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma sum_range_mul' (m n : ℕ) (g : ℕ → ℕ) :
    ∑ s ∈ range (m * n), g s = ∑ i ∈ range m, ∑ j ∈ range n, g (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma sum_range_ite (D dq : ℕ) (h : dq ≤ D) (g : ℕ → ℕ) :
    ∑ q ∈ range D, (if q < dq then g q else 0) = ∑ q ∈ range dq, g q := by
  rw [← sum_subset (range_mono h) (fun x _ hx => by
    rw [ite_eq_right (by simpa using hx)])]
  exact sum_congr rfl fun x hx => by rw [ite_eq_left (by simpa using hx)]

lemma geomN_eq (b n : ℕ) (hb : 2 ≤ b) : geomN b n = ∑ i ∈ range n, b ^ i :=
  (Nat.geomSum_eq hb n).symm

lemma inBox_idx {D H dq dh dt w h q : ℕ} (hw : w < dt) (hh : h < H) (hq : q < D) :
    inBox D H dq dh dt ((w * H + h) * D + q) = (decide (q < dq) && decide (h < dh)) := by
  have hD : 0 < D := Nat.zero_lt_of_lt hq
  have hH : 0 < H := Nat.zero_lt_of_lt hh
  have e1 : ((w * H + h) * D + q) % D = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have e2 : ((w * H + h) * D + q) / D = w * H + h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hq, zero_add]
  have e3 : (w * H + h) % H = h := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
  have e4 : ((w * H + h) * D + q) / (D * H) = w := by
    rw [← Nat.div_div_eq_div_mul, e2, Nat.add_comm, Nat.add_mul_div_right _ _ hH,
      Nat.div_eq_of_lt hh, zero_add]
  simp only [inBox, e1, e2, e3, e4, hw, decide_true, Bool.and_true]

/-- The box sum in flat form. -/
lemma boxR_eq {L D H dq dh dt : ℕ} (hL : 1 ≤ L) (hD : 0 < D) (hH : 0 < H) (hq : dq ≤ D)
    (hh : dh ≤ H) :
    boxR L D H dq dh dt =
      ∑ s ∈ range (dt * H * D), (if inBox D H dq dh dt s then 1 else 0) * (2 ^ L) ^ s := by
  have two : ∀ k, 1 ≤ k → 2 ≤ 2 ^ k := fun k hk => by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [sum_range_mul', sum_range_mul']
  have step : ∀ w ∈ range dt, ∑ h ∈ range H, ∑ q ∈ range D,
      (if inBox D H dq dh dt ((w * H + h) * D + q) then 1 else 0) * (2 ^ L) ^ ((w * H + h) * D + q) =
      geomN (2 ^ L) dq * geomN (2 ^ (L * D)) dh * (2 ^ (L * (D * H))) ^ w := by
    intro w hw
    have hw' : w < dt := by simpa using hw
    have inner : ∀ h ∈ range H, ∑ q ∈ range D,
        (if inBox D H dq dh dt ((w * H + h) * D + q) then 1 else 0) *
          (2 ^ L) ^ ((w * H + h) * D + q) =
        if h < dh then geomN (2 ^ L) dq * (2 ^ (L * D)) ^ h * (2 ^ (L * (D * H))) ^ w else 0 := by
      intro h hh'
      have hh'' : h < H := by simpa using hh'
      by_cases c : h < dh
      · rw [ite_eq_left c, geomN_eq _ _ (two L hL), sum_mul, sum_mul, ← sum_range_ite D dq hq]
        refine sum_congr rfl fun q hq' => ?_
        rw [inBox_idx hw' hh'' (by simpa using hq')]
        by_cases cq : q < dq
        · simp only [cq, c, decide_true, Bool.and_self, ite_true, one_mul]
          simp only [← pow_mul, ← pow_add]
          congr 1; ring
        · simp [cq]
      · rw [ite_eq_right c]
        refine sum_eq_zero fun q hq' => ?_
        rw [inBox_idx hw' hh'' (by simpa using hq')]
        simp [c]
    rw [sum_congr rfl inner, sum_range_ite H dh hh, geomN_eq _ dh (two (L * D) (Nat.mul_pos hL hD)),
      mul_sum, sum_mul]
  rw [sum_congr rfl step, ← mul_sum,
    ← geomN_eq _ dt (two (L * (D * H)) (Nat.mul_pos hL (Nat.mul_pos hD hH)))]
  rfl

/-- Completeness of `chk` on digit sums. -/
lemma chk_complete {L D H dq dh dt : ℕ} {M : ℤ} (hM : 2 * M < 2 ^ L) (c : ℕ → ℤ)
    (hc : ∀ s, c s = 0 ∨ (inBox D H dq dh dt s = true ∧ |c s| ≤ M)) : ∀ (j s : ℕ),
    chk L D H dq dh dt M (∑ i ∈ range (2 ^ j), c (s + i) * ((2 ^ L : ℕ) : ℤ) ^ i) s j = true
  | 0, s => by
    simp only [pow_zero, range_one, sum_singleton, add_zero, mul_one, chk, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact hc s
  | j + 1, s => by
    have i1 := chk_complete hM c hc j s
    have i2 := chk_complete hM c hc j (s + 2 ^ j)
    have b1 := chk_bound hM j _ _ i1
    set lo : ℤ := ∑ i ∈ range (2 ^ j), c (s + i) * ((2 ^ L : ℕ) : ℤ) ^ i with hlo
    set hi : ℤ := ∑ i ∈ range (2 ^ j), c (s + 2 ^ j + i) * ((2 ^ L : ℕ) : ℤ) ^ i with hhi
    have hx : ∑ i ∈ range (2 ^ (j + 1)), c (s + i) * ((2 ^ L : ℕ) : ℤ) ^ i =
        lo + ((2 ^ (L * 2 ^ j) : ℕ) : ℤ) * hi := by
      rw [pow_succ, mul_two, sum_range_add, hhi, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      push_cast
      rw [pow_add, ← pow_mul, add_assoc]; ring
    obtain ⟨e1, e2⟩ := bmod_bdiv_unique (2 ^ (L * 2 ^ j)) lo hi b1
    rw [hx]
    simp only [chk, e1, e2, i1, i2, Bool.and_self, Bool.or_true]

theorem chk_of_chkM {L D H dq dh dt : ℕ} {M x : ℤ} {J : ℕ}
    (h : chkM L D H dq dh dt M x J = true) : chk L D H dq dh dt M x 0 J = true := by
  simp only [chkM, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hM1⟩, hM⟩, hD⟩, hH⟩, hq⟩, hh⟩, hJ⟩, hx⟩, hand⟩ := h
  have hand := Nat.eq_of_beq_eq_true hand
  set t := Nat.log2 M.toNat with ht
  set R := boxR L D H dq dh dt with hR
  set N := dt * H * D with hN
  set B := 2 ^ L with hB
  set y := (x + ((R <<< t : ℕ) : ℤ)).toNat with hy
  have hyx : (y : ℤ) = x + ((R <<< t : ℕ) : ℤ) := Int.toNat_of_nonneg hx
  -- the bias and the bounds
  have hMn : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (by linarith)
  have hMn1 : M.toNat ≠ 0 := by omega
  have hβ : 2 ^ t ≤ M.toNat := Nat.log2_self_le hMn1
  have hβB : 2 ^ (t + 1) ≤ B := by
    have : ((2 ^ (t + 1) : ℕ) : ℤ) < ((2 ^ (L + 1) : ℕ) : ℤ) := by
      have : ((2 ^ t : ℕ) : ℤ) ≤ M := by rw [← hMn]; exact_mod_cast hβ
      push_cast; rw [pow_succ, pow_succ]; linarith
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by exact_mod_cast this)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB1 : 1 < B := by
    calc 1 < 2 ^ (t + 1) := Nat.one_lt_two_pow (by omega)
      _ ≤ B := hβB
  set ind : ℕ → ℕ := fun s => if inBox D H dq dh dt s then 1 else 0 with hind
  have hRs : R = ∑ s ∈ range N, ind s * B ^ s := boxR_eq hL hD hH hq hh
  set a := 2 ^ (t + 1) - 1 with ha
  have haB : a < B := by omega
  have hind1 : ∀ s, ind s ≤ 1 := fun s => by simp only [hind]; split <;> simp
  have hallow : a * R = ∑ s ∈ range N, (a * ind s) * B ^ s := by
    rw [hRs, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hfa : ∀ s < N, a * ind s < B := fun s _ =>
    calc a * ind s ≤ a * 1 := Nat.mul_le_mul_left a (hind1 s)
      _ = a := mul_one a
      _ < B := haB
  -- digits of `y`
  have hdy : ∀ s, dg B y s ≤ if s < N then a * ind s else 0 := by
    intro s
    rw [← dg_sum B hB1 N (fun s => a * ind s) hfa s, ← hallow]
    have := dg_and L y (a * R) s
    rw [hand] at this
    rw [this]
    exact Nat.and_le_right
  have hyN : y < B ^ N := by
    have h1 : y ≤ a * R := by rw [← hand]; exact Nat.and_le_right
    exact lt_of_le_of_lt h1 (hallow ▸ sum_lt_pow B N _ hfa)
  have hyE := dg_expand B (by omega) N y hyN
  -- the coefficients
  set c : ℕ → ℤ := fun s => if s < N then (dg B y s : ℤ) - ((2 ^ t * ind s : ℕ) : ℤ) else 0 with hc
  have hxc : x = ∑ i ∈ range (2 ^ J), c (0 + i) * ((2 ^ L : ℕ) : ℤ) ^ i := by
    have hx' : x = (y : ℤ) - ((R <<< t : ℕ) : ℤ) := by linarith
    rw [hx', Nat.shiftLeft_eq, hRs, sum_mul]
    conv_lhs => rw [hyE]
    push_cast
    rw [← sum_sub_distrib, ← sum_subset (range_mono hJ) (fun s _ hs => by
      simp only [zero_add, hc, ite_eq_right (by simpa using hs : ¬ s < N), zero_mul])]
    refine sum_congr rfl fun s hs => ?_
    simp only [zero_add, hc, ite_eq_left (by simpa using hs : s < N), hB]
    push_cast; ring
  have hcs : ∀ s, c s = 0 ∨ (inBox D H dq dh dt s = true ∧ |c s| ≤ M) := by
    intro s
    by_cases hs : s < N
    · have hd := hdy s
      rw [ite_eq_left hs] at hd
      simp only [hc, ite_eq_left hs]
      by_cases hb : inBox D H dq dh dt s = true
      · right
        refine ⟨hb, ?_⟩
        simp only [hind, hb, ite_true, mul_one] at hd ⊢
        rw [abs_le]
        have h1 : ((dg B y s : ℕ) : ℤ) ≤ 2 * ((2 ^ t : ℕ) : ℤ) - 1 := by
          have hp : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
          have hd' : dg B y s ≤ 2 ^ (t + 1) - 1 := hd
          have : dg B y s + 1 ≤ 2 ^ (t + 1) := by omega
          have : ((dg B y s + 1 : ℕ) : ℤ) ≤ ((2 ^ (t + 1) : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at this ⊢; rw [pow_succ] at this; linarith
        have h2 : ((2 ^ t : ℕ) : ℤ) ≤ M := by rw [← hMn]; exact_mod_cast hβ
        constructor <;> linarith [Int.natCast_nonneg (dg B y s)]
      · left
        simp only [hind, hb, Bool.false_eq_true, ite_false, mul_zero] at hd ⊢
        simp [Nat.le_zero.mp hd]
    · left; simp only [hc, ite_eq_right hs]
  rw [hxc]
  exact chk_complete hM c hcs J 0

end Mask

/-! ## The checker over accessors -/

/-- `rmul` with the product of two two-component vectors modulo a quadratic written out
(four long multiplications of the components instead of the Horner scheme). -/
def rmulF {R : Type*} [CommRing R] (Pc : List R) : List R → List R → List R
  | [a0, a1], [b0, b1] =>
    match Pc with
    | [p0, p1] => [a0 * b0 - p0 * (a1 * b1), a0 * b1 + a1 * b0 - p1 * (a1 * b1)]
    | _ => rmul Pc [a0, a1] [b0, b1]
  | a, b => rmul Pc a b

lemma rmulF_eq {R : Type*} [CommRing R] (Pc a b : List R) : rmulF Pc a b = rmul Pc a b := by
  unfold rmulF
  split
  · split
    · simp only [rmul, lsmul, ladd, shiftRed, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, List.take, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
        List.cons.injEq, and_true]
      constructor <;> ring
    · rfl
  · rfl

def stepRg {R : Type*} [CommRing R] (Pc : List R) (litF : Lit → List R) (atomF : ℕ → List R)
    (divF : R → R → R) (g : ℕ → List R) : Ins → List R
  | .lit a => litF a
  | .atom k => atomF k
  | .add i j => ladd (g i) (g j)
  | .sub i j => lsub (g i) (g j)
  | .mul i j => rmulF Pc (g i) (g j)
  | .div i j _ _ _ _ => (g i).map (fun z => divF z ((g j).getD 0 0))
  | .zero _ => []

lemma stepRg_eq {R : Type*} [CommRing R] (Pc : List R) (litF : Lit → List R)
    (atomF : ℕ → List R) (divF : R → R → R) (acc : List (List R)) (ins : Ins) :
    stepRg Pc litF atomF divF (getR acc) ins = stepR Pc litF atomF divF acc ins := by
  cases ins <;> first | rfl | exact rmulF_eq _ _ _

def stepBg (P : List ℤ) (D : ℕ) (atoms : List AtomD) (g : ℕ → Bnd) : Ins → Bnd
  | .lit a => litBndF D a
  | .atom k => atomB D (atoms.getD k default)
  | .add i j => (g i).join (g j)
  | .sub i j => (g i).join (g j)
  | .mul i j => mulB (1 + pmax P) P.length ((g i).prod (g j))
  | .div _ _ dq dh dt M => ⟨dq, D * dh, dt, M⟩
  | .zero _ => B0

lemma stepBg_eq (P : List ℤ) (D : ℕ) (atoms : List AtomD) (accB : List Bnd) (ins : Ins) :
    stepBg P D atoms (getB accB) ins = stepB P D atoms accB ins := by
  cases ins <;> first | rfl | exact litBndF_eq D _

def chkInsg (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (gz : ℕ → List ℤ)
    (gb : ℕ → Bnd) : Ins → Bool
  | .lit a => decide (a.length ≤ P.length) && litOKF D a
  | .atom k => atomOK P.length L D H J (atoms.getD k default)
  | .add _ _ => true
  | .sub _ _ => true
  | .mul _ _ => true
  | .div i j dq dh dt M =>
    decide ((gz j).length ≤ 1) && decide (0 ≤ M) && decide (dq ≤ D) &&
      kronOK L D H (((gb j).prod ⟨dq, D * dh, dt, M⟩).join (gb i)) &&
      (gz i).all (fun z =>
        decide (z / (gz j).getD 0 0 * (gz j).getD 0 0 = z) &&
          chkM L D H dq dh dt M (z / (gz j).getD 0 0) J)
  | .zero i => kronOK L D H (gb i) && (gz i).all (fun z => decide (z = 0))

lemma chkIns_of_chkInsg (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (accZ : List (List ℤ))
    (accB : List Bnd) (ins : Ins)
    (h : chkInsg P L D H J atoms (getR accZ) (getB accB) ins = true) :
    chkIns P L D H J atoms accZ accB ins = true := by
  cases ins with
  | lit a => simpa only [chkInsg, chkIns, litOKF_eq] using h
  | div i j dq dh dt M =>
    simp only [chkInsg, Bool.and_eq_true, List.all_eq_true] at h
    simp only [chkIns, Bool.and_eq_true, List.all_eq_true]
    exact ⟨h.1, fun z hz => ⟨(h.2 z hz).1, chk_of_chkM (h.2 z hz).2⟩⟩
  | _ => exact h

def checkWF (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) :
    List Ins → ℕ → ℕ → List (List ℤ) → List (List (List ℤ)) → List Bnd → List (List Bnd) → Bool
  | [], _, _, _, _, _, _ => true
  | ins :: rest, n, c, cz, bz, cb, bb =>
    chkInsg P L D H J atoms (getF [] n c cz bz) (getF B0 n c cb bb) ins &&
      (if c + 1 = 128 then
        checkWF P L D H J atoms rest (n + 1) 0 []
          ((stepRg P (litZ L D H) (atomZ atoms) divZ (getF [] n c cz bz) ins :: cz) :: bz) []
          ((stepBg P D atoms (getF B0 n c cb bb) ins :: cb) :: bb)
      else
        checkWF P L D H J atoms rest (n + 1) (c + 1)
          (stepRg P (litZ L D H) (atomZ atoms) divZ (getF [] n c cz bz) ins :: cz) bz
          (stepBg P D atoms (getF B0 n c cb bb) ins :: cb) bb)

/-- The kernel-friendly certificate. -/
def checkF (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) (prog : List Ins) : Bool :=
  decide (1 ≤ P.length) && decide (0 < D) && decide (0 < H) &&
    checkWF P L D H J atoms prog 0 0 [] [] [] []

lemma checkW_of_checkWF (P : List ℤ) (L D H J : ℕ) (atoms : List AtomD) :
    ∀ (prog : List Ins) (accZ : List (List ℤ)) (accB : List Bnd) (n c : ℕ)
      (cz : List (List ℤ)) (bz : List (List (List ℤ))) (cb : List Bnd) (bb : List (List Bnd)),
      SInv accZ n c cz bz → SInv accB n c cb bb →
      checkWF P L D H J atoms prog n c cz bz cb bb = true →
      checkW P L D H J atoms prog accZ accB = true
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | ins :: rest, accZ, accB, n, c, cz, bz, cb, bb, hz, hb, h => by
    have gz : getF [] n c cz bz = getR accZ := funext fun i => getF_eq hz [] i
    have gb : getF B0 n c cb bb = getB accB := funext fun i => getF_eq hb B0 i
    rw [checkWF, gz, gb, stepRg_eq, stepBg_eq, Bool.and_eq_true] at h
    rw [checkW, Bool.and_eq_true]
    refine ⟨chkIns_of_chkInsg P L D H J atoms accZ accB ins h.1, ?_⟩
    by_cases hc : c + 1 = 128
    · rw [ite_eq_left hc] at h
      exact checkW_of_checkWF P L D H J atoms rest _ _ _ _ _ _ _ _
        (SInv_roll hz _ hc) (SInv_roll hb _ hc) h.2
    · rw [ite_eq_right hc] at h
      exact checkW_of_checkWF P L D H J atoms rest _ _ _ _ _ _ _ _
        (SInv_push hz _) (SInv_push hb _) h.2

theorem check_of_checkF {P : List ℤ} {L D H J : ℕ} {atoms : List AtomD} {prog : List Ins}
    (h : checkF P L D H J atoms prog = true) : check P L D H J atoms prog = true := by
  simp only [checkF, Bool.and_eq_true] at h
  simp only [check, Bool.and_eq_true]
  exact ⟨h.1, checkW_of_checkWF P L D H J atoms prog [] [] 0 0 [] [] [] [] SInv_nil SInv_nil h.2⟩

end RP
end Saari.EqualMass
