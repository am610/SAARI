/-
Dimension three, fast certificate: the packed `430 × 430` matrix `M430` modulo `11` as ONE
natural number (rows of `430` slots), its entrywise specification, and the untrusted pivot oracle.
-/
import Saari.EqualMassDimThree.FastPack
import Saari.EqualMassDimThree.RuppertDefs
set_option maxRecDepth 16384
namespace Saari.EqualMass
namespace Fast

/-- Strict packing loop with slots of `L` bits (salted accumulator). -/
def spackS (L : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc =>
    forceN (g m) fun x => forceN (sal (x + ((acc >>> 64) <<< L))) fun acc' => spackS L g m acc'

def spack (L : ℕ) (g : ℕ → ℕ) (m acc : ℕ) : ℕ := spackS L g m (sal acc) >>> 64

/-- Digit `j` in base `2^L`, by a shift and a mask. -/
def digS (L V j : ℕ) : ℕ := (V >>> (L * j)) &&& (2 ^ L - 1)

/-- The `11 × 11` table `F` modulo `11`, packed. -/
def fpPack (F : ℕ → ℕ → ℤ) (w : ℕ) : ℕ :=
  spack w (fun t => ((F (t / 11) (t % 11)) % 11).toNat) 121 0

def fq (FP w i j : ℕ) : ℕ :=
  bif Nat.blt i 11 && Nat.blt j 11 then digS w FP (11 * i + j) else 0

/-- Blocks of the first `110` columns: block `20 d + rb` is the `11` slots `jb ↦ …`. -/
def tabG (FP w : ℕ) : ℕ :=
  spack (w * 11) (fun t => spack w (fun jb =>
    bif Nat.ble jb (t % 20 + 1) then
      ((2 * jb + 22 - t % 20 - 1) % 11) * fq FP w (t / 20) (t % 20 + 1 - jb) else 0) 11 0) 220 0

/-- Blocks of the last `110` columns. -/
def tabR (FP w : ℕ) : ℕ :=
  spack (w * 10) (fun t => spack w (fun jb =>
    bif Nat.ble jb (t % 20) then fq FP w (t / 20) (t % 20 - jb) else 0) 10 0) 220 0

def row220 (TG TR w ra rb : ℕ) : ℕ :=
  spack (w * 11) (fun ia =>
    bif Nat.ble ia ra && Nat.blt (ra - ia) 11 then digS (w * 11) TG (20 * (ra - ia) + rb)
    else 0) 10 0
  + ((spack (w * 10) (fun ia =>
    bif Nat.ble ia (ra + 1) && Nat.blt (ra + 1 - ia) 11 then
      ((ra + 1 + 22 - 2 * ia) % 11) * digS (w * 10) TR (20 * (ra + 1 - ia) + rb) else 0) 11 0)
      <<< (w * 110))

def row219 (TG TR w ra rb : ℕ) : ℕ :=
  forceN (row220 TG TR w ra rb) fun V =>
    (V &&& (2 ^ (w * 107) - 1)) + ((V >>> (w * 108)) <<< (w * 107))

def nAll (TG TR w : ℕ) : ℕ :=
  spack (w * 219) (fun r =>
    forceN (bif Nat.blt r 378 then r + 1 else r + 2) fun r4 =>
      row219 TG TR w (r4 / 20) (r4 % 20)) 396 0

/-- All `396` rows (of `219` slots) of the reduced Ruppert matrix of `F` modulo `11`. -/
def nBlk (F : ℕ → ℕ → ℤ) (w : ℕ) : ℕ :=
  forceN (fpPack F w) fun FP =>
  forceN (tabG FP w) fun TG =>
  forceN (tabR FP w) fun TR => nAll TG TR w

def combList (L All : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (idx, v) :: rest => (v % 11) * digS L All idx + combList L All rest

/-- The `211` kept columns as `5` runs `(first column, length)`. -/
def keptSegs : List (ℕ × ℕ) := [(0, 94), (95, 101), (197, 8), (206, 5), (216, 3)]

def selGo (w X : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, len) :: rest =>
    ((X >>> (w * a)) &&& (2 ^ (w * len) - 1)) + (selGo w X rest <<< (w * len))

/-- The `211` kept columns of a packed row of `219` slots (five shift/mask segments). -/
def sel (w X : ℕ) : ℕ := forceN X fun x => selGo w x keptSegs

def mrow (w N0 N1 j : ℕ) : ℕ :=
  bif Nat.blt j 41 then
    combList (w * 219) N1 (k0PosAt j) + 10 * combList (w * 219) N1 (k0NegAt j)
  else bif Nat.blt j 336 then
    forceN (idxBAt (j - 41)) fun rB =>
      digS (w * 219) N0 rB + (sel w (digS (w * 219) N1 rB) <<< (w * 219))
  else
    sel w (combList (w * 219) N0 (k1PosAt (j - 336)) +
      10 * combList (w * 219) N0 (k1NegAt (j - 336))) <<< (w * 219)

def bigM (w : ℕ) : ℕ :=
  forceN (nBlk sliceBF0Fn w) fun N0 =>
  forceN (nBlk sliceBF1Fn w) fun N1 =>
    spack (w * 430) (mrow w N0 N1) 430 0

/-! ## Specification -/

lemma bif_eq {α : Type} (b : Bool) (x y : α) :
    (bif b then x else y) = if b = true then x else y := by
  cases b <;> rfl

def fqF (F : ℕ → ℕ → ℤ) (i j : ℕ) : ℕ := if i < 11 ∧ j < 11 then (F i j % 11).toNat else 0

def gG (F : ℕ → ℕ → ℤ) (t jb : ℕ) : ℕ :=
  if jb ≤ t % 20 + 1 then
    ((2 * jb + 22 - t % 20 - 1) % 11) * fqF F (t / 20) (t % 20 + 1 - jb) else 0

def gR (F : ℕ → ℕ → ℤ) (t jb : ℕ) : ℕ :=
  if jb ≤ t % 20 then fqF F (t / 20) (t % 20 - jb) else 0

def hG (F : ℕ → ℕ → ℤ) (ra rb ia jb : ℕ) : ℕ :=
  if ia ≤ ra ∧ ra - ia < 11 then gG F (20 * (ra - ia) + rb) jb else 0

def hH (F : ℕ → ℕ → ℤ) (ra rb ia jb : ℕ) : ℕ :=
  if ia ≤ ra + 1 ∧ ra + 1 - ia < 11 then
    ((ra + 1 + 22 - 2 * ia) % 11) * gR F (20 * (ra + 1 - ia) + rb) jb else 0

def e220 (F : ℕ → ℕ → ℤ) (ra rb c : ℕ) : ℕ :=
  if c < 110 then hG F ra rb (c / 11) (c % 11) else hH F ra rb ((c - 110) / 10) ((c - 110) % 10)

/-- Entries of the packed reduced Ruppert matrix of `F` (congruent to the true ones mod `11`). -/
def eF (F : ℕ → ℕ → ℤ) (r c : ℕ) : ℕ :=
  e220 F (nzRowTo400 r / 20) (nzRowTo400 r % 20) (colIdx219To220 c)

lemma emod_toNat_le (z : ℤ) : (z % 11).toNat ≤ 10 := by
  have h1 := Int.emod_lt_of_pos z (show (0 : ℤ) < 11 by norm_num)
  have h2 := Int.emod_nonneg z (show (11 : ℤ) ≠ 0 by norm_num)
  omega

lemma fqF_le (F : ℕ → ℕ → ℤ) (i j : ℕ) : fqF F i j ≤ 10 := by
  unfold fqF
  split_ifs
  · exact emod_toNat_le _
  · exact Nat.zero_le _

lemma mod11_le (x : ℕ) : x % 11 ≤ 10 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

lemma gG_le (F : ℕ → ℕ → ℤ) (t jb : ℕ) : gG F t jb ≤ 100 := by
  unfold gG
  split_ifs
  · exact Nat.mul_le_mul (mod11_le _) (fqF_le F _ _)
  · exact Nat.zero_le _

lemma gR_le (F : ℕ → ℕ → ℤ) (t jb : ℕ) : gR F t jb ≤ 10 := by
  unfold gR
  split_ifs
  · exact fqF_le F _ _
  · exact Nat.zero_le _

lemma e220_le (F : ℕ → ℕ → ℤ) (ra rb c : ℕ) : e220 F ra rb c ≤ 100 := by
  unfold e220 hG hH
  split_ifs
  · exact gG_le F _ _
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul (mod11_le _) (gR_le F _ _)
  · exact Nat.zero_le _

lemma spackS_spec (L : ℕ) (g : ℕ → ℕ) : ∀ (m acc : ℕ),
    spackS L g m acc >>> 64 = packRowNat (2 ^ L) m g + (2 ^ L) ^ m * (acc >>> 64)
  | 0, acc => by simp [spackS, packRowNat]
  | m + 1, acc => by
    rw [spackS, forceN_eq, forceN_eq, spackS_spec L g m, sal_shr, pack_succ_last,
      Nat.shiftLeft_eq]
    ring

lemma spack_spec (L : ℕ) (g : ℕ → ℕ) (m : ℕ) : spack L g m 0 = packRowNat (2 ^ L) m g := by
  rw [spack, spackS_spec, sal_shr]; simp

lemma digS_eq (L V j : ℕ) : digS L V j = dig (2 ^ L) V j := by
  rw [digS, dig, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_mul]

lemma fq_spec (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) (i j : ℕ) :
    fq (fpPack F w) w i j = fqF F i j := by
  have hb : ∀ t < 121, (F (t / 11) (t % 11) % 11).toNat < 2 ^ w := fun t _ =>
    lt_of_le_of_lt (emod_toNat_le _) (lt_trans (by norm_num) hw)
  rw [fq, bif_eq, fqF]
  simp only [Bool.and_eq_true, Nat.blt_eq]
  split_ifs with h
  · rw [digS_eq, fpPack, spack_spec, dig_pack hb (show 11 * i + j < 121 by omega),
      show (11 * i + j) / 11 = i by omega, show (11 * i + j) % 11 = j by omega]
  · rfl

lemma tabG_dig (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) {t : ℕ} (ht : t < 220) :
    digS (w * 11) (tabG (fpPack F w) w) t = packRowNat (2 ^ w) 11 (gG F t) := by
  have e : tabG (fpPack F w) w =
      packRowNat ((2 ^ w) ^ 11) 220 (fun t => packRowNat (2 ^ w) 11 (gG F t)) := by
    rw [tabG, spack_spec, pow_mul]
    refine pack_congr _ _ _ _ fun t _ => ?_
    rw [spack_spec]
    refine pack_congr _ _ _ _ fun jb _ => ?_
    rw [bif_eq, fq_spec F hw, gG]
    simp only [Nat.ble_eq]
  rw [digS_eq, e, pow_mul]
  exact dig_pack (fun t _ => pack_lt 11 _ fun jb _ => lt_of_le_of_lt (gG_le F t jb) hw) ht

lemma tabR_dig (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) {t : ℕ} (ht : t < 220) :
    digS (w * 10) (tabR (fpPack F w) w) t = packRowNat (2 ^ w) 10 (gR F t) := by
  have e : tabR (fpPack F w) w =
      packRowNat ((2 ^ w) ^ 10) 220 (fun t => packRowNat (2 ^ w) 10 (gR F t)) := by
    rw [tabR, spack_spec, pow_mul]
    refine pack_congr _ _ _ _ fun t _ => ?_
    rw [spack_spec]
    refine pack_congr _ _ _ _ fun jb _ => ?_
    rw [bif_eq, fq_spec F hw, gR]
    simp only [Nat.ble_eq]
  rw [digS_eq, e, pow_mul]
  exact dig_pack (fun t _ => pack_lt 10 _ fun jb _ =>
    lt_of_le_of_lt (gR_le F t jb) (lt_trans (by norm_num) hw)) ht

lemma row220_spec (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) (ra : ℕ) {rb : ℕ} (hrb : rb < 20) :
    row220 (tabG (fpPack F w) w) (tabR (fpPack F w) w) w ra rb =
      packRowNat (2 ^ w) 220 (e220 F ra rb) := by
  have eG : spack (w * 11) (fun ia =>
      bif Nat.ble ia ra && Nat.blt (ra - ia) 11 then
        digS (w * 11) (tabG (fpPack F w) w) (20 * (ra - ia) + rb) else 0) 10 0 =
      packRowNat (2 ^ w) (11 * 10) (fun s => hG F ra rb (s / 11) (s % 11)) := by
    rw [spack_spec, pow_mul, ← pack_flatten (2 ^ w) (by norm_num : 0 < 11) 10 (hG F ra rb)]
    refine pack_congr _ _ _ _ fun ia _ => ?_
    rw [bif_eq]
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    split_ifs with h
    · rw [tabG_dig F hw (show 20 * (ra - ia) + rb < 220 by omega)]
      exact pack_congr _ _ _ _ fun jb _ => by rw [hG, ite_eq_left h]
    · rw [← packRowNat_zero (2 ^ w) 11]
      exact pack_congr _ _ _ _ fun jb _ => by rw [hG, ite_eq_right h]
  have eH : spack (w * 10) (fun ia =>
      bif Nat.ble ia (ra + 1) && Nat.blt (ra + 1 - ia) 11 then
        ((ra + 1 + 22 - 2 * ia) % 11) *
          digS (w * 10) (tabR (fpPack F w) w) (20 * (ra + 1 - ia) + rb) else 0) 11 0 =
      packRowNat (2 ^ w) (10 * 11) (fun s => hH F ra rb (s / 10) (s % 10)) := by
    rw [spack_spec, pow_mul, ← pack_flatten (2 ^ w) (by norm_num : 0 < 10) 11 (hH F ra rb)]
    refine pack_congr _ _ _ _ fun ia _ => ?_
    rw [bif_eq]
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    split_ifs with h
    · rw [tabR_dig F hw (show 20 * (ra + 1 - ia) + rb < 220 by omega), packRowNat_mul]
      exact pack_congr _ _ _ _ fun jb _ => by rw [hH, ite_eq_left h]
    · rw [← packRowNat_zero (2 ^ w) 10]
      exact pack_congr _ _ _ _ fun jb _ => by rw [hH, ite_eq_right h]
  have ea : packRowNat (2 ^ w) 110 (e220 F ra rb) =
      packRowNat (2 ^ w) (11 * 10) (fun s => hG F ra rb (s / 11) (s % 11)) :=
    pack_congr _ _ _ _ fun s hs => by rw [e220, ite_eq_left hs]
  have eb : packRowNat (2 ^ w) 110 (fun j => e220 F ra rb (110 + j)) =
      packRowNat (2 ^ w) (10 * 11) (fun s => hH F ra rb (s / 10) (s % 10)) :=
    pack_congr _ _ _ _ fun s _ => by
      rw [e220, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [row220, eG, eH, Nat.shiftLeft_eq, pow_mul, pack_append (2 ^ w) 110 110 (e220 F ra rb),
    ea, eb, mul_comm (packRowNat (2 ^ w) (10 * 11) _)]

lemma splice {B : ℕ} (hB : 0 < B) (g : ℕ → ℕ) (hg : ∀ c < 220, g c < B) :
    packRowNat B 220 g % B ^ 107 + B ^ 107 * (packRowNat B 220 g / B ^ 108) =
      packRowNat B 219 (fun c => g (colIdx219To220 c)) := by
  have h1 : packRowNat B 220 g % B ^ 107 = packRowNat B 107 g := by
    rw [pack_append B 107 113 g, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (pack_lt 107 g fun c hc => hg c (by omega))
  have h2 : packRowNat B 220 g / B ^ 108 = packRowNat B 112 (fun j => g (108 + j)) := by
    rw [pack_append B 108 112 g, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (pack_lt 108 g fun c hc => hg c (by omega)), Nat.zero_add]
  have ea : packRowNat B 107 (fun c => g (colIdx219To220 c)) = packRowNat B 107 g :=
    pack_congr _ _ _ _ fun c hc => by rw [colIdx219To220, ite_eq_left hc]
  have eb : packRowNat B 112 (fun j => g (colIdx219To220 (107 + j))) =
      packRowNat B 112 (fun j => g (108 + j)) :=
    pack_congr _ _ _ _ fun j _ => by
      rw [colIdx219To220, ite_eq_right (by omega), show 107 + j + 1 = 108 + j by omega]
  rw [h1, h2, pack_append B 107 112 (fun c => g (colIdx219To220 c)), ea, eb]

lemma row219_spec (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) (ra : ℕ) {rb : ℕ} (hrb : rb < 20) :
    row219 (tabG (fpPack F w) w) (tabR (fpPack F w) w) w ra rb =
      packRowNat (2 ^ w) 219 (fun c => e220 F ra rb (colIdx219To220 c)) := by
  rw [row219, forceN_eq, row220_spec F hw ra hrb, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_mul, pow_mul, mul_comm (_ / _)]
  exact splice (by positivity) _ fun c _ => lt_of_le_of_lt (e220_le F ra rb c) hw

lemma nBlk_dig (F : ℕ → ℕ → ℤ) {w : ℕ} (hw : 100 < 2 ^ w) {r : ℕ} (hr : r < 396) :
    digS (w * 219) (nBlk F w) r = packRowNat (2 ^ w) 219 (eF F r) := by
  have e : ∀ r, (forceN (bif Nat.blt r 378 then r + 1 else r + 2) fun r4 =>
      row219 (tabG (fpPack F w) w) (tabR (fpPack F w) w) w (r4 / 20) (r4 % 20)) =
      packRowNat (2 ^ w) 219 (eF F r) := fun r => by
    rw [forceN_eq, bif_eq, row219_spec F hw _ (Nat.mod_lt _ (by norm_num))]
    refine pack_congr _ _ _ _ fun c _ => ?_
    simp only [eF, nzRowTo400, Nat.blt_eq]
  rw [digS_eq, nBlk, forceN_eq, forceN_eq, forceN_eq, nAll, spack_spec, pow_mul]
  simp only [e]
  exact dig_pack (B := (2 ^ w) ^ 219) (g := fun r => packRowNat (2 ^ w) 219 (eF F r))
    (fun r' _ => pack_lt 219 _ fun c _ => lt_of_le_of_lt (e220_le F _ _ _) hw) hr

lemma combList_spec {f : ℕ → ℕ → ℕ} {w N : ℕ}
    (hN : ∀ r < 396, digS (w * 219) N r = packRowNat (2 ^ w) 219 (f r)) :
    ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < 396) →
    combList (w * 219) N l =
      packRowNat (2 ^ w) 219 (fun c => evalCombFnMod11Coeff (fun r => f r c) l)
  | [], _ => by
    simp only [combList, evalCombFnMod11Coeff]
    exact (packRowNat_zero _ _).symm
  | (idx, v) :: rest, hl => by
    have hidx : idx < 396 := hl (idx, v) List.mem_cons_self
    rw [combList, hN idx hidx,
      combList_spec hN rest (fun p hp => hl p (List.mem_cons_of_mem _ hp)),
      packRowNat_mul, packRowNat_add]
    rfl

def cl (f : ℕ → ℕ → ℕ) (pos neg : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  evalCombFnMod11Coeff (fun r => f r c) pos + 10 * evalCombFnMod11Coeff (fun r => f r c) neg

lemma cl_spec {f : ℕ → ℕ → ℕ} {w N : ℕ}
    (hN : ∀ r < 396, digS (w * 219) N r = packRowNat (2 ^ w) 219 (f r))
    (pos neg : List (ℕ × ℕ)) (hp : ∀ p ∈ pos, p.1 < 396) (hn : ∀ p ∈ neg, p.1 < 396) :
    combList (w * 219) N pos + 10 * combList (w * 219) N neg =
      packRowNat (2 ^ w) 219 (cl f pos neg) := by
  rw [combList_spec hN pos hp, combList_spec hN neg hn, packRowNat_mul, packRowNat_add]
  rfl

lemma evalComb_le (f : ℕ → ℕ) (hf : ∀ r < 396, f r ≤ 100) : ∀ (l : List (ℕ × ℕ)),
    (∀ p ∈ l, p.1 < 396) → evalCombFnMod11Coeff f l ≤ l.length * 1000
  | [], _ => by simp [evalCombFnMod11Coeff]
  | (idx, v) :: rest, hl => by
    have h1 := Nat.mul_le_mul (mod11_le v) (hf idx (hl (idx, v) List.mem_cons_self))
    have h2 := evalComb_le f hf rest (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    rw [evalCombFnMod11Coeff, List.length_cons]
    omega

lemma cl_le {f : ℕ → ℕ → ℕ} (hf : ∀ r c, f r c ≤ 100)
    (pos neg : List (ℕ × ℕ)) (hp : ∀ p ∈ pos, p.1 < 396) (hn : ∀ p ∈ neg, p.1 < 396)
    (hpl : pos.length ≤ 396) (hnl : neg.length ≤ 396) (c : ℕ) :
    cl f pos neg c ≤ 4356000 := by
  have h1 := evalComb_le (fun r => f r c) (fun r _ => hf r c) pos hp
  have h2 := evalComb_le (fun r => f r c) (fun r _ => hf r c) neg hn
  unfold cl
  omega

def segLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, len) :: rest => len + segLen rest

def segOK : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (a, len) :: rest, cur =>
    Nat.ble (a + len) 219 &&
      (List.range len).all (fun t => Nat.beq (b2KeptAt (cur + t)) (a + t)) && segOK rest (cur + len)

lemma selGo_spec {w : ℕ} (g : ℕ → ℕ) (hg : ∀ c < 219, g c < 2 ^ w) :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), segOK l cur = true →
      selGo w (packRowNat (2 ^ w) 219 g) l =
        packRowNat (2 ^ w) (segLen l) (fun i => g (b2KeptAt (cur + i)))
  | [], cur, _ => by simp [selGo, segLen, packRowNat]
  | (a, len) :: rest, cur, h => by
    simp only [segOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' : a + len ≤ 219 := Nat.le_of_ble_eq_true h1
    have h2' : ∀ t < len, b2KeptAt (cur + t) = a + t := fun t ht => Nat.eq_of_beq_eq_true (h2 t ht)
    have ih := selGo_spec g hg rest (cur + len) h3
    have eseg : (packRowNat (2 ^ w) 219 g >>> (w * a)) &&& (2 ^ (w * len) - 1) =
        packRowNat (2 ^ w) len (fun t => g (a + t)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_mul, pow_mul]
      obtain ⟨r, hr⟩ : ∃ r, 219 = a + (len + r) := ⟨219 - a - len, by omega⟩
      rw [hr, pack_append (2 ^ w) a (len + r) g, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (pack_lt a g fun c hc => hg c (by omega)), Nat.zero_add,
        pack_append (2 ^ w) len r, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (pack_lt len _ fun t ht => hg _ (by omega))
    have ea : packRowNat (2 ^ w) len (fun i => g (b2KeptAt (cur + i))) =
        packRowNat (2 ^ w) len (fun t => g (a + t)) :=
      pack_congr _ _ _ _ fun t ht => by rw [h2' t ht]
    rw [selGo, eseg, ih, segLen, pack_append (2 ^ w) len (segLen rest), Nat.shiftLeft_eq, pow_mul,
      mul_comm (packRowNat (2 ^ w) (segLen rest) _), ea]
    simp only [Nat.add_assoc]

lemma sel_spec {w : ℕ} (g : ℕ → ℕ) (hg : ∀ c < 219, g c < 2 ^ w) :
    sel w (packRowNat (2 ^ w) 219 g) = packRowNat (2 ^ w) 211 (fun i => g (b2KeptAt i)) := by
  have h := selGo_spec g hg keptSegs 0 (by decide +kernel)
  rw [sel, forceN_eq, h]
  show packRowNat (2 ^ w) 211 (fun i => g (b2KeptAt (0 + i))) = _
  simp only [Nat.zero_add]

lemma eF_le (F : ℕ → ℕ → ℤ) (r c : ℕ) : eF F r c ≤ 100 := e220_le F _ _ _

/-- Entries of the packed matrix (congruent to `m430Entry` modulo `11`). -/
def mFn (j c : ℕ) : ℕ :=
  if c < 219 then
    (if j < 41 then cl (eF sliceBF1Fn) (k0PosAt j) (k0NegAt j) c
     else if j < 336 then eF sliceBF0Fn (idxBAt (j - 41)) c else 0)
  else
    (if j < 41 then 0
     else if j < 336 then eF sliceBF1Fn (idxBAt (j - 41)) (b2KeptAt (c - 219))
     else cl (eF sliceBF0Fn) (k1PosAt (j - 336)) (k1NegAt (j - 336)) (b2KeptAt (c - 219)))

lemma mFn_le {j : ℕ} (hj : j < 430) (c : ℕ) : mFn j c ≤ 4356000 := by
  unfold mFn
  split_ifs with h1 h2 h3 h4 h5
  · obtain ⟨hp, hn, hpl, hnl, -, -⟩ := checkPosNegBounds_sound k0_bounds_cert h2
    exact cl_le (eF_le _) _ _ hp hn hpl hnl _
  · exact le_trans (eF_le _ _ _) (by norm_num)
  · norm_num
  · norm_num
  · exact le_trans (eF_le _ _ _) (by norm_num)
  · obtain ⟨hp, hn, hpl, hnl, -, -⟩ :=
      checkPosNegBounds_sound k1_bounds_cert (show j - 336 < 94 by omega)
    exact cl_le (eF_le _) _ _ hp hn hpl hnl _

lemma mrow_spec {w : ℕ} (hw : 4356000 < 2 ^ w) {j : ℕ} (hj : j < 430) :
    mrow w (nBlk sliceBF0Fn w) (nBlk sliceBF1Fn w) j = packRowNat (2 ^ w) 430 (mFn j) := by
  have hw10 : 100 < 2 ^ w := lt_trans (by norm_num) hw
  have hN0 : ∀ r < 396, digS (w * 219) (nBlk sliceBF0Fn w) r =
      packRowNat (2 ^ w) 219 (eF sliceBF0Fn r) := fun r hr => nBlk_dig _ hw10 hr
  have hN1 : ∀ r < 396, digS (w * 219) (nBlk sliceBF1Fn w) r =
      packRowNat (2 ^ w) 219 (eF sliceBF1Fn r) := fun r hr => nBlk_dig _ hw10 hr
  rw [pack_append (2 ^ w) 219 211 (mFn j), mrow]
  by_cases h1 : j < 41
  · obtain ⟨hp, hn, -, -, -, -⟩ := checkPosNegBounds_sound k0_bounds_cert h1
    have e1 : Nat.blt j 41 = true := by simpa using h1
    have ea : packRowNat (2 ^ w) 219 (mFn j) =
        packRowNat (2 ^ w) 219 (cl (eF sliceBF1Fn) (k0PosAt j) (k0NegAt j)) :=
      pack_congr _ _ _ _ fun c hc => by simp [mFn, h1, hc]
    have eb : packRowNat (2 ^ w) 211 (fun i => mFn j (219 + i)) = 0 := by
      rw [← packRowNat_zero (2 ^ w) 211]
      exact pack_congr _ _ _ _ fun i _ => by simp [mFn, h1]
    rw [ea, eb, e1, Bool.cond_true, cl_spec hN1 _ _ hp hn, Nat.mul_zero, Nat.add_zero]
  · have e1 : Nat.blt j 41 = false := Bool.eq_false_iff.mpr fun h => h1 (by simpa using h)
    rw [e1, Bool.cond_false]
    by_cases h2 : j < 336
    · have e2 : Nat.blt j 336 = true := by simpa using h2
      have hrB : idxBAt (j - 41) < 396 := idxBAt_lt _ (by omega)
      have ea : packRowNat (2 ^ w) 219 (mFn j) =
          packRowNat (2 ^ w) 219 (eF sliceBF0Fn (idxBAt (j - 41))) :=
        pack_congr _ _ _ _ fun c hc => by simp [mFn, h1, h2, hc]
      have eb : packRowNat (2 ^ w) 211 (fun i => mFn j (219 + i)) =
          packRowNat (2 ^ w) 211 (fun i => eF sliceBF1Fn (idxBAt (j - 41)) (b2KeptAt i)) :=
        pack_congr _ _ _ _ fun i _ => by simp [mFn, h1, h2]
      rw [ea, eb, e2, Bool.cond_true, forceN_eq, hN0 _ hrB, hN1 _ hrB,
        sel_spec _ (fun c _ => lt_of_le_of_lt (eF_le _ _ c) hw10), Nat.shiftLeft_eq,
        pow_mul, mul_comm (packRowNat (2 ^ w) 211 _)]
    · have e2 : Nat.blt j 336 = false := Bool.eq_false_iff.mpr fun h => h2 (by simpa using h)
      obtain ⟨hp, hn, hpl, hnl, -, -⟩ :=
        checkPosNegBounds_sound k1_bounds_cert (show j - 336 < 94 by omega)
      have ea : packRowNat (2 ^ w) 219 (mFn j) = 0 := by
        rw [← packRowNat_zero (2 ^ w) 219]
        exact pack_congr _ _ _ _ fun c hc => by simp [mFn, h1, h2, hc]
      have eb : packRowNat (2 ^ w) 211 (fun i => mFn j (219 + i)) =
          packRowNat (2 ^ w) 211 (fun i =>
            cl (eF sliceBF0Fn) (k1PosAt (j - 336)) (k1NegAt (j - 336)) (b2KeptAt i)) :=
        pack_congr _ _ _ _ fun i _ => by simp [mFn, h1, h2]
      rw [ea, eb, e2, Bool.cond_false, cl_spec hN0 _ _ hp hn,
        sel_spec _ (fun c _ => lt_of_le_of_lt (cl_le (eF_le _) _ _ hp hn hpl hnl c) hw),
        Nat.shiftLeft_eq, pow_mul, mul_comm (packRowNat (2 ^ w) 211 _), Nat.zero_add]

theorem bigM_eq {w : ℕ} (hw : 4356000 < 2 ^ w) :
    bigM w = packRowNat (2 ^ (w * 430)) 430 (fun j => packRowNat (2 ^ w) 430 (mFn j)) := by
  rw [bigM, forceN_eq, forceN_eq, spack_spec]
  exact pack_congr _ _ _ _ fun j hj => mrow_spec hw hj

/-! ### Congruence with the integer entries -/

lemma toNat_cast (z : ℤ) : (((z % 11).toNat : ℕ) : ZMod 11) = (z : ZMod 11) := by
  have h : ((z % 11).toNat : ℤ) = z % 11 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  rw [← Int.cast_natCast, h]
  exact ZMod.intCast_mod z 11

lemma fqF_cast (F : ℕ → ℕ → ℤ) (hF : ∀ i j, 11 ≤ i ∨ 11 ≤ j → F i j = 0) (i j : ℕ) :
    ((fqF F i j : ℕ) : ZMod 11) = (F i j : ZMod 11) := by
  unfold fqF
  split_ifs with h
  · exact toNat_cast _
  · rw [hF i j (by omega)]; simp

lemma e220_cast (F : ℕ → ℕ → ℤ) (hF : ∀ i j, 11 ≤ i ∨ 11 ≤ j → F i j = 0) (r400 : ℕ) {c : ℕ}
    (hc : c < 220) :
    ((e220 F (r400 / 20) (r400 % 20) c : ℕ) : ZMod 11) =
      ((ruppertEntry400x220 F r400 c : ℤ) : ZMod 11) := by
  have h22 : (22 : ZMod 11) = 0 := by decide
  have hrb : r400 % 20 < 20 := Nat.mod_lt _ (by norm_num)
  unfold ruppertEntry400x220 e220
  dsimp only
  generalize r400 / 20 = ra
  generalize r400 % 20 = rb at hrb
  by_cases h1 : c < 110
  · rw [ite_eq_left h1, ite_eq_left h1]
    generalize c / 11 = ia
    generalize c % 11 = jb
    have ht1 : (20 * (ra - ia) + rb) % 20 = rb := by omega
    have ht2 : (20 * (ra - ia) + rb) / 20 = ra - ia := by omega
    have hcf : (((2 * jb + 22 - rb - 1 : ℕ) : ℕ) : ZMod 11) = 2 * (jb : ZMod 11) - rb - 1 := by
      have e : 2 * jb + 22 - rb - 1 + (rb + 1) = 2 * jb + 22 := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod 11) e
      push_cast at h
      linear_combination h + h22
    unfold hG gG
    rw [ht1, ht2]
    by_cases hA : ia ≤ ra
    · by_cases hC : jb ≤ rb + 1
      · by_cases hA2 : ra - ia < 11
        · rw [ite_eq_left ⟨hA, hA2⟩, ite_eq_left hC, ite_eq_left ⟨hA, hC⟩]
          push_cast
          rw [ZMod.natCast_mod, hcf, fqF_cast F hF]
        · rw [ite_eq_right (fun h => hA2 h.2), ite_eq_left ⟨hA, hC⟩, hF _ _ (Or.inl (by omega))]
          simp
      · simp [hC]
    · simp [hA]
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hia : (c - 110) / 10 ≤ 10 := by omega
    generalize (c - 110) / 10 = ia at hia
    generalize (c - 110) % 10 = jb
    have ht1 : (20 * (ra + 1 - ia) + rb) % 20 = rb := by omega
    have ht2 : (20 * (ra + 1 - ia) + rb) / 20 = ra + 1 - ia := by omega
    have hcf : (((ra + 1 + 22 - 2 * ia : ℕ) : ℕ) : ZMod 11) = (ra : ZMod 11) + 1 - 2 * ia := by
      have e : ra + 1 + 22 - 2 * ia + 2 * ia = ra + 1 + 22 := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod 11) e
      push_cast at h
      linear_combination h + h22
    unfold hH gR
    rw [ht1, ht2]
    by_cases hA : ia ≤ ra + 1
    · by_cases hC : jb ≤ rb
      · by_cases hA2 : ra + 1 - ia < 11
        · rw [ite_eq_left ⟨hA, hA2⟩, ite_eq_left hC, ite_eq_left ⟨hC, hA⟩]
          push_cast
          rw [ZMod.natCast_mod, hcf, fqF_cast F hF]
        · rw [ite_eq_right (fun h => hA2 h.2), ite_eq_left ⟨hC, hA⟩, hF _ _ (Or.inl (by omega))]
          simp
      · simp [hC]
    · simp [hA]

lemma colIdx_lt {c : ℕ} (hc : c < 219) : colIdx219To220 c < 220 := by
  unfold colIdx219To220; split_ifs <;> omega

lemma e0_cast (r : ℕ) {c : ℕ} (hc : c < 219) :
    ((eF sliceBF0Fn r c : ℕ) : ZMod 11) = ((n0Entry r c : ℤ) : ZMod 11) :=
  e220_cast _ (fun _ _ h => sliceBF0Fn_eq_zero_of_ge h) _ (colIdx_lt hc)

lemma e1_cast (r : ℕ) {c : ℕ} (hc : c < 219) :
    ((eF sliceBF1Fn r c : ℕ) : ZMod 11) = ((n1Entry r c : ℤ) : ZMod 11) :=
  e220_cast _ (fun _ _ h => sliceBF1Fn_eq_zero_of_ge h) _ (colIdx_lt hc)

theorem mFn_cast {j : ℕ} (hj : j < 430) {c : ℕ} (hc : c < 430) :
    ((mFn j c : ℕ) : ZMod 11) = ((m430Entry j c : ℤ) : ZMod 11) := by
  have h10 : (10 : ZMod 11) = -1 := by decide
  unfold mFn m430Entry mLeftEntry mRightEntry
  split_ifs with h1 h2 h3 h4 h5
  · obtain ⟨hp, hn, -, -, -, -⟩ := checkPosNegBounds_sound k0_bounds_cert h2
    unfold cl
    push_cast
    rw [evalCombFnMod11Coeff_cast 396 _ _ hp, evalCombFnMod11Coeff_cast 396 _ _ hn, h10,
      neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e1_cast r.1 h1]
    unfold k0RowFn; push_cast; ring
  · exact e0_cast _ h1
  · simp
  · simp
  · exact e1_cast _ (b2KeptAt_lt _ (by omega))
  · obtain ⟨hp, hn, -, -, -, -⟩ :=
      checkPosNegBounds_sound k1_bounds_cert (show j - 336 < 94 by omega)
    have hc2 : b2KeptAt (c - 219) < 219 := b2KeptAt_lt _ (by omega)
    unfold cl
    push_cast
    rw [evalCombFnMod11Coeff_cast 396 _ _ hp, evalCombFnMod11Coeff_cast 396 _ _ hn, h10,
      neg_one_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [e0_cast r.1 hc2]
    unfold k1RowFn; push_cast; ring

/-! ## The untrusted oracle -/

/-- `∑_{i<n} 2^(L i)` by doubling (untrusted use only). -/
def gsD (L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    bif Nat.beq n 0 then 0
    else bif Nat.beq (n % 2) 1 then forceN (gsD L f (n - 1)) fun g => 1 + (g <<< L)
    else forceN (gsD L f (n / 2)) fun g => g + (g <<< (L * (n / 2)))

/-- Index of the top nonzero `w`-bit digit of `VS >>> 64`, by bisection (untrusted use only). -/
def topGo (w VS : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, len =>
    bif Nat.ble len 1 then lo
    else forceN (lo + len / 2) fun mid =>
      bif Nat.beq (VS >>> (64 + w * mid)) 0 then topGo w VS f lo (len / 2)
      else topGo w VS f mid (len - len / 2)

/-- Untrusted oracle: canonical row `k`, multipliers for the rows below, pivot position
(numerals salted).  `AccS >>> 64` holds rows `k, k+1, …`. -/
def orcMk (p w n K s : ℕ) (k AccS : ℕ) : ℕ × ℕ × ℕ :=
  forceN ((2 ^ s + p - 1) / p) fun m =>
  forceN ((2 ^ 60 + p - 1) / p) fun mL =>
  forceN (gsD (2 * w) 64 ((n + 1) / 2)) fun g2 =>
  forceN ((2 ^ w - 1) * g2) fun evM =>
  forceN ((2 ^ (2 * w - s) - 1) * g2) fun qM2 =>
  forceN (sal ((AccS >>> 64) &&& (2 ^ (w * n) - 1))) fun raw =>
  forceN (sal ((raw >>> 64) &&& evM)) fun ev =>
  forceN (sal ((raw >>> (64 + w)) &&& evM)) fun od =>
  forceN (sal ((ev >>> 64) - p * ((((ev >>> 64) * m) >>> s) &&& qM2) +
      (((od >>> 64) - p * ((((od >>> 64) * m) >>> s) &&& qM2)) <<< w))) fun EkS =>
  forceN (topGo w EkS 64 0 n) fun d =>
  forceN (((EkS >>> (64 + w * d)) ^ (p - 2)) % p) fun cinv =>
  forceN (sal (gsD (w * n) 64 K >>> (w * n * (k + 1)))) fun ones =>
  forceN (sal (((AccS >>> (64 + w * n + w * d)) &&& ((2 ^ w - 1) * (ones >>> 64))) * (p - cinv))) fun t =>
  forceN (sal ((t >>> 64) - p * ((((t >>> 64) * mL) >>> 60) &&&
      ((2 ^ (w * n - 60) - 1) * (ones >>> 64))))) fun LS =>
  (EkS, LS, d)

end Fast
end Saari.EqualMass
