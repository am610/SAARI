import Saari.EqualMassDimThree.RuppertDefs

/-!
# Equal-Mass `d = 3`: rank certificates on ONE packed integer

A `K x n` matrix of small naturals is one natural number `BigM` with `K * n` slots of `w` bits.
`elimChk` runs a right-looking Gaussian elimination modulo `p` whose every pivot step is a constant
number of GMP operations on that integer (the multipliers of all rows below the pivot row are
extracted with one mask, the rank-one update is one multiplication).  Nothing of the computation
is trusted: the oracle `orc` is an arbitrary function, and the kernel only checks

* `Acc_final = BigM + ∑_k (L_k Y^(k+1)) E_k` (by construction of the loop),
* `BigE + p Q = Acc_final` with digitwise bounded `BigE`, `Q` (two masks),
* each `E_k` has its top digit at a fresh position `d_k`, nonzero modulo `p`.

By uniqueness of base-`2^w` digits this gives `e_j = m_j + ∑_{k<j} l_jk e_k` modulo `p` for the
digit rows, with rows `e_k` in echelon form: the rows of the matrix are linearly independent
modulo `p` (`elimChk_sound`).
-/

open scoped BigOperators

set_option maxRecDepth 16384

namespace Saari.EqualMass
namespace Fast

/-- Strict evaluation of a natural number: the kernel normalises `n + 1` to a literal and the
continuation receives the literal `n`. -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n + 1 with
  | 0 => k 0
  | m + 1 => k m

@[simp] lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := rfl

/-! ## Digits of packed numbers -/

/-- Digit `j` in base `B`. -/
def dig (B V j : ℕ) : ℕ := V / B ^ j % B

lemma dig_zero (B V : ℕ) : dig B V 0 = V % B := by simp [dig]

lemma dig_succ (B V j : ℕ) : dig B V (j + 1) = dig B (V / B) j := by
  unfold dig
  rw [pow_succ', Nat.div_div_eq_div_mul]

lemma dig_lt {B : ℕ} (hB : 0 < B) (V j : ℕ) : dig B V j < B := Nat.mod_lt _ hB

lemma dig_eq_zero_of_lt {B V j : ℕ} (h : V < B ^ j) : dig B V j = 0 := by
  unfold dig; rw [Nat.div_eq_of_lt h, Nat.zero_mod]

lemma pack_congr (B : ℕ) : ∀ (m : ℕ) (f g : ℕ → ℕ), (∀ j < m, f j = g j) →
    packRowNat B m f = packRowNat B m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [packRowNat]
    rw [h 0 (Nat.succ_pos m), pack_congr B m (fun j => f (j + 1)) (fun j => g (j + 1))
      (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

lemma pack_lt {B : ℕ} : ∀ (m : ℕ) (g : ℕ → ℕ), (∀ j < m, g j < B) → packRowNat B m g < B ^ m
  | 0, _, _ => by simp [packRowNat]
  | m + 1, g, h => by
    have ih := pack_lt m (fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    have h0 := h 0 (Nat.succ_pos m)
    simp only [packRowNat, pow_succ]
    calc g 0 + B * packRowNat B m (fun j => g (j + 1))
        < B + B * packRowNat B m (fun j => g (j + 1)) := by omega
      _ = B * (packRowNat B m (fun j => g (j + 1)) + 1) := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_left _ ih
      _ = B ^ m * B := by ring

lemma pack_append (B : ℕ) : ∀ (a b : ℕ) (g : ℕ → ℕ),
    packRowNat B (a + b) g = packRowNat B a g + B ^ a * packRowNat B b (fun j => g (a + j))
  | 0, b, g => by simp [packRowNat]
  | a + 1, b, g => by
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]
    simp only [packRowNat]
    rw [pack_append B a b (fun j => g (j + 1))]
    have e2 : (fun j => g (a + j + 1)) = (fun j => g (a + 1 + j)) := by
      funext j; congr 1; omega
    rw [e2, pow_succ]; ring

lemma pack_succ_last (B m : ℕ) (g : ℕ → ℕ) :
    packRowNat B (m + 1) g = packRowNat B m g + B ^ m * g m := by
  rw [pack_append B m 1 g]; simp [packRowNat]

lemma pack_dig {B : ℕ} (hB : 0 < B) : ∀ (m V : ℕ), V < B ^ m → packRowNat B m (dig B V) = V
  | 0, V, h => by
    simp only [pow_zero, Nat.lt_one_iff] at h
    subst h; rfl
  | m + 1, V, h => by
    simp only [packRowNat]
    have e : (fun j => dig B V (j + 1)) = dig B (V / B) := by
      funext j; exact dig_succ B V j
    rw [e, pack_dig hB m (V / B) (by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h), dig_zero]
    exact Nat.mod_add_div V B

lemma dig_pack {B m : ℕ} {g : ℕ → ℕ} (hg : ∀ j < m, g j < B) {i : ℕ} (hi : i < m) :
    dig B (packRowNat B m g) i = g i := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hg i hi)
  exact packRowNat_inj m (dig B (packRowNat B m g)) g (fun j _ => dig_lt hB _ j) hg
    (pack_dig hB m _ (pack_lt m g hg)) i hi

/-- Two-level packing is packing of the flattened digit function. -/
lemma pack_flatten (B : ℕ) {n : ℕ} (hn : 0 < n) : ∀ (K : ℕ) (g : ℕ → ℕ → ℕ),
    packRowNat (B ^ n) K (fun j => packRowNat B n (g j)) =
      packRowNat B (n * K) (fun s => g (s / n) (s % n))
  | 0, _ => by simp [packRowNat]
  | K + 1, g => by
    have e : n * (K + 1) = n + n * K := by ring
    rw [e, pack_append B n (n * K)]
    simp only [packRowNat]
    rw [pack_flatten B hn K (fun j => g (j + 1))]
    congr 1
    · exact pack_congr B n _ _ fun j hj => by
        rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · congr 1
      exact pack_congr B _ _ _ fun s _ => by
        rw [Nat.add_div_left _ hn, Nat.add_mod_left]

lemma pack_sum (B m : ℕ) : ∀ (N : ℕ) (g : ℕ → ℕ → ℕ),
    ∑ k ∈ Finset.range N, packRowNat B m (g k) =
      packRowNat B m (fun j => ∑ k ∈ Finset.range N, g k j)
  | 0, _ => by simp [packRowNat_zero]
  | N + 1, g => by
    rw [Finset.sum_range_succ, pack_sum B m N g, packRowNat_add]
    exact pack_congr B m _ _ fun j _ => by rw [Finset.sum_range_succ]

/-! ## Masks -/

/-- `∑_{i<n} 2^(L i)`. -/
def gs (L n : ℕ) : ℕ := (2 ^ (L * n) - 1) / (2 ^ L - 1)

lemma gs_zero (L : ℕ) : gs L 0 = 0 := by simp [gs]

lemma gs_succ {L : ℕ} (hL : 0 < L) (n : ℕ) : gs L (n + 1) = 1 + 2 ^ L * gs L n := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ L = m + 2 :=
    ⟨2 ^ L - 2, by have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hL); omega⟩
  obtain ⟨k, hk⟩ : 2 ^ L - 1 ∣ 2 ^ (L * n) - 1 := by
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2 ^ L) 1 n
  have e : 2 ^ L - 1 = m + 1 := by omega
  rw [e] at hk
  have h1 : 2 ^ (L * n) = (m + 1) * k + 1 :=
    (Nat.sub_eq_iff_eq_add (Nat.one_le_two_pow)).mp hk
  have h2 : 2 ^ (L * (n + 1)) - 1 = (m + 1) * (1 + 2 ^ L * k) := by
    have : 2 ^ (L * (n + 1)) = (m + 1) * (1 + 2 ^ L * k) + 1 := by
      rw [Nat.mul_succ, pow_add, h1, hm]; ring
    rw [this, Nat.add_sub_cancel]
  rw [gs, gs, e, h2, hk, Nat.mul_div_cancel_left _ (Nat.succ_pos m),
    Nat.mul_div_cancel_left _ (Nat.succ_pos m)]

/-- A number inside the mask `(2^t - 1) ∑_{i<n} 2^(L i)` has `n` digits in base `2^L`, all below
`2^t`. -/
theorem mask_spec {L t : ℕ} (hL : 0 < L) (htL : t ≤ L) : ∀ (n M : ℕ),
    M &&& ((2 ^ t - 1) * gs L n) = M →
    M < (2 ^ L) ^ n ∧ ∀ j, dig (2 ^ L) M j ≤ 2 ^ t - 1
  | 0, M, h => by
    rw [gs_zero, Nat.mul_zero, Nat.and_zero] at h
    subst h
    exact ⟨by simp, fun j => by simp [dig]⟩
  | n + 1, M, h => by
    have ht : 2 ^ t - 1 < 2 ^ L := by
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) htL
      have h2 := Nat.one_le_two_pow (n := t)
      omega
    have hmask : (2 ^ t - 1) * gs L (n + 1) = (2 ^ t - 1) + 2 ^ L * ((2 ^ t - 1) * gs L n) := by
      rw [gs_succ hL]; ring
    rw [hmask] at h
    have hmod : M % 2 ^ L ≤ 2 ^ t - 1 := by
      have h1 := congrArg (· % 2 ^ L) h
      simp only [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht] at h1
      rw [← h1]
      exact Nat.and_le_right
    have hdiv : (M / 2 ^ L) &&& ((2 ^ t - 1) * gs L n) = M / 2 ^ L := by
      have h1 := congrArg (· >>> L) h
      simp only [Nat.shiftRight_and_distrib] at h1
      simp only [Nat.shiftRight_eq_div_pow] at h1
      rwa [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, Nat.zero_add] at h1
    obtain ⟨ih1, ih2⟩ := mask_spec hL htL n (M / 2 ^ L) hdiv
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp ih1
    · intro j
      cases j with
      | zero => rw [dig_zero]; exact hmod
      | succ j => rw [dig_succ]; exact ih2 j

lemma dig_mul_pow_lt {B : ℕ} (V : ℕ) {a j : ℕ} (hj : j < a) : dig B (V * B ^ a) j = 0 := by
  unfold dig
  obtain ⟨c, rfl⟩ : ∃ c, a = j + (c + 1) := ⟨a - j - 1, by omega⟩
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB; simp
  · have e : V * B ^ (j + (c + 1)) = B ^ j * (V * B ^ c * B) := by
      rw [pow_add, pow_succ]; ring
    rw [e, Nat.mul_div_cancel_left _ (pow_pos hB j)]
    exact Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ rfl)

lemma dig_mul_pow_ge {B : ℕ} (hB : 0 < B) (V : ℕ) {a j : ℕ} (hj : a ≤ j) :
    dig B (V * B ^ a) j = dig B V (j - a) := by
  unfold dig
  obtain ⟨c, rfl⟩ : ∃ c, j = a + c := ⟨j - a, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm (B ^ a) (B ^ c),
    Nat.mul_div_mul_right _ _ (pow_pos hB a)]

/-! ## The checked elimination -/

/-- Salting: the kernel hashes a numeral by its low limb, and many distinct numerals with equal
low limbs make its caches quadratic.  Every large numeral bound by `forceN` carries a low limb
depending on the whole value. -/
def sal (X : ℕ) : ℕ := (X <<< 64) + X % 18446744073709551557

@[simp] lemma sal_shr (X : ℕ) : sal X >>> 64 = X := by
  unfold sal
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)), add_zero]

/-- Row test: `Ek + p * Q = row` with `Q` slotwise bounded. -/
def rowOK (p Ek row QMr : ℕ) : Bool :=
  Nat.beq (Ek + p * ((row - Ek) / p)) row && Nat.beq (((row - Ek) / p) &&& QMr) ((row - Ek) / p)

/-- Checked elimination loop on `K` rows of `n` slots of `w` bits.  The state `AccS` is the
salted number whose `Y`-digits are the current rows `k, k+1, …`; `orc` is an untrusted oracle
returning the reduced pivot row, the multipliers of the rows below it (both salted) and the
position of the top digit of the pivot row. -/
def elimGo (p w n K LM EMr QMr : ℕ) (orc : ℕ → ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, k, AccS, used =>
    match orc k AccS with
    | (EkS, LS, d) =>
      bif Nat.blt d n && Nat.beq ((EkS >>> 64) >>> (w * (d + 1))) 0 &&
          !(Nat.beq (((EkS >>> 64) >>> (w * d)) % p) 0) &&
          Nat.beq ((EkS >>> 64) &&& EMr) (EkS >>> 64) &&
          rowOK p (EkS >>> 64) ((AccS >>> 64) &&& (2 ^ (w * n) - 1)) QMr &&
          Nat.beq ((LS >>> 64) &&& LM) (LS >>> 64) &&
          Nat.beq ((LS >>> 64) >>> (w * n * (K - k - 1))) 0 &&
          !(Nat.testBit used d) then
        forceN (sal (((AccS >>> 64) >>> (w * n)) + (LS >>> 64) * (EkS >>> 64))) fun Acc' =>
        forceN (used ||| 2 ^ d) fun used' =>
          elimGo p w n K LM EMr QMr orc f (k + 1) Acc' used'
      else false

/-- The rank certificate: `K` rows of `n` slots of `w` bits. -/
def elimChk (p w n K tE tL tQ : ℕ) (orc : ℕ → ℕ → ℕ × ℕ × ℕ) (BigM : ℕ) : Bool :=
  forceN ((2 ^ tL - 1) * gs (w * n) K) fun LM =>
  forceN ((2 ^ tE - 1) * gs w n) fun EMr =>
  forceN ((2 ^ tQ - 1) * gs w n) fun QMr =>
  forceN (sal BigM) fun BigMS =>
    elimGo p w n K LM EMr QMr orc K 0 BigMS 0

/-- Loop invariant after `k` pivots. -/
structure Inv (p n K tE tL tQ B Y BigM : ℕ) (k A used : ℕ) (E Q Ls d : ℕ → ℕ) : Prop where
  hd : ∀ i < k, d i < n
  hE : ∀ i < k, E i < B ^ (d i + 1)
  hlead : ∀ i < k, (E i / B ^ (d i)) % p ≠ 0
  hEb : ∀ i < k, ∀ c, dig B (E i) c ≤ 2 ^ tE - 1
  hQlt : ∀ i < k, Q i < B ^ n
  hQb : ∀ i < k, ∀ c, dig B (Q i) c ≤ 2 ^ tQ - 1
  hrow : ∀ i < k, E i + p * Q i = dig Y (BigM + ∑ i' ∈ Finset.range i, Ls i' * E i') i
  hLs : ∀ i < k, ∃ L, Ls i = L * Y ^ (i + 1) ∧ L < Y ^ (K - i - 1) ∧
    ∀ j, dig Y L j ≤ 2 ^ tL - 1
  hbit : ∀ i < k, used.testBit (d i) = true
  hinj : ∀ i < k, ∀ i' < k, d i = d i' → i = i'
  hAcc : A = (BigM + ∑ i ∈ Finset.range k, Ls i * E i) / Y ^ k

lemma sum_upd (Ls E : ℕ → ℕ) (k L' E' : ℕ) {i : ℕ} (hi : i ≤ k) :
    ∑ i' ∈ Finset.range i, Function.update Ls k L' i' * Function.update E k E' i' =
      ∑ i' ∈ Finset.range i, Ls i' * E i' :=
  Finset.sum_congr rfl fun i' hi' => by
    have : i' ≠ k := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi') hi)
    rw [Function.update_of_ne this, Function.update_of_ne this]

theorem elimGo_sound {p n K tE tL tQ w LM EMr QMr BigM : ℕ} (orc : ℕ → ℕ → ℕ × ℕ × ℕ)
    (hw : 0 < w) (hn : 0 < n) (htE : tE ≤ w) (htQ : tQ ≤ w) (htL : tL ≤ w * n)
    (hLM : LM = (2 ^ tL - 1) * gs (w * n) K) (hEM : EMr = (2 ^ tE - 1) * gs w n)
    (hQM : QMr = (2 ^ tQ - 1) * gs w n) :
    ∀ (f k AccS used : ℕ) (E Q Ls d : ℕ → ℕ), k + f = K →
      Inv p n K tE tL tQ (2 ^ w) (2 ^ (w * n)) BigM k (AccS >>> 64) used E Q Ls d →
      elimGo p w n K LM EMr QMr orc f k AccS used = true →
      ∃ (E Q Ls d : ℕ → ℕ) (A used : ℕ),
        Inv p n K tE tL tQ (2 ^ w) (2 ^ (w * n)) BigM K A used E Q Ls d
  | 0, k, AccS, used, E, Q, Ls, d, hk, inv, _ => by
    have hkK : k = K := by omega
    subst hkK
    exact ⟨E, Q, Ls, d, _, used, inv⟩
  | f + 1, k, AccS, used, E, Q, Ls, d, hk, inv, h => by
    rcases horc : orc k AccS with ⟨EkS, LS, dk⟩
    simp only [elimGo, horc, forceN_eq, rowOK] at h
    generalize EkS >>> 64 = Ek at h
    generalize LS >>> 64 = L at h
    generalize hA : AccS >>> 64 = A at h inv
    rw [Bool.cond_eq_true_distrib] at h
    by_cases hc : (Nat.blt dk n && Nat.beq (Ek >>> (w * (dk + 1))) 0 &&
          !(Nat.beq ((Ek >>> (w * dk)) % p) 0) && Nat.beq (Ek &&& EMr) Ek &&
          (Nat.beq (Ek + p * (((A &&& (2 ^ (w * n) - 1)) - Ek) / p)) (A &&& (2 ^ (w * n) - 1)) &&
            Nat.beq ((((A &&& (2 ^ (w * n) - 1)) - Ek) / p) &&& QMr)
              (((A &&& (2 ^ (w * n) - 1)) - Ek) / p)) &&
          Nat.beq (L &&& LM) L && Nat.beq (L >>> (w * n * (K - k - 1))) 0 &&
          !(Nat.testBit used dk)) = true
    · simp only [hc, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, cE⟩, cR, cQ⟩, c4⟩, c5⟩, c6⟩ := hc
      replace c2 := Nat.eq_of_beq_eq_true c2
      replace cE := Nat.eq_of_beq_eq_true cE
      replace cR := Nat.eq_of_beq_eq_true cR
      replace cQ := Nat.eq_of_beq_eq_true cQ
      replace c4 := Nat.eq_of_beq_eq_true c4
      replace c5 := Nat.eq_of_beq_eq_true c5
      generalize ((A &&& (2 ^ (w * n) - 1)) - Ek) / p = Qk at cR cQ
      rw [Nat.and_two_pow_sub_one_eq_mod] at cR
      rw [Nat.shiftRight_eq_div_pow] at c2 c5
      have hYpos : 0 < 2 ^ (w * n) := by positivity
      have c2' : Ek < (2 ^ w) ^ (dk + 1) := by
        rw [← pow_mul]
        rcases (Nat.div_eq_zero_iff).mp c2 with h0 | h0
        · exact absurd h0 (by positivity)
        · exact h0
      have c3' : (Ek / (2 ^ w) ^ dk) % p ≠ 0 := by
        intro h0
        rw [Nat.shiftRight_eq_div_pow, pow_mul, h0] at c3
        exact absurd c3 (by decide)
      have c5' : L < (2 ^ (w * n)) ^ (K - k - 1) := by
        rw [← pow_mul]
        rcases (Nat.div_eq_zero_iff).mp c5 with h0 | h0
        · exact absurd h0 (by positivity)
        · exact h0
      obtain ⟨-, m2⟩ := mask_spec (Nat.mul_pos hw hn) htL K L (by rw [← hLM]; exact c4)
      obtain ⟨-, mE⟩ := mask_spec hw htE n Ek (by rw [← hEM]; exact cE)
      obtain ⟨mQ1, mQ2⟩ := mask_spec hw htQ n Qk (by rw [← hQM]; exact cQ)
      refine elimGo_sound orc hw hn htE htQ htL hLM hEM hQM f (k + 1) _ _ (Function.update E k Ek)
        (Function.update Q k Qk) (Function.update Ls k (L * (2 ^ (w * n)) ^ (k + 1)))
        (Function.update d k dk) (by omega) ?_ h
      have upE : ∀ i < k, Function.update E k Ek i = E i :=
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have upQ : ∀ i < k, Function.update Q k Qk i = Q i :=
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have upL : ∀ i < k, Function.update Ls k (L * (2 ^ (w * n)) ^ (k + 1)) i = Ls i :=
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have upd : ∀ i < k, Function.update d k dk i = d i :=
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have cases_lt : ∀ i, i < k + 1 → i < k ∨ i = k := fun i hi => by omega
      rw [sal_shr]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upd i hi]; exact inv.hd i hi
        · rw [Function.update_self]; exact c1
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upd i hi, upE i hi]; exact inv.hE i hi
        · rw [Function.update_self, Function.update_self]; exact c2'
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upd i hi, upE i hi]; exact inv.hlead i hi
        · rw [Function.update_self, Function.update_self]; exact c3'
      · intro i hi c
        rcases cases_lt i hi with hi | rfl
        · rw [upE i hi]; exact inv.hEb i hi c
        · rw [Function.update_self]; exact mE c
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upQ i hi]; exact inv.hQlt i hi
        · rw [Function.update_self]; exact mQ1
      · intro i hi c
        rcases cases_lt i hi with hi | rfl
        · rw [upQ i hi]; exact inv.hQb i hi c
        · rw [Function.update_self]; exact mQ2 c
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upE i hi, upQ i hi, sum_upd _ _ _ _ _ (Nat.le_of_lt hi)]; exact inv.hrow i hi
        · rw [Function.update_self, Function.update_self, sum_upd _ _ _ _ _ le_rfl, cR, inv.hAcc]
          rfl
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upL i hi]; exact inv.hLs i hi
        · rw [Function.update_self]; exact ⟨L, rfl, c5', m2⟩
      · intro i hi
        rcases cases_lt i hi with hi | rfl
        · rw [upd i hi, Nat.testBit_or, inv.hbit i hi, Bool.true_or]
        · rw [Function.update_self, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
      · intro i hi i' hi' hdd
        rcases cases_lt i hi with hi | rfl <;> rcases cases_lt i' hi' with hi' | rfl
        · rw [upd i hi, upd i' hi'] at hdd; exact inv.hinj i hi i' hi' hdd
        · rw [upd i hi, Function.update_self] at hdd
          have := inv.hbit i hi; rw [hdd, c6] at this; exact absurd this (by simp)
        · rw [upd i' hi', Function.update_self] at hdd
          have := inv.hbit i' hi'; rw [← hdd, c6] at this; exact absurd this (by simp)
        · rfl
      · rw [Finset.sum_range_succ, Function.update_self, Function.update_self,
          sum_upd _ _ _ _ _ le_rfl, inv.hAcc, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← pow_succ, ← add_assoc, mul_right_comm, Nat.add_mul_div_right _ _ (by positivity)]
    · simp only [hc] at h; exact absurd h (by simp)

end Fast
end Saari.EqualMass
