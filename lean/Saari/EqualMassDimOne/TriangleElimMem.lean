import Saari.EqualMassDimOne.TriangleElimIndepFastProf

/-!
# Equal-Mass, dimension one: memory-bounded evaluation in `ℤ[α]/(P)` on single natural numbers

The kernel keeps every intermediate value of one declaration alive, so the cost of a check is the
total size of all numbers it creates.  This module evaluates products modulo `P` on *one* natural
number per element: `α ↦ 2^s` is a ring homomorphism `ℤ[α]/(P) → ℤ/(M)`, `M = P(2^s)`, so a product
is one multiplication (and, where wanted, one `% M`).  Nothing is unpacked between operations.

* `pkT`: packing of digits by pairing (`pkT_eq`), `gsN`, `nN` (`nN_eq`): the modulus;
* `vz`: the value of a component list in `ZMod M`, additive and multiplicative (`vz_rmul`);
* `dec`, `dec_eq`: a component list with a size bound is recovered from its value modulo `M`;
* `Good`: size bounds (as exponents of two), nonemptiness and full length along `+`, `-`, `*`;
* `resG2N`, `resG4N`: the two resultant formulas on natural numbers, with lazy reductions.
-/

open scoped Polynomial
open Polynomial

namespace Saari.EqualMass
namespace Elim
namespace Mem
open RP ElimDet Cert Fast Pk

/-! ## Packing natural digits -/

/-- Horner with shifts. -/
def hornS (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + (hornS s cs <<< s)

lemma hornS_eq (s : ℕ) : ∀ l, hornS s l = evN s l
  | [] => rfl
  | c :: cs => by rw [hornS, evN, hornS_eq s cs, Nat.shiftLeft_eq, Nat.mul_comm]

/-- Combine adjacent digits. -/
def pair (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: l => (x + (y <<< s)) :: pair s l

lemma evN_pair (s : ℕ) : ∀ l, evN (2 * s) (pair s l) = evN s l
  | [] => rfl
  | [x] => by simp [pair, evN]
  | x :: y :: l => by
    rw [pair, evN, evN_pair s l, evN, evN, Nat.shiftLeft_eq, show 2 * s = s + s by ring, pow_add]
    ring

/-- Packing of digits at slot width `s` by repeated pairing (`f` rounds, then Horner). -/
def pkT : ℕ → ℕ → List ℕ → ℕ
  | 0, s, l => hornS s l
  | _ + 1, _, [] => 0
  | _ + 1, _, [x] => x
  | f + 1, s, x :: y :: l => pkT f (2 * s) (pair s (x :: y :: l))

lemma pkT_eq : ∀ (f s : ℕ) (l : List ℕ), pkT f s l = evN s l
  | 0, s, l => hornS_eq s l
  | f + 1, s, [] => rfl
  | f + 1, s, [x] => by simp [pkT, evN]
  | f + 1, s, x :: y :: l => by rw [pkT, pkT_eq f, evN_pair]

/-- `∑_{i<d} 2^(s i)` by pairing. -/
def gsN (s d : ℕ) : ℕ := pkT d s (List.replicate d 1)

lemma gsN_eq {s : ℕ} (hs : 0 < s) (d : ℕ) : gsN s d = gs s d := by
  rw [gsN, pkT_eq]
  induction d with
  | zero => simp [evN, gs_zero]
  | succ n ih => rw [List.replicate_succ, evN, ih, gs_succ hs]

lemma evN_append_one (s : ℕ) : ∀ l : List ℕ, evN s (l ++ [1]) = evN s l + 2 ^ (s * l.length)
  | [] => by simp [evN]
  | c :: cs => by
    rw [List.cons_append, evN, evN_append_one s cs, evN, List.length_cons, Nat.mul_succ, pow_add]
    ring

lemma lev_eq_evalListInt (B : ℤ) : ∀ l : List ℤ, lev B l = evalListInt B l
  | [] => rfl
  | c :: cs => by rw [lev, evalListInt, lev_eq_evalListInt B cs]

lemma dgZ_eq_ud (s : ℕ) (o : ℤ) : ∀ n x, dgZ s (2 ^ s - 1) o n x = ud s o n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [dgZ, ud, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, dgZ_eq_ud s o n]

/-! ## The modulus -/

/-- `P(2^s)` for the monic polynomial with lower coefficients `P`. -/
def NZ (P : List ℤ) (s : ℕ) : ℤ := ((2 ^ s : ℕ) : ℤ) ^ P.length + lev ((2 ^ s : ℕ) : ℤ) P

/-- The offset digits of `P` followed by the leading `1`. -/
def nDig (P : List ℤ) : List ℕ := (P.map fun p => (p + 16).toNat) ++ [1]

/-- The modulus as a natural number (`g` is the value of `gs s P.length`). -/
def nNG (g : ℕ) (P : List ℤ) (s : ℕ) : ℕ := pkT (P.length + 1) s (nDig P) - (g <<< 4)

/-- Runtime conditions of `nNG`. -/
def nNokG (g : ℕ) (P : List ℤ) (s : ℕ) : Bool :=
  Nat.ble 1 s && P.all (fun p => decide (0 ≤ p + 16)) &&
    Nat.ble (g <<< 4) (pkT (P.length + 1) s (nDig P)) &&
    Nat.ble (1 <<< (s * P.length)) (nNG g P s)

lemma nNG_eq {g : ℕ} {P : List ℤ} {s : ℕ} (hg : 0 < s → g = gs s P.length)
    (h : nNokG g P s = true) :
    0 < s ∧ ((nNG g P s : ℕ) : ℤ) = NZ P s ∧ ((2 ^ s : ℕ) : ℤ) ^ P.length ≤ NZ P s := by
  simp only [nNokG, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hP⟩, hle⟩, hge⟩ := h
  have hs' : 0 < s := hs
  have hg' := hg hs'
  have key := evalListInt_add_gs hs' 16 P hP
  have e1 : ((nNG g P s : ℕ) : ℤ) = NZ P s := by
    rw [nNG, Nat.cast_sub hle, pkT_eq, nDig, evN_append_one, List.length_map, Nat.shiftLeft_eq,
      hg', NZ, lev_eq_evalListInt]
    have key' : ((evN s (P.map fun p => (p + 16).toNat) : ℕ) : ℤ) =
        evalListInt (Bq s) P + 16 * ((gs s P.length : ℕ) : ℤ) := key.symm
    push_cast
    rw [key', Bq]
    push_cast
    rw [pow_mul]
    ring
  refine ⟨hs', e1, ?_⟩
  rw [← e1]
  have : (2 ^ (s * P.length) : ℕ) ≤ nNG g P s := by rwa [Nat.one_shiftLeft] at hge
  calc ((2 ^ s : ℕ) : ℤ) ^ P.length = ((2 ^ (s * P.length) : ℕ) : ℤ) := by push_cast; rw [pow_mul]
    _ ≤ _ := by exact_mod_cast this

/-- The modulus as a natural number. -/
def nN (P : List ℤ) (s : ℕ) : ℕ := nNG (gsN s P.length) P s

/-- Runtime conditions of `nN`. -/
def nNok (P : List ℤ) (s : ℕ) : Bool := nNokG (gsN s P.length) P s

lemma nN_eq {P : List ℤ} {s : ℕ} (h : nNok P s = true) :
    0 < s ∧ ((nN P s : ℕ) : ℤ) = NZ P s ∧ ((2 ^ s : ℕ) : ℤ) ^ P.length ≤ NZ P s :=
  nNG_eq (fun hs => gsN_eq hs _) h

/-! ## Values in `ZMod M` -/

/-- The value of a component list at `α = 2^s`, modulo `M`. -/
def vz (M s : ℕ) (z : List ℤ) : ZMod M := ((lev ((2 ^ s : ℕ) : ℤ) z : ℤ) : ZMod M)

lemma vz_ladd (M s : ℕ) (a b : List ℤ) : vz M s (ladd a b) = vz M s a + vz M s b := by
  simp [vz, lev_ladd]

lemma vz_lsub (M s : ℕ) (a b : List ℤ) : vz M s (lsub a b) = vz M s a - vz M s b := by
  simp [vz, lev_lsub]

lemma vz_rmul {P : List ℤ} {M s : ℕ} (hM : ((M : ℕ) : ℤ) = NZ P s) (hd : 1 ≤ P.length)
    (a b : List ℤ) (hb : b.length ≤ P.length) :
    vz M s (rmul P a b) = vz M s a * vz M s b := by
  let φ : ℤ →+* ZMod M := Int.castRingHom _
  have hx : φ ((2 ^ s : ℕ) : ℤ) ^ (P.map φ).length + lev (φ ((2 ^ s : ℕ) : ℤ)) (P.map φ) = 0 := by
    rw [List.length_map, ← map_lev, ← map_pow, ← map_add]
    show ((NZ P s : ℤ) : ZMod M) = 0
    rw [← hM]
    simp
  show φ (lev _ (rmul P a b)) = φ (lev _ a) * φ (lev _ b)
  rw [map_lev, map_rmul, lev_rmul _ _ (by simpa using hd) hx _ _ (by simpa using hb), ← map_lev,
    ← map_lev]

/-! ## Decoding -/

/-- The component list of the balanced residue of `n` modulo `M` (`g` is the value of
`gs s P.length`). -/
def decG (g : ℕ) (P : List ℤ) (s M n : ℕ) : List ℤ :=
  dgZ s ((1 <<< s) - 1) ((1 <<< (s - 1) : ℕ) : ℤ) P.length
    (bif Nat.ble ((M + 1) / 2) (n % M) then n % M + (g <<< (s - 1)) - M
      else n % M + (g <<< (s - 1)))

/-- The component list of the balanced residue of `n` modulo `M`. -/
def dec (P : List ℤ) (s M n : ℕ) : List ℤ := decG (gsN s P.length) P s M n

lemma two_pow_split {s : ℕ} (hs : 0 < s) : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  simp [pow_succ, mul_comm]

/-- **Decoding.**  A component list of full length with entries below `2^t`, `t + 2 ≤ s`, is the
decoded list of any natural number with the same value modulo `M = P(2^s)`. -/
theorem decG_eq {g : ℕ} {P : List ℤ} {s M n t : ℕ} {z : List ℤ} (hs : 0 < s)
    (hg : g = gs s P.length)
    (hM : ((M : ℕ) : ℤ) = NZ P s) (hP : ((2 ^ s : ℕ) : ℤ) ^ P.length ≤ NZ P s)
    (hn : ((n : ℕ) : ZMod M) = vz M s z) (hAB : AB ((2 ^ t : ℕ) : ℤ) z) (ht : t + 2 ≤ s)
    (hlen : z.length = P.length) : decG g P s M n = z := by
  set B : ℤ := ((2 ^ s : ℕ) : ℤ) with hB
  set o : ℤ := ((2 ^ (s - 1) : ℕ) : ℤ) with ho
  set y : ℤ := lev B z with hy
  have hBo : B = 2 * o := by
    rw [hB, ho]; push_cast; exact two_pow_split hs
  have ht4 : 4 * ((2 ^ t : ℕ) : ℤ) ≤ B := by
    have : (2 : ℕ) ^ (t + 2) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) ht
    have h' : ((2 ^ (t + 2) : ℕ) : ℤ) ≤ B := by rw [hB]; exact_mod_cast this
    rw [pow_succ, pow_succ] at h'
    push_cast at h' ⊢
    linarith
  have ht0 : (0 : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := Int.natCast_nonneg _
  have ht1 : (1 : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hB0 : 0 ≤ B := by linarith
  -- the value is small
  have b1 := two_abs_lev hB0 (by linarith) z hAB
  rw [hlen] at b1
  have hMpos : (0 : ℤ) < M := by
    rw [hM]
    have : (0 : ℤ) < B ^ P.length := by
      have : (0 : ℤ) < B := by linarith
      positivity
    linarith
  have hylt : 2 * |y| < (M : ℤ) := by rw [hM]; linarith
  -- congruence
  have hcong : ((n : ℕ) : ℤ) ≡ y [ZMOD (M : ℤ)] := by
    have : (((n : ℕ) : ℤ) : ZMod M) = ((y : ℤ) : ZMod M) := by
      rw [Int.cast_natCast]; exact hn
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp this
  set r : ℕ := n % M with hr
  have hrM : r < M := Nat.mod_lt _ (by exact_mod_cast hMpos)
  have hrc : ((r : ℕ) : ℤ) ≡ y [ZMOD (M : ℤ)] := by
    have h1 : ((r : ℕ) : ℤ) = ((n : ℕ) : ℤ) % (M : ℤ) := by rw [hr]; push_cast; rfl
    rw [h1]
    exact (Int.mod_modEq _ _).trans hcong
  obtain ⟨k, hk⟩ : (M : ℤ) ∣ (r : ℤ) - y := (Int.modEq_iff_dvd.mp hrc.symm)
  have hyabs := abs_lt.mp (show |y| < (M : ℤ) by have := abs_nonneg y; linarith)
  have hy2 := abs_le.mp (show |y| ≤ |y| from le_rfl)
  have hrM' : (r : ℤ) < M := by exact_mod_cast hrM
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg _
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have : k ≤ -1 := by omega
    have : (M : ℤ) * k ≤ -(M : ℤ) := by nlinarith
    have h2 : 2 * y < (M : ℤ) := by have := le_abs_self y; linarith
    linarith
  have hk1 : k ≤ 1 := by
    by_contra hneg
    have : 2 ≤ k := by omega
    have : 2 * (M : ℤ) ≤ (M : ℤ) * k := by nlinarith
    have h2 : -(M : ℤ) < 2 * y := by have := neg_abs_le y; linarith
    linarith
  -- digits
  have hdig : ∀ c ∈ z, 0 ≤ c + o ∧ c + o < ((2 ^ s : ℕ) : ℤ) := by
    intro c hc
    have := abs_le.mp (hAB c hc)
    rw [← hB, hBo]
    constructor <;> linarith
  have hud := ud_eval hs o z hdig
  have hnat := evalListInt_add_gs hs o z fun c hc => (hdig c hc).1
  rw [← lev_eq_evalListInt, Bq, ← hB, ← hy, hlen] at hnat hud
  have hoff : g <<< (s - 1) = 2 ^ (s - 1) * gs s P.length := by
    rw [Nat.shiftLeft_eq, hg, Nat.mul_comm]
  have harg : (bif Nat.ble ((M + 1) / 2) r then r + (g <<< (s - 1)) - M
      else r + (g <<< (s - 1))) = (y + o * ((gs s P.length : ℕ) : ℤ)).toNat := by
    rw [hoff]
    have hsum0 : 0 ≤ y + o * ((gs s P.length : ℕ) : ℤ) := by rw [hnat]; exact Int.natCast_nonneg _
    by_cases hle : (M + 1) / 2 ≤ r
    · rw [Nat.ble_eq_true_of_le hle, Bool.cond_true]
      have hk' : k = 1 := by
        by_contra hne
        have hk00 : k = 0 := by omega
        rw [hk00, mul_zero] at hk
        have : (y : ℤ) = r := by linarith
        have h2 : 2 * (r : ℤ) < M := by have := le_abs_self y; linarith
        omega
      rw [hk', mul_one] at hk
      have hyv : y = (r : ℤ) - M := by linarith
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast]
      rw [Int.toNat_of_nonneg hsum0, hyv]
      have hge : M ≤ r + 2 ^ (s - 1) * gs s P.length := by
        rw [hyv] at hsum0
        have : (0 : ℤ) ≤ ((r + 2 ^ (s - 1) * gs s P.length : ℕ) : ℤ) - M := by
          push_cast; rw [ho] at hsum0; push_cast at hsum0; linarith
        omega
      rw [Nat.cast_sub hge, ho]
      push_cast
      ring
    · have hf : Nat.ble ((M + 1) / 2) r = false := by
        rw [Bool.eq_false_iff]; intro h'; exact hle (Nat.le_of_ble_eq_true h')
      rw [hf, Bool.cond_false]
      have hk' : k = 0 := by
        by_contra hne
        have hk11 : k = 1 := by omega
        rw [hk11, mul_one] at hk
        have hyv : y = (r : ℤ) - M := by linarith
        have h2 : -(M : ℤ) < 2 * y := by have := neg_abs_le y; linarith
        omega
      rw [hk', mul_zero] at hk
      have hyv : y = (r : ℤ) := by linarith
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast]
      rw [Int.toNat_of_nonneg hsum0, hyv, ho]
      push_cast
      ring
  rw [decG, ← hr, harg, Nat.one_shiftLeft, Nat.one_shiftLeft, dgZ_eq_ud, ← ho]
  exact hud

theorem dec_eq {P : List ℤ} {s M n t : ℕ} {z : List ℤ} (hs : 0 < s)
    (hM : ((M : ℕ) : ℤ) = NZ P s) (hP : ((2 ^ s : ℕ) : ℤ) ^ P.length ≤ NZ P s)
    (hn : ((n : ℕ) : ZMod M) = vz M s z) (hAB : AB ((2 ^ t : ℕ) : ℤ) z) (ht : t + 2 ≤ s)
    (hlen : z.length = P.length) : dec P s M n = z :=
  decG_eq hs (gsN_eq hs _) hM hP hn hAB ht hlen

/-! ## Leaves -/

/-- A component list of any length as a natural number modulo `M` (entries at most `2^o` in
absolute value; `g` is the value of `gs s z.length`). -/
def leafG (g s o M : ℕ) (z : List ℤ) : ℕ :=
  bif Nat.ble (g <<< o) (pkT z.length s (z.map fun c => (c + ((1 <<< o : ℕ) : ℤ)).toNat)) then
    pkT z.length s (z.map fun c => (c + ((1 <<< o : ℕ) : ℤ)).toNat) - (g <<< o)
  else pkT z.length s (z.map fun c => (c + ((1 <<< o : ℕ) : ℤ)).toNat) + (M - (g <<< o))

/-- A component list of full length as a natural number modulo `M`. -/
def leafN (_P : List ℤ) (s o M : ℕ) (z : List ℤ) : ℕ := leafG (gsN s z.length) s o M z

/-- Entries at most `2^t` in absolute value (kernel test without allocations). -/
def abOK (t : ℕ) (z : List ℤ) : Bool := z.all fun c => Nat.ble c.natAbs (1 <<< t)

lemma abOK_AB {t : ℕ} {z : List ℤ} (h : abOK t z = true) : AB ((2 ^ t : ℕ) : ℤ) z := by
  intro c hc
  simp only [abOK, List.all_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at h
  have := h c hc
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

lemma AB.mono_exp {t t' : ℕ} {z : List ℤ} (h : AB ((2 ^ t : ℕ) : ℤ) z) (htt : t ≤ t') :
    AB ((2 ^ t' : ℕ) : ℤ) z :=
  h.mono (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) htt)

lemma leafG_val {g s o M : ℕ} {z : List ℤ} (hs : 0 < s) (hg : g = gs s z.length)
    (hz : AB ((2 ^ o : ℕ) : ℤ) z) (hle : Nat.ble (g <<< o) M = true) :
    ((leafG g s o M z : ℕ) : ZMod M) = vz M s z := by
  have hle' : g <<< o ≤ M := Nat.le_of_ble_eq_true hle
  have key := evalListInt_add_gs hs ((2 ^ o : ℕ) : ℤ) z fun c hc => by
    have := abs_le.mp (hz c hc); linarith
  have e : g <<< o = 2 ^ o * gs s z.length := by
    rw [Nat.shiftLeft_eq, hg, Nat.mul_comm]
  have key' : ((evN s (z.map fun c => (c + ((2 ^ o : ℕ) : ℤ)).toNat) : ℕ) : ℤ) =
      evalListInt (Bq s) z + ((2 ^ o : ℕ) : ℤ) * ((gs s z.length : ℕ) : ℤ) := key.symm
  rw [e] at hle'
  have hint : (((leafG g s o M z : ℕ) : ℤ) : ZMod M) = vz M s z := by
    unfold leafG
    rw [pkT_eq, Nat.one_shiftLeft, e]
    by_cases h : 2 ^ o * gs s z.length ≤ evN s (z.map fun c => (c + ((2 ^ o : ℕ) : ℤ)).toNat)
    · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, Nat.cast_sub h, key', vz, lev_eq_evalListInt, Bq]
      push_cast
      ring_nf
    · have hf : Nat.ble (2 ^ o * gs s z.length)
          (evN s (z.map fun c => (c + ((2 ^ o : ℕ) : ℤ)).toNat)) = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')
      rw [hf, Bool.cond_false, Nat.cast_add, key', Nat.cast_sub hle', vz, lev_eq_evalListInt, Bq]
      push_cast
      simp
  rwa [Int.cast_natCast] at hint

lemma leafN_val {P : List ℤ} {s o M : ℕ} {z : List ℤ} (hs : 0 < s)
    (hz : AB ((2 ^ o : ℕ) : ℤ) z)
    (hle : Nat.ble (gsN s z.length <<< o) M = true) :
    ((leafN P s o M z : ℕ) : ZMod M) = vz M s z :=
  leafG_val hs (gsN_eq hs _) hz hle

/-! ## Size bounds, nonemptiness and length -/

/-- Exponent of a size bound, nonemptiness flag, full-length flag. -/
structure TB (w : ℕ) where
  t : ℕ
  ne : Bool
  full : Bool

instance (w : ℕ) : Add (TB w) := ⟨fun a b => ⟨max a.t b.t + 1, a.ne || b.ne, a.full || b.full⟩⟩
instance (w : ℕ) : Sub (TB w) := ⟨fun a b => ⟨max a.t b.t + 1, a.ne || b.ne, a.full || b.full⟩⟩
instance (w : ℕ) : Mul (TB w) := ⟨fun a b => ⟨a.t + b.t + w, a.ne, a.ne⟩⟩

/-- The component list `z` has the properties recorded in `τ`. -/
structure Good (P : List ℤ) {w : ℕ} (z : List ℤ) (τ : TB w) : Prop where
  ab : AB ((2 ^ τ.t : ℕ) : ℤ) z
  ne : τ.ne = true → z ≠ []
  full : τ.full = true → z.length = P.length
  len : z.length ≤ P.length

lemma length_lsub' : ∀ a b : List ℤ, (lsub a b).length = max a.length b.length
  | [], b => by simp [lsub]
  | x :: xs, [] => by simp [lsub]
  | x :: xs, y :: ys => by simp [lsub, length_lsub' xs ys, Nat.succ_max_succ]

lemma ab_lsub {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) : ∀ a b : List ℤ, AB U a → AB V b →
    AB (U + V) (lsub a b)
  | [], b, _, hb => fun x hx => by
    simp only [lsub, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [abs_neg]
    exact (hb y hy).trans (by linarith)
  | y :: ys, [], ha, _ => fun x hx => (ha x (by simpa [lsub] using hx)).trans (by linarith)
  | y :: ys, z :: zs, ha, hb => by
    intro x hx
    simp only [lsub, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (abs_sub _ _).trans (add_le_add (ha y (by simp)) (hb z (by simp)))
    · exact ab_lsub hU hV ys zs (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
        x hx

lemma two_pow_add_le (a b : ℕ) : ((2 ^ a : ℕ) : ℤ) + ((2 ^ b : ℕ) : ℤ) ≤ ((2 ^ (max a b + 1) : ℕ) : ℤ) := by
  have h1 : (2 : ℕ) ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℕ) ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have : (2 : ℕ) ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by rw [pow_succ]; omega
  exact_mod_cast this

lemma ne_nil_of_length_pos {α : Type*} {l : List α} (h : 0 < l.length) : l ≠ [] := by
  rintro rfl; simp at h

section GoodOps
variable {P : List ℤ} {w : ℕ}

lemma Good.add {a b : List ℤ} {τa τb : TB w} (ha : Good P a τa) (hb : Good P b τb) :
    Good P (ladd a b) (τa + τb) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ab_ladd (Int.natCast_nonneg _) (Int.natCast_nonneg _) a b ha.ab hb.ab).mono
      (two_pow_add_le _ _)
  · intro h
    have h' : (τa.ne || τb.ne) = true := h
    rw [Bool.or_eq_true] at h'
    apply ne_nil_of_length_pos
    rw [length_ladd']
    rcases h' with h' | h'
    · exact lt_of_lt_of_le (List.length_pos_iff.mpr (ha.ne h')) (le_max_left _ _)
    · exact lt_of_lt_of_le (List.length_pos_iff.mpr (hb.ne h')) (le_max_right _ _)
  · intro h
    have h' : (τa.full || τb.full) = true := h
    rw [Bool.or_eq_true] at h'
    rw [length_ladd']
    have := ha.len; have := hb.len
    rcases h' with h' | h'
    · have := ha.full h'; omega
    · have := hb.full h'; omega
  · rw [length_ladd']; exact max_le ha.len hb.len

lemma Good.sub {a b : List ℤ} {τa τb : TB w} (ha : Good P a τa) (hb : Good P b τb) :
    Good P (lsub a b) (τa - τb) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ab_lsub (Int.natCast_nonneg _) (Int.natCast_nonneg _) a b ha.ab hb.ab).mono
      (two_pow_add_le _ _)
  · intro h
    have h' : (τa.ne || τb.ne) = true := h
    rw [Bool.or_eq_true] at h'
    apply ne_nil_of_length_pos
    rw [length_lsub']
    rcases h' with h' | h'
    · exact lt_of_lt_of_le (List.length_pos_iff.mpr (ha.ne h')) (le_max_left _ _)
    · exact lt_of_lt_of_le (List.length_pos_iff.mpr (hb.ne h')) (le_max_right _ _)
  · intro h
    have h' : (τa.full || τb.full) = true := h
    rw [Bool.or_eq_true] at h'
    rw [length_lsub']
    have := ha.len; have := hb.len
    rcases h' with h' | h'
    · have := ha.full h'; omega
    · have := hb.full h'; omega
  · rw [length_lsub']; exact max_le ha.len hb.len

lemma hornM_le {c M : ℤ} (hc : 0 ≤ c) (hM : 0 ≤ M) : ∀ n, hornM c M n ≤ M * (1 + c) ^ n
  | 0 => by simp [hornM, hM]
  | n + 1 => by
    have ih := hornM_le hc hM n
    have h1 : (1 : ℤ) ≤ (1 + c) ^ n := one_le_pow₀ (by linarith)
    show M + c * hornM c M n ≤ M * (1 + c) ^ (n + 1)
    have h2 : c * hornM c M n ≤ c * (M * (1 + c) ^ n) := mul_le_mul_of_nonneg_left ih hc
    have h3 : M ≤ M * (1 + c) ^ n := le_mul_of_one_le_right hM h1
    rw [pow_succ]
    nlinarith

lemma Good.mul (hd : 1 ≤ P.length) (hw : (2 + pmax P) ^ P.length ≤ ((2 ^ w : ℕ) : ℤ))
    {a b : List ℤ} {τa τb : TB w} (ha : Good P a τa) (hb : Good P b τb) :
    Good P (rmul P a b) (τa * τb) := by
  have hp0 := pmax_nonneg P
  have hfull : τa.ne = true → (rmul P a b).length = P.length := by
    intro h
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil (ha.ne h)
    exact length_rmul_cons P hd c cs b hb.len
  refine ⟨?_, ?_, hfull, length_rmul_le P hd a b hb.len⟩
  · have h0 := ab_rmul P (Int.natCast_nonneg _) (Int.natCast_nonneg _) hb.ab a ha.ab
    refine h0.mono ?_
    have hM0 : (0 : ℤ) ≤ ((2 ^ τa.t : ℕ) : ℤ) * ((2 ^ τb.t : ℕ) : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    refine (hornM_le (by linarith) hM0 a.length).trans ?_
    have h1 : (1 + (1 + pmax P)) ^ a.length ≤ (2 + pmax P) ^ P.length := by
      rw [show (1 : ℤ) + (1 + pmax P) = 2 + pmax P by ring]
      exact pow_le_pow_right₀ (by linarith) ha.len
    have h2 := h1.trans hw
    show _ ≤ ((2 ^ (τa.t + τb.t + w) : ℕ) : ℤ)
    rw [pow_add, pow_add]
    push_cast at h2 ⊢
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · intro h
    apply ne_nil_of_length_pos
    rw [hfull h]
    exact hd

end GoodOps

/-! ## The resultant formulas on natural numbers -/

/-- Reduction. -/
def md (M x : ℕ) : ℕ := x % M

/-- `x - y` modulo any divisor of `K`. -/
def sb (K x y : ℕ) : ℕ := bif Nat.ble y K then x + (K - y) else x + (K * y - y)

lemma cast_md (M x : ℕ) : ((md M x : ℕ) : ZMod M) = x := ZMod.natCast_mod x M

lemma cast_sb {M K : ℕ} (hK0 : 0 < K) (hK : ((K : ℕ) : ZMod M) = 0) (x y : ℕ) :
    ((sb K x y : ℕ) : ZMod M) = (x : ZMod M) - y := by
  unfold sb
  by_cases h : y ≤ K
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true]
    push_cast [Nat.cast_sub h]
    rw [hK]; ring
  · have hf : Nat.ble y K = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')
    rw [hf, Bool.cond_false]
    have h2 : y ≤ K * y := Nat.le_mul_of_pos_left y hK0
    push_cast [Nat.cast_sub h2]
    rw [hK]; ring

/-- `resG2` modulo `M` with lazy reductions (`K` a multiple of `M` above the subtracted terms). -/
def resG2N (M K two a b c b0 b1 b2 : ℕ) : ℕ :=
  b0 * md M (sb K (md M (a * a) * b0 + md M (sb K (b * b) (two * md M (a * c))) * b2)
      (md M (a * b) * b1))
    + b1 * md M (c * md M (sb K (a * b1) (b * b2))) + b2 * md M (md M (c * c) * b2)

lemma cast_resG2N {M K : ℕ} (hK0 : 0 < K) (hK : ((K : ℕ) : ZMod M) = 0)
    (two a b c b0 b1 b2 : ℕ) :
    ((resG2N M K two a b c b0 b1 b2 : ℕ) : ZMod M) =
      resG2 (two : ZMod M) (a : ZMod M) (b : ZMod M) (c : ZMod M) (b0 : ZMod M) (b1 : ZMod M)
        (b2 : ZMod M) := by
  simp only [resG2N, resG2, Nat.cast_add, Nat.cast_mul, cast_md, cast_sb hK0 hK]
  ring

/-- `resG4` modulo `M` with lazy reductions (`K`, `K3` multiples of `M` above the subtracted
terms; the first bracket is reduced once, from three factors). -/
def resG4N (M K K3 two a b c b0 b1 b2 b3 b4 : ℕ) : ℕ :=
  let ac := md M (a * c)
  let P2 := md M (sb K (b * b) (two * ac))
  let Q3 := md M (b * sb M P2 ac)
  let P4 := md M (sb K (b * Q3) (ac * P2))
  let a2 := md M (a * a)
  let a3 := md M (a2 * a)
  let c2 := md M (c * c)
  b0 * md M (sb K3 (a2 * a2 * b0 + a2 * P2 * b2 + P4 * b4) (a3 * b * b1 + a * Q3 * b3))
    + b1 * md M (c * md M (sb K (a3 * b1 + md M (a * P2) * b3) (md M (a2 * b) * b2 + Q3 * b4)))
    + b2 * md M (c2 * md M (sb K (a2 * b2 + P2 * b4) (md M (a * b) * b3)))
    + b3 * md M (md M (c2 * c) * md M (sb K (a * b3) (b * b4)))
    + b4 * md M (md M (c2 * c2) * b4)

lemma cast_resG4N {M K K3 : ℕ} (hM0 : 0 < M) (hK0 : 0 < K) (hK : ((K : ℕ) : ZMod M) = 0)
    (hK30 : 0 < K3) (hK3 : ((K3 : ℕ) : ZMod M) = 0) (two a b c b0 b1 b2 b3 b4 : ℕ) :
    ((resG4N M K K3 two a b c b0 b1 b2 b3 b4 : ℕ) : ZMod M) =
      resG4 (two : ZMod M) (a : ZMod M) (b : ZMod M) (c : ZMod M) (b0 : ZMod M) (b1 : ZMod M)
        (b2 : ZMod M) (b3 : ZMod M) (b4 : ZMod M) := by
  have hMM : ((M : ℕ) : ZMod M) = 0 := ZMod.natCast_self M
  simp only [resG4N, resG4, Nat.cast_add, Nat.cast_mul, cast_md, cast_sb hK0 hK,
    cast_sb hK30 hK3, cast_sb hM0 hMM]
  ring

/-! ## One product modulo `P` by one multiplication of natural numbers -/

/-- `gs s d` by one division (shifts instead of powers). -/
def gsS (s d : ℕ) : ℕ := ((1 <<< (s * d)) - 1) / ((1 <<< s) - 1)

lemma gsS_eq (s d : ℕ) : gsS s d = gs s d := by
  rw [gsS, gs, Nat.one_shiftLeft, Nat.one_shiftLeft]

/-- Runtime conditions of `rmulK`. -/
def okK (P : List ℤ) (w ta tb : ℕ) (a b : List ℤ) : Bool :=
  nNokG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2) && decide (1 ≤ P.length) &&
  decide ((2 + pmax P) ^ P.length ≤ ((2 ^ w : ℕ) : ℤ)) && abOK ta a && abOK tb b &&
  !a.isEmpty && Nat.ble a.length P.length && Nat.ble b.length P.length &&
  Nat.ble (gsS (ta + tb + w + 2) a.length <<< ta)
    (nNG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2)) &&
  Nat.ble (gsS (ta + tb + w + 2) b.length <<< tb)
    (nNG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2))

/-- `rmul` for operands below `2^ta`, `2^tb`: one multiplication and one reduction of natural
numbers, then the digits of the balanced residue. -/
def rmulK (P : List ℤ) (w ta tb : ℕ) (a b : List ℤ) : List ℤ :=
  if okK P w ta tb a b = true then
    decG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2)
      (nNG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2))
      (leafG (gsS (ta + tb + w + 2) a.length) (ta + tb + w + 2) ta
          (nNG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2)) a *
        leafG (gsS (ta + tb + w + 2) b.length) (ta + tb + w + 2) tb
          (nNG (gsS (ta + tb + w + 2) P.length) P (ta + tb + w + 2)) b)
  else rmul P a b

theorem rmulK_eq (P : List ℤ) (w ta tb : ℕ) (a b : List ℤ) : rmulK P w ta tb a b = rmul P a b := by
  unfold rmulK
  split_ifs with h
  · simp only [okK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hd⟩, hw⟩, ha⟩, hb⟩, hne⟩, hla⟩, hlb⟩, hga⟩, hgb⟩ := h
    obtain ⟨hs, hM, hP⟩ := nNG_eq (fun _ => gsS_eq _ _) hn
    have ga : Good P (w := w) a ⟨ta, true, false⟩ :=
      ⟨abOK_AB ha, fun _ => hne, fun h' => by simp at h', Nat.le_of_ble_eq_true hla⟩
    have gb : Good P (w := w) b ⟨tb, false, false⟩ :=
      ⟨abOK_AB hb, fun h' => by simp at h', fun h' => by simp at h', Nat.le_of_ble_eq_true hlb⟩
    have gm := ga.mul hd hw gb
    refine decG_eq hs (gsS_eq _ _) hM hP ?_ gm.ab le_rfl (gm.full rfl)
    rw [Nat.cast_mul, leafG_val hs (gsS_eq _ _) (abOK_AB ha) hga,
      leafG_val hs (gsS_eq _ _) (abOK_AB hb) hgb, vz_rmul hM hd a b (Nat.le_of_ble_eq_true hlb)]
  · rfl

end Mem
end Elim
end Saari.EqualMass
