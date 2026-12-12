import Saari.EqualMassDimOne.TriangleRPAlg
import Mathlib.Data.ZMod.Basic

/-!
# Equal-Mass, dimension one: products modulo `P` by one multiplication of packed integers

`rmulC P ta tb a b = rmul P a b` (`rmulC_eq`, unconditionally).  When its runtime check passes,
`rmulC` returns a plain computation: the digits of `a(B) · b(B)` reduced modulo `P(B)`, where the
lists are packed in `α` at `B = 2^s`.  The check is the congruence
`a(B) · b(B) ≡ c(B) (mod P(B))` together with size tests; it implies `c = rmul P a b` because `B` is
a root of `P` modulo `P(B)` (`rmul_eq_of_mod`).
-/

namespace Saari.EqualMass
namespace Elim
namespace Pk
open RP

/-- All entries bounded by `M` in absolute value. -/
def AB (M : ℤ) (l : List ℤ) : Prop := ∀ x ∈ l, |x| ≤ M

lemma AB.mono {M M' : ℤ} {l : List ℤ} (h : AB M l) (hM : M ≤ M') : AB M' l :=
  fun x hx => (h x hx).trans hM

lemma length_ladd' : ∀ a b : List ℤ, (ladd a b).length = max a.length b.length
  | [], b => by simp [ladd]
  | x :: xs, [] => by simp [ladd]
  | x :: xs, y :: ys => by simp [ladd, length_ladd' xs ys, Nat.succ_max_succ]

lemma length_rmul_cons (P : List ℤ) (hd : 1 ≤ P.length) (c : ℤ) (cs b : List ℤ)
    (hb : b.length ≤ P.length) : (rmul P (c :: cs) b).length = P.length := by
  show (ladd (lsmul c b) (shiftRed P (rmul P cs b))).length = _
  have h1 : (lsmul c b).length = b.length := by simp [lsmul]
  have h2 : (shiftRed P (rmul P cs b)).length = P.length := by
    unfold shiftRed
    rw [length_ladd', List.length_map, List.length_cons, List.length_take]
    omega
  rw [length_ladd', h1, h2]
  omega

lemma ab_ladd {U V : ℤ} (hU : 0 ≤ U) (hV : 0 ≤ V) : ∀ a b : List ℤ, AB U a → AB V b →
    AB (U + V) (ladd a b)
  | [], b, _, hb => fun x hx => (hb x (by simpa [ladd] using hx)).trans (by linarith)
  | y :: ys, [], ha, _ => fun x hx => (ha x (by simpa [ladd] using hx)).trans (by linarith)
  | y :: ys, z :: zs, ha, hb => by
    intro x hx
    simp only [ladd, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (abs_add_le _ _).trans (add_le_add (ha y (by simp)) (hb z (by simp)))
    · exact ab_ladd hU hV ys zs (fun w hw => ha w (by simp [hw])) (fun w hw => hb w (by simp [hw]))
        x hx

lemma ab_lsmul {M : ℤ} (c : ℤ) {b : List ℤ} (hb : AB M b) : AB (|c| * M) (lsmul c b) := by
  intro x hx
  simp only [lsmul, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb y hy) (abs_nonneg c)

lemma ab_shiftRed (P : List ℤ) {V : ℤ} (hV : 0 ≤ V) {v : List ℤ} (hv : AB V v) :
    AB ((1 + pmax P) * V) (shiftRed P v) := by
  have ht : |v.getD (P.length - 1) 0| ≤ V := by
    rcases getD_mem_or v (P.length - 1) (0 : ℤ) with h | h
    · exact hv _ h
    · rw [h]; simpa using hV
  have h1 : AB V (0 :: v.take (P.length - 1)) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using hV
    · exact hv x (List.mem_of_mem_take hx)
  have h2 : AB (pmax P * V) (P.map fun p => -p * v.getD (P.length - 1) 0) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    rw [abs_mul, abs_neg]
    exact mul_le_mul (le_pmax P p hp) ht (abs_nonneg _) (pmax_nonneg P)
  have := ab_ladd hV (mul_nonneg (pmax_nonneg P) hV) _ _ h1 h2
  unfold shiftRed
  exact this.mono (le_of_eq (by ring))

lemma ab_rmul (P : List ℤ) {Ma Mb : ℤ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) {b : List ℤ}
    (hb : AB Mb b) : ∀ a : List ℤ, AB Ma a →
      AB (hornM (1 + pmax P) (Ma * Mb) a.length) (rmul P a b)
  | [], _ => fun x hx => by simp [rmul] at hx
  | c :: cs, ha => by
    have hp : (0 : ℤ) ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
    have ih := ab_rmul P hMa hMb hb cs fun w hw => ha w (by simp [hw])
    have hH := hornM_nonneg hp (mul_nonneg hMa hMb) cs.length
    have := ab_ladd (mul_nonneg (abs_nonneg c) hMb) (mul_nonneg hp hH) _ _ (ab_lsmul c hb)
      (ab_shiftRed P hH ih)
    refine this.mono ?_
    show _ ≤ Ma * Mb + (1 + pmax P) * hornM (1 + pmax P) (Ma * Mb) cs.length
    have := mul_le_mul_of_nonneg_right (ha c (by simp)) hMb
    linarith

lemma two_abs_lev {B M : ℤ} (hB : 0 ≤ B) (hM : 2 * M + 1 ≤ B) : ∀ l : List ℤ, AB M l →
    2 * |lev B l| ≤ B ^ l.length - 1
  | [], _ => by simp [lev]
  | c :: cs, h => by
    have ih := two_abs_lev hB hM cs fun w hw => h w (by simp [hw])
    have hc := h c (by simp)
    have h1 : |c + B * lev B cs| ≤ |c| + B * |lev B cs| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hB]
    have h2 : B * (2 * |lev B cs|) ≤ B * (B ^ cs.length - 1) := mul_le_mul_of_nonneg_left ih hB
    simp only [lev, List.length_cons, pow_succ]
    nlinarith

lemma lev_inj {B M1 M2 : ℤ} (h : M1 + M2 < B) : ∀ u v : List ℤ, u.length = v.length →
    AB M1 u → AB M2 v → lev B u = lev B v → u = v
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: xs, y :: ys, hl, hu, hv, he => by
    simp only [lev] at he
    have hx := hu x (by simp)
    have hy := hv y (by simp)
    have hd : B ∣ x - y := ⟨lev B ys - lev B xs, by linarith⟩
    have hlt : |x - y| < B := lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hx hy)) h
    have hxy : x - y = 0 := Int.eq_zero_of_abs_lt_dvd hd hlt
    have hB : B ≠ 0 := by
      have := abs_nonneg (x - y)
      intro h0; rw [h0] at hlt; linarith
    have he' : lev B xs = lev B ys := by
      have : B * (lev B xs - lev B ys) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hB
      · linarith
    rw [lev_inj h xs ys (by simpa using hl) (fun w hw => hu w (by simp [hw]))
      (fun w hw => hv w (by simp [hw])) he']
    congr 1
    linarith

lemma map_lev {S : Type*} [CommRing S] (φ : ℤ →+* S) (B : ℤ) : ∀ l : List ℤ,
    φ (lev B l) = lev (φ B) (l.map φ)
  | [] => by simp [lev]
  | c :: cs => by simp only [lev, List.map_cons, map_add, map_mul, map_lev φ B cs]

/-- **A product modulo `P` from one congruence of packed integers.** -/
theorem rmul_eq_of_mod {P a b c : List ℤ} {B Ma Mb : ℤ} (hd : 1 ≤ P.length) (ha : a ≠ [])
    (hb : b.length ≤ P.length) (hc : c.length = P.length) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (hA : AB Ma a) (hB : AB Mb b) (hC : AB (hornM (1 + pmax P) (Ma * Mb) a.length) c)
    (h4 : 4 * hornM (1 + pmax P) (Ma * Mb) a.length < B) (hP : 0 ≤ lev B P)
    (hm : (lev B a * lev B b - lev B c) % (B ^ P.length + lev B P) = 0) : rmul P a b = c := by
  obtain ⟨c0, cs, rfl⟩ : ∃ c0 cs, a = c0 :: cs := List.exists_cons_of_ne_nil ha
  set Mr := hornM (1 + pmax P) (Ma * Mb) (c0 :: cs).length with hMr
  have hp : (0 : ℤ) ≤ 1 + pmax P := by have := pmax_nonneg P; linarith
  have hMr0 : 0 ≤ Mr := hornM_nonneg hp (mul_nonneg hMa hMb) _
  have hB0 : 0 ≤ B := by linarith
  set N := B ^ P.length + lev B P with hN
  have hR := ab_rmul P hMa hMb hB (c0 :: cs) hA
  have hlen := length_rmul_cons P hd c0 cs b hb
  -- `B` is a root of `P` modulo `N`
  let φ : ℤ →+* ZMod N.natAbs := Int.castRingHom _
  have hx : φ B ^ (P.map φ).length + lev (φ B) (P.map φ) = 0 := by
    rw [List.length_map, ← map_lev, ← map_pow, ← map_add]
    show ((N : ℤ) : ZMod N.natAbs) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have h1 : φ (lev B (rmul P (c0 :: cs) b)) = φ (lev B (c0 :: cs)) * φ (lev B b) := by
    rw [map_lev, map_rmul, lev_rmul _ _ (by simpa using hd) hx _ _ (by simpa using hb),
      ← map_lev, ← map_lev]
  have h2 : N ∣ lev B (rmul P (c0 :: cs) b) - lev B (c0 :: cs) * lev B b := by
    have : φ (lev B (rmul P (c0 :: cs) b) - lev B (c0 :: cs) * lev B b) = 0 := by
      rw [map_sub, map_mul, h1, sub_self]
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
    exact Int.natAbs_dvd.mp h'
  have h3 : N ∣ lev B (rmul P (c0 :: cs) b) - lev B c := by
    have := dvd_add h2 (Int.dvd_of_emod_eq_zero hm)
    rwa [show lev B (rmul P (c0 :: cs) b) - lev B (c0 :: cs) * lev B b +
      (lev B (c0 :: cs) * lev B b - lev B c) = lev B (rmul P (c0 :: cs) b) - lev B c by ring]
      at this
  have b1 := two_abs_lev hB0 (by linarith) _ hR
  have b2 := two_abs_lev hB0 (by linarith) _ hC
  rw [hlen] at b1
  rw [hc] at b2
  have hlt : |lev B (rmul P (c0 :: cs) b) - lev B c| < N := by
    have := abs_sub (lev B (rmul P (c0 :: cs) b)) (lev B c)
    linarith
  have hz := Int.eq_zero_of_abs_lt_dvd h3 hlt
  exact lev_inj (B := B) (M1 := Mr) (M2 := Mr) (by linarith) _ _ (by rw [hlen, hc]) hR hC (by linarith)

/-! ## The computation -/

/-- `2^sh · l(2^s)` by shifts. -/
def pkS (s : ℕ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: xs, sh =>
    (if 0 ≤ x then ((x.natAbs <<< sh : ℕ) : ℤ) else -((x.natAbs <<< sh : ℕ) : ℤ)) +
      pkS s xs (sh + s)

lemma pkS_eq (s : ℕ) : ∀ (l : List ℤ) (sh : ℕ),
    pkS s l sh = ((2 ^ sh : ℕ) : ℤ) * lev ((2 ^ s : ℕ) : ℤ) l
  | [], _ => by simp [pkS, lev]
  | x :: xs, sh => by
    have hx : (if 0 ≤ x then ((x.natAbs <<< sh : ℕ) : ℤ) else -((x.natAbs <<< sh : ℕ) : ℤ)) =
        ((2 ^ sh : ℕ) : ℤ) * x := by
      rw [Nat.shiftLeft_eq]
      split_ifs with h
      · push_cast; rw [abs_of_nonneg h]; ring
      · push_cast; rw [abs_of_neg (by linarith)]; ring
    simp only [pkS, lev, hx, pkS_eq s xs (sh + s)]
    push_cast
    ring

/-- Balanced digits (slot width `s`, mask `m = 2^s - 1`, offset `o = 2^(s-1)`). -/
def dgZ (s m : ℕ) (o : ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, x => (((x &&& m : ℕ) : ℤ) - o) :: dgZ s m o n (x >>> s)

/-- Slot width for operands below `2^ta`, `2^tb`. -/
def slot (ta tb : ℕ) : ℕ := ta + tb + 48

/-- Packed monic `P`. -/
def pkP (P : List ℤ) (s : ℕ) : ℤ := ((2 ^ (s * P.length) : ℕ) : ℤ) + pkS s P 0

/-- The plain computation: digits of the balanced remainder of `a(B) b(B)` modulo `P(B)`. -/
def wit (P : List ℤ) (s : ℕ) (a b : List ℤ) : List ℤ :=
  dgZ s (2 ^ s - 1) ((2 ^ (s - 1) : ℕ) : ℤ) P.length
    ((if 2 * ((pkS s a 0 * pkS s b 0) % pkP P s) < pkP P s then (pkS s a 0 * pkS s b 0) % pkP P s
      else (pkS s a 0 * pkS s b 0) % pkP P s - pkP P s) +
      ((2 ^ (s - 1) * ((2 ^ (s * P.length) - 1) / (2 ^ s - 1)) : ℕ) : ℤ)).toNat

/-- The runtime check of `wit`. -/
def chkC (P : List ℤ) (ta tb : ℕ) (a b : List ℤ) : Bool :=
  decide (1 ≤ P.length) && !a.isEmpty && decide (b.length ≤ P.length) &&
  decide ((wit P (slot ta tb) a b).length = P.length) &&
  (a.all fun x => decide (|x| ≤ ((2 ^ ta : ℕ) : ℤ))) &&
  (b.all fun x => decide (|x| ≤ ((2 ^ tb : ℕ) : ℤ))) &&
  ((wit P (slot ta tb) a b).all fun x => decide (|x| ≤
    hornM (1 + pmax P) (((2 ^ ta : ℕ) : ℤ) * ((2 ^ tb : ℕ) : ℤ)) a.length)) &&
  decide (4 * hornM (1 + pmax P) (((2 ^ ta : ℕ) : ℤ) * ((2 ^ tb : ℕ) : ℤ)) a.length <
    ((2 ^ slot ta tb : ℕ) : ℤ)) &&
  decide (0 ≤ pkS (slot ta tb) P 0) &&
  decide ((pkS (slot ta tb) a 0 * pkS (slot ta tb) b 0 -
    pkS (slot ta tb) (wit P (slot ta tb) a b) 0) % pkP P (slot ta tb) = 0)

/-- `rmul`, computed by one multiplication of packed integers when the check passes. -/
def rmulC (P : List ℤ) (ta tb : ℕ) (a b : List ℤ) : List ℤ :=
  if chkC P ta tb a b = true then wit P (slot ta tb) a b else rmul P a b

theorem rmulC_eq (P : List ℤ) (ta tb : ℕ) (a b : List ℤ) : rmulC P ta tb a b = rmul P a b := by
  unfold rmulC
  split_ifs with h
  · simp only [chkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    have e : ∀ l : List ℤ, pkS (slot ta tb) l 0 = lev ((2 ^ slot ta tb : ℕ) : ℤ) l := fun l => by
      rw [pkS_eq, pow_zero, Nat.cast_one, one_mul]
    rw [e] at h9
    rw [e, e, e, pkP, e] at h10
    have hpow : ((2 ^ (slot ta tb * P.length) : ℕ) : ℤ) = ((2 ^ slot ta tb : ℕ) : ℤ) ^ P.length := by
      push_cast
      rw [pow_mul]
    rw [hpow] at h10
    exact (rmul_eq_of_mod (B := ((2 ^ slot ta tb : ℕ) : ℤ)) h1 h2 h3 h4 (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) h5 h6 h7 h8 h9 h10).symm
  · rfl

end Pk
end Elim
end Saari.EqualMass
