/-
Dimension three, fast certificate: soundness of the checked elimination.  A successful run of
`elimChk` on the packed matrix `m` shows that the rows of `m` are independent modulo `p`.
-/
import Saari.EqualMassDimThree.FastPack
import Mathlib.Data.ZMod.Basic

namespace Saari.EqualMass
namespace Fast
open Finset

/-- Rows with nonzero leading entries at pairwise different positions are independent. -/
lemma echelon_zero {F : Type*} [Field F] {K n : ℕ} (e : ℕ → ℕ → F) (d : ℕ → ℕ)
    (hinj : ∀ i < K, ∀ i' < K, d i = d i' → i = i') (hd : ∀ i < K, d i < n)
    (hlead : ∀ i < K, e i (d i) ≠ 0) (hz : ∀ i < K, ∀ c, d i < c → e i c = 0)
    (v : ℕ → F) (hv : ∀ c < n, ∑ i ∈ range K, v i * e i c = 0) : ∀ i < K, v i = 0 := by
  classical
  by_contra hcon
  obtain ⟨i1, hi1, hv1⟩ : ∃ i, i < K ∧ v i ≠ 0 := by
    by_contra h'
    exact hcon fun i hi => by_contra fun hv => h' ⟨i, hi, hv⟩
  have hne : ((range K).filter fun i => v i ≠ 0).Nonempty := ⟨i1, by simp [hi1, hv1]⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ d hne
  rw [mem_filter, mem_range] at hi0
  have hs := hv (d i0) (hd i0 hi0.1)
  rw [Finset.sum_eq_single_of_mem i0 (mem_range.mpr hi0.1)] at hs
  · exact mul_ne_zero hi0.2 (hlead i0 hi0.1) hs
  · intro i hi hne'
    rw [mem_range] at hi
    by_cases hvi : v i = 0
    · rw [hvi, zero_mul]
    · have hle := hmax i (by simp [hi, hvi])
      have hlt : d i < d i0 := lt_of_le_of_ne hle fun h => hne' (hinj i hi i0 hi0.1 h)
      rw [hz i hi _ hlt, mul_zero]

/-- A strictly triangular fixed point is zero. -/
lemma tri_zero {F : Type*} [Field F] {K : ℕ} (u : ℕ → F) (a : ℕ → ℕ → F)
    (ha : ∀ i < K, ∀ j ≤ i, a i j = 0) (h : ∀ i < K, u i = ∑ j ∈ range K, u j * a i j) :
    ∀ i < K, u i = 0 := by
  classical
  by_contra hcon
  obtain ⟨i1, hi1, hu1⟩ : ∃ i, i < K ∧ u i ≠ 0 := by
    by_contra h'
    exact hcon fun i hi => by_contra fun hv => h' ⟨i, hi, hv⟩
  have hne : ((range K).filter fun i => u i ≠ 0).Nonempty := ⟨i1, by simp [hi1, hu1]⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ (fun i => i) hne
  rw [mem_filter, mem_range] at hi0
  apply hi0.2
  rw [h i0 hi0.1]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [mem_range] at hj
  by_cases hji : j ≤ i0
  · rw [ha i0 hi0.1 j hji, mul_zero]
  · by_cases huj : u j = 0
    · rw [huj, zero_mul]
    · exact absurd (hmax j (by simp [hj, huj])) hji

theorem indep_of_inv {p n K tE tL tQ w Mb BigM A used : ℕ} [Fact p.Prime]
    (hbE : (2 ^ tE - 1) + p * (2 ^ tQ - 1) < 2 ^ w)
    (hbM : Mb + K * ((2 ^ tL - 1) * (2 ^ tE - 1)) < 2 ^ w)
    (m : ℕ → ℕ → ℕ) (hm : ∀ j < K, ∀ c < n, m j c ≤ Mb)
    (hBig : BigM = packRowNat (2 ^ (w * n)) K (fun j => packRowNat (2 ^ w) n (m j)))
    {E Q Ls d : ℕ → ℕ}
    (inv : Inv p n K tE tL tQ (2 ^ w) (2 ^ (w * n)) BigM K A used E Q Ls d)
    (u : ℕ → ZMod p) (hu : ∀ c < n, ∑ j ∈ range K, u j * (m j c : ZMod p) = 0) :
    ∀ j < K, u j = 0 := by
  have hB : 0 < 2 ^ w := by positivity
  have hY : (2 : ℕ) ^ (w * n) = (2 ^ w) ^ n := pow_mul 2 w n
  rw [hY] at inv hBig
  generalize 2 ^ w = B at hB hbE hbM hBig inv
  have hYp : 0 < B ^ n := by positivity
  have hl0 : ∀ i < K, ∀ j ≤ i, dig (B ^ n) (Ls i) j = 0 := by
    intro i hi j hj
    obtain ⟨L, hL, -, -⟩ := inv.hLs i hi
    rw [hL]; exact dig_mul_pow_lt L (by omega)
  have hlb : ∀ i < K, ∀ j, dig (B ^ n) (Ls i) j ≤ 2 ^ tL - 1 := by
    intro i hi j
    obtain ⟨L, hL, -, hb⟩ := inv.hLs i hi
    rw [hL]
    by_cases hj : j < i + 1
    · rw [dig_mul_pow_lt L hj]; exact Nat.zero_le _
    · rw [dig_mul_pow_ge hYp L (Nat.le_of_not_lt hj)]; exact hb _
  have hLp : ∀ i < K, Ls i = packRowNat (B ^ n) K (dig (B ^ n) (Ls i)) := by
    intro i hi
    obtain ⟨L, hL, hlt, -⟩ := inv.hLs i hi
    refine (pack_dig hYp K _ ?_).symm
    rw [hL]
    calc L * (B ^ n) ^ (i + 1) < (B ^ n) ^ (K - i - 1) * (B ^ n) ^ (i + 1) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (B ^ n) ^ K := by rw [← pow_add]; congr 1; omega
  have hEn : ∀ i < K, E i < B ^ n := fun i hi =>
    lt_of_lt_of_le (inv.hE i hi) (Nat.pow_le_pow_right hB (inv.hd i hi))
  have hEp : ∀ i < K, E i = packRowNat B n (dig B (E i)) := fun i hi =>
    (pack_dig hB n _ (hEn i hi)).symm
  have hQp : ∀ i < K, Q i = packRowNat B n (dig B (Q i)) := fun i hi =>
    (pack_dig hB n _ (inv.hQlt i hi)).symm
  have key : ∀ j < K, ∀ c < n, dig B (E j) c + p * dig B (Q j) c =
      m j c + ∑ i ∈ range j, dig (B ^ n) (Ls i) j * dig B (E i) c := by
    intro j hj
    have h1 : ∀ i ∈ range j, Ls i * E i = packRowNat (B ^ n) K (fun r =>
        packRowNat B n (fun c => dig (B ^ n) (Ls i) r * dig B (E i) c)) := by
      intro i hi
      have hiK : i < K := lt_trans (mem_range.mp hi) hj
      rw [mul_comm (Ls i) (E i), show E i * Ls i = E i * packRowNat (B ^ n) K (dig (B ^ n) (Ls i))
        from congrArg _ (hLp i hiK), packRowNat_mul]
      refine pack_congr _ _ _ _ fun r _ => ?_
      rw [mul_comm (E i) (dig (B ^ n) (Ls i) r),
        show dig (B ^ n) (Ls i) r * E i = dig (B ^ n) (Ls i) r * packRowNat B n (dig B (E i))
        from congrArg _ (hEp i hiK), packRowNat_mul]
    have hfull : BigM + ∑ i ∈ range j, Ls i * E i = packRowNat (B ^ n) K (fun r =>
        packRowNat B n (fun c => m r c + ∑ i ∈ range j, dig (B ^ n) (Ls i) r * dig B (E i) c)) := by
      rw [hBig, Finset.sum_congr rfl h1, pack_sum, packRowNat_add]
      refine pack_congr _ _ _ _ fun r _ => ?_
      show packRowNat B n (m r) + ∑ i ∈ range j, packRowNat B n (fun c =>
        dig (B ^ n) (Ls i) r * dig B (E i) c) = _
      rw [pack_sum, packRowNat_add]
    have hG : ∀ r < K, ∀ c < n,
        m r c + ∑ i ∈ range j, dig (B ^ n) (Ls i) r * dig B (E i) c < B := by
      intro r hr c hc
      have h2 : ∑ i ∈ range j, dig (B ^ n) (Ls i) r * dig B (E i) c ≤
          ∑ _i ∈ range j, (2 ^ tL - 1) * (2 ^ tE - 1) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul (hlb i (lt_trans (mem_range.mp hi) hj) r)
          (inv.hEb i (lt_trans (mem_range.mp hi) hj) c)
      rw [Finset.sum_const, card_range, smul_eq_mul] at h2
      exact lt_of_le_of_lt (Nat.add_le_add (hm r hr c hc)
        (le_trans h2 (Nat.mul_le_mul_right _ (le_of_lt hj)))) hbM
    have hrow := inv.hrow j hj
    rw [hfull, dig_pack (B := B ^ n) (g := fun r => packRowNat B n (fun c =>
      m r c + ∑ i ∈ range j, dig (B ^ n) (Ls i) r * dig B (E i) c))
      (fun r hr => pack_lt n _ (hG r hr)) hj] at hrow
    have hl : E j + p * Q j = packRowNat B n (fun c => dig B (E j) c + p * dig B (Q j) c) := by
      conv_lhs => rw [hEp j hj, hQp j hj]
      rw [packRowNat_mul, packRowNat_add]
    exact fun c hc => packRowNat_inj n _ _
      (fun c _ => lt_of_le_of_lt (Nat.add_le_add (inv.hEb j hj c)
        (Nat.mul_le_mul_left p (inv.hQb j hj c))) hbE)
      (fun c hc => hG j hj c hc) (hl.symm.trans hrow) c hc
  have keyZ : ∀ j < K, ∀ c < n, (m j c : ZMod p) = (dig B (E j) c : ZMod p) -
      ∑ i ∈ range K, (dig (B ^ n) (Ls i) j : ZMod p) * (dig B (E i) c : ZMod p) := by
    intro j hj c hc
    have h := congrArg (Nat.cast : ℕ → ZMod p) (key j hj c hc)
    push_cast at h
    simp only [ZMod.natCast_self, zero_mul, add_zero] at h
    have hext : ∑ i ∈ range K, (dig (B ^ n) (Ls i) j : ZMod p) * (dig B (E i) c : ZMod p) =
        ∑ i ∈ range j, (dig (B ^ n) (Ls i) j : ZMod p) * (dig B (E i) c : ZMod p) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_of_lt hj))
      intro i hi hni
      rw [mem_range] at hi hni
      rw [hl0 i hi j (not_lt.mp hni), Nat.cast_zero, zero_mul]
    rw [hext]
    linear_combination -h
  have hv : ∀ c < n, ∑ i ∈ range K, (u i - ∑ j ∈ range K, u j * (dig (B ^ n) (Ls i) j : ZMod p)) *
      (dig B (E i) c : ZMod p) = 0 := by
    intro c hc
    have h := hu c hc
    have h2 : ∑ j ∈ range K, u j * (m j c : ZMod p) = ∑ j ∈ range K, u j *
        ((dig B (E j) c : ZMod p) -
          ∑ i ∈ range K, (dig (B ^ n) (Ls i) j : ZMod p) * (dig B (E i) c : ZMod p)) :=
      Finset.sum_congr rfl fun j hj => by rw [keyZ j (mem_range.mp hj) c hc]
    rw [h2] at h
    rw [← h]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hvz := echelon_zero (F := ZMod p) (K := K) (n := n)
    (fun i c => (dig B (E i) c : ZMod p)) d inv.hinj inv.hd
    (fun i hi => by
      have e1 : dig B (E i) (d i) = E i / B ^ d i :=
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact inv.hE i hi))
      rw [e1]
      exact fun h0 => inv.hlead i hi (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)))
    (fun i hi c hc => by
      show ((dig B (E i) c : ℕ) : ZMod p) = 0
      rw [dig_eq_zero_of_lt (lt_of_lt_of_le (inv.hE i hi) (Nat.pow_le_pow_right hB hc)),
        Nat.cast_zero])
    _ hv
  exact tri_zero u (fun i j => (dig (B ^ n) (Ls i) j : ZMod p))
    (fun i hi j hj => by show ((dig (B ^ n) (Ls i) j : ℕ) : ZMod p) = 0; rw [hl0 i hi j hj, Nat.cast_zero])
    (fun i hi => sub_eq_zero.mp (hvz i hi))

/-- Soundness of the rank certificate. -/
theorem elimChk_sound {p w n K tE tL tQ Mb : ℕ} [Fact p.Prime] (orc : ℕ → ℕ → ℕ × ℕ × ℕ)
    (BigM : ℕ) (hw : 0 < w) (hn : 0 < n) (htE : tE ≤ w) (htQ : tQ ≤ w) (htL : tL ≤ w * n)
    (hbE : (2 ^ tE - 1) + p * (2 ^ tQ - 1) < 2 ^ w)
    (hbM : Mb + K * ((2 ^ tL - 1) * (2 ^ tE - 1)) < 2 ^ w)
    (m : ℕ → ℕ → ℕ) (hm : ∀ j < K, ∀ c < n, m j c ≤ Mb)
    (hBig : BigM = packRowNat (2 ^ (w * n)) K (fun j => packRowNat (2 ^ w) n (m j)))
    (h : elimChk p w n K tE tL tQ orc BigM = true)
    (u : ℕ → ZMod p) (hu : ∀ c < n, ∑ j ∈ range K, u j * (m j c : ZMod p) = 0) :
    ∀ j < K, u j = 0 := by
  simp only [elimChk, forceN_eq] at h
  obtain ⟨E, Q, Ls, d, A, used, inv⟩ := elimGo_sound (BigM := BigM) orc hw hn htE htQ htL rfl rfl rfl K 0
    (sal BigM) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by omega)
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro i hi; exact absurd hi (Nat.not_lt_zero i))
        | simp) h
  exact indep_of_inv hbE hbM m hm hBig inv u hu

end Fast
end Saari.EqualMass
