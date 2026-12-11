import Saari.EqualMassDimThree.RuppertCerts
import Saari.EqualMassDimThree.FastDet

/-!
# Equal-Mass `d = 3`: Ruppert-Gao Irreducibility of the Slice-B Pencil `P_K(a, b)` (`0 sorry`)
-/

open scoped BigOperators Polynomial Matrix

set_option maxRecDepth 16384

namespace Saari.EqualMass

/-! ## 4. From the Pure-`Nat` Certificates to Injectivity of `N0 + K • N1` (`0 sorry`) -/

lemma k0_mul_n0_block_aux {c0 m : ℕ} (hc_end : c0 + m ≤ 219)
    (hblk : checkCombZeroBlock k0PackBase 131072 396 9 c0 m 41 n0ShiftNat k0PosAt k0NegAt = true)
    (i : Fin 41) {c : ℕ} (hc_ge : c0 ≤ c) (hc_lt : c < c0 + m) :
    (∑ r : Fin 396, k0RowFn i.1 r.1 * n0Entry r.1 c) = 0 := by
  unfold k0RowFn
  have hj : c - c0 < m := by omega
  have h := checkCombZeroBlock_sound (matInt := n0Entry) (M := 256752)
    (by decide : 396 < 2 ^ 9)
    (fun r hr j hj' => n0ShiftNat_spec r hr (c0 + j) (by omega))
    (by decide : k0MaxSum * 256752 + k0MaxSum * 131072 < k0PackBase)
    k0_bounds_cert hblk i.2 hj
  have hadd : c0 + (c - c0) = c := by omega
  rwa [hadd] at h

lemma k0_mul_n0_eq_zero (i : Fin 41) (c : Fin 219) :
    (∑ r : Fin 396, (k0RowFn i.1 r.1 : ℂ) * (n0Entry r.1 c.1 : ℂ)) = 0 := by
  have hz : (∑ r : Fin 396, k0RowFn i.1 r.1 * n0Entry r.1 c.1) = 0 := by
    by_cases h0 : c.1 < 28
    · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b0_cert i (Nat.zero_le _) h0
    · by_cases h1 : c.1 < 56
      · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b1_cert i (by omega) h1
      · by_cases h2 : c.1 < 84
        · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b2_cert i (by omega) h2
        · by_cases h3 : c.1 < 112
          · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b3_cert i (by omega) h3
          · by_cases h4 : c.1 < 140
            · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b4_cert i (by omega) h4
            · by_cases h5 : c.1 < 168
              · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b5_cert i (by omega) h5
              · by_cases h6 : c.1 < 196
                · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b6_cert i (by omega) h6
                · exact k0_mul_n0_block_aux (by decide) k0_mul_n0_b7_cert i (by omega) (by omega)
  exact_mod_cast hz

lemma k1_mul_n1_eq_zero (i : Fin 94) (c : Fin 219) :
    (∑ r : Fin 396, (k1RowFn i.1 r.1 : ℂ) * (n1Entry r.1 c.1 : ℂ)) = 0 := by
  have hz : (∑ r : Fin 396, k1RowFn i.1 r.1 * n1Entry r.1 c.1) = 0 := by
    unfold k1RowFn
    have h := checkCombZeroBlock_sound (matInt := n1Entry) (M := 1984)
      (by decide : 396 < 2 ^ 9)
      (fun r hr j hj => n1ShiftNat_spec r hr (0 + j) (by omega))
      (by decide : 16384 * 1984 + 16384 * 1024 < k1PackBase)
      k1_bounds_cert k1_mul_n1_zero_cert i.2 c.2
    rwa [Nat.zero_add] at h
  exact_mod_cast hz

lemma n0C8ResidShiftNat_spec (r : ℕ) (hr : r < 396) (j : ℕ) (hj : j < 8) :
    n0C8ResidShiftNat r j ≤ 2 * c8ResidOffset ∧
      (n0C8ResidShiftNat r j : ℤ) = (c8ResidOffset : ℤ) + n0C8ResidInt r j := by
  obtain ⟨hpos_lt, hneg_lt, _, _, hpos_sum, hneg_sum⟩ := checkPosNegBounds_sound c8_bounds_cert hj
  unfold n0C8ResidShiftNat n0C8ResidShiftFromTree
  have hdep_lt : b2DepAt j < 219 := b2DepAt_lt j hj
  rw [BTree.getD_ofFnFuel 0 8 219 (n0ShiftNat r) (b2DepAt j) (by decide) hdep_lt]
  have hev_eq : ∀ (rw : List (ℕ × ℕ)), (∀ p ∈ rw, p.1 < 211) →
      evalCombFnNat (fun i => (BTree.ofFnFuel 8 219 (n0ShiftNat r)).getD 0 (b2KeptAt i)) rw =
        evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) rw := by
    intro rw hrw
    induction rw with
    | nil => rfl
    | cons p rest ih =>
      have hp : p.1 < 211 := hrw p List.mem_cons_self
      dsimp only [evalCombFnNat]
      rw [BTree.getD_ofFnFuel 0 8 219 (n0ShiftNat r) (b2KeptAt p.1) (by decide) (b2KeptAt_lt p.1 hp),
          ih (fun q hq => hrw q (List.mem_cons_of_mem _ hq))]
  rw [hev_eq (c8NegAt j) hneg_lt, hev_eq (c8PosAt j) hpos_lt]
  have hdiff := evalCombFnNat_shift_diff 211 131072
    (fun i => n0Entry r (b2KeptAt i)) (fun i => n0ShiftNat r (b2KeptAt i))
    (fun i hi => (n0ShiftNat_spec r hr (b2KeptAt i) (b2KeptAt_lt i hi)).2)
    (c8PosAt j) (c8NegAt j) hpos_lt hneg_lt
  have hdep_sp := n0ShiftNat_spec r hr (b2DepAt j) hdep_lt
  have hsum_abs : |∑ i : Fin 211, c8ColFn j i.1 * n0Entry r (b2KeptAt i.1)| ≤ 4096 * 256752 + 4096 * 131072 := by
    unfold c8ColFn; rw [← hdiff]
    have hp_le := evalCombFnNat_le 211 256752 (fun i => n0ShiftNat r (b2KeptAt i))
      (fun i hi => (n0ShiftNat_spec r hr (b2KeptAt i) (b2KeptAt_lt i hi)).1) (c8PosAt j) hpos_lt
    have hn_le := evalCombFnNat_le 211 256752 (fun i => n0ShiftNat r (b2KeptAt i))
      (fun i hi => (n0ShiftNat_spec r hr (b2KeptAt i) (b2KeptAt_lt i hi)).1) (c8NegAt j) hneg_lt
    have hp_tot : evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8PosAt j) +
        sumListNat (c8NegAt j) * 131072 ≤ 4096 * 256752 + 4096 * 131072 :=
      Nat.add_le_add (le_trans hp_le (Nat.mul_le_mul_right _ hpos_sum))
        (Nat.mul_le_mul_right _ hneg_sum)
    have hn_tot : evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8NegAt j) +
        sumListNat (c8PosAt j) * 131072 ≤ 4096 * 256752 + 4096 * 131072 :=
      Nat.add_le_add (le_trans hn_le (Nat.mul_le_mul_right _ hneg_sum))
        (Nat.mul_le_mul_right _ hpos_sum)
    have hpz : (((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8PosAt j) +
        sumListNat (c8NegAt j) * 131072 : ℕ) : ℤ)) ≤ 4096 * 256752 + 4096 * 131072 := by
      exact_mod_cast hp_tot
    have hnz : (((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8NegAt j) +
        sumListNat (c8PosAt j) * 131072 : ℕ) : ℤ)) ≤ 4096 * 256752 + 4096 * 131072 := by
      exact_mod_cast hn_tot
    have hp0 : (0 : ℤ) ≤ ((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8PosAt j) +
        sumListNat (c8NegAt j) * 131072 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hn0 : (0 : ℤ) ≤ ((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8NegAt j) +
        sumListNat (c8PosAt j) * 131072 : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hdep_abs : |n0Entry r (b2DepAt j)| ≤ 131072 := n0Entry_abs_le r hr (b2DepAt j) hdep_lt
  have hres_abs : |n0C8ResidInt r j| < (c8ResidOffset : ℤ) := by
    unfold n0C8ResidInt
    have h1 := abs_sub_le (n0Entry r (b2DepAt j)) 0 (∑ i : Fin 211, c8ColFn j i.1 * n0Entry r (b2KeptAt i.1))
    rw [sub_zero, zero_sub, abs_neg] at h1
    have hcmp : (131072 : ℤ) + (4096 * 256752 + 4096 * 131072) < (c8ResidOffset : ℤ) := by decide
    linarith
  rw [abs_lt] at hres_abs
  let A : ℕ := c8ResidOffset + n0ShiftNat r (b2DepAt j) +
    evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8NegAt j) + sumListNat (c8PosAt j) * 131072
  let B : ℕ := 131072 +
    evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8PosAt j) + sumListNat (c8NegAt j) * 131072
  change A - B ≤ 2 * c8ResidOffset ∧ ((A - B : ℕ) : ℤ) = (c8ResidOffset : ℤ) + n0C8ResidInt r j
  have hAB_int : (A : ℤ) - (B : ℤ) = (c8ResidOffset : ℤ) + n0C8ResidInt r j := by
    dsimp only [A, B, n0C8ResidInt]
    have hdiff' :
        (((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8PosAt j) +
            sumListNat (c8NegAt j) * 131072 : ℕ) : ℤ) -
          ((evalCombFnNat (fun i => n0ShiftNat r (b2KeptAt i)) (c8NegAt j) +
            sumListNat (c8PosAt j) * 131072 : ℕ) : ℤ)) =
        ∑ i : Fin 211, c8ColFn j i.1 * n0Entry r (b2KeptAt i.1) := hdiff
    push_cast at hdiff' ⊢
    rw [hdep_sp.2]
    linarith
  have hBA_le : B ≤ A := by
    have : (0 : ℤ) ≤ (A : ℤ) - (B : ℤ) := by linarith
    have : (B : ℤ) ≤ (A : ℤ) := by linarith
    exact_mod_cast this
  have hAB_cast : ((A - B : ℕ) : ℤ) = (c8ResidOffset : ℤ) + n0C8ResidInt r j := by
    rw [Nat.cast_sub hBA_le]; exact hAB_int
  have hAB_le : A - B ≤ 2 * c8ResidOffset := by
    have : ((A - B : ℕ) : ℤ) ≤ ((2 * c8ResidOffset : ℕ) : ℤ) := by
      rw [hAB_cast]; push_cast; linarith
    exact_mod_cast this
  exact ⟨hAB_le, hAB_cast⟩

lemma sum_resid_eq_zero_iff {R M : ℕ} (kRow : ℕ → ℤ) (ent : ℕ → ℤ)
    (kept : ℕ → ℕ → ℤ) (cCol : ℕ → ℤ)
    (hz : (∑ rw : Fin R, kRow rw.1 * (ent rw.1 - ∑ i : Fin M, cCol i.1 * kept rw.1 i.1)) = 0) :
    (∑ rw : Fin R, kRow rw.1 * ent rw.1) =
      ∑ i : Fin M, (∑ rw : Fin R, kRow rw.1 * kept rw.1 i.1) * cCol i.1 := by
  simp_rw [mul_sub, Finset.mul_sum] at hz
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hz
  have hassoc :
      (∑ x : Fin M, ∑ y : Fin R, kRow y.1 * (cCol x.1 * kept y.1 x.1)) =
      ∑ i : Fin M, (∑ rw : Fin R, kRow rw.1 * kept rw.1 i.1) * cCol i.1 :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun rw _ => by ring
  rw [hassoc] at hz
  exact sub_eq_zero.mp hz

lemma c8_col_identity (r : Fin 430) (j : Fin 8) :
    mRightEntry r.1 (b2DepAt j.1) =
      ∑ i : Fin 211, mRightEntry r.1 (b2KeptAt i.1) * c8ColFn j.1 i.1 := by
  unfold mRightEntry
  split_ifs with hr41 hr336
  · simp
  · have hcert := c8_n1_idxB_cert
    unfold checkC8OnN1IdxB at hcert
    rw [List.all_eq_true] at hcert
    have hiB : r.1 - 41 < 295 := by omega
    have hr_lt : idxBAt (r.1 - 41) < 396 := idxBAt_lt (r.1 - 41) hiB
    have hrow := hcert (r.1 - 41) (List.mem_range.mpr hiB)
    dsimp only at hrow
    rw [withStrictNatTree_eq, List.all_eq_true] at hrow
    have hjeq := beq_iff_eq.mp (hrow j.1 (List.mem_range.mpr j.2))
    obtain ⟨hpos_lt, hneg_lt, _, _, _, _⟩ := checkPosNegBounds_sound c8_bounds_cert j.2
    rw [BTree.getD_ofFnFuel 0 8 219 (n1ShiftNat (idxBAt (r.1 - 41))) (b2DepAt j.1)
          (by decide) (b2DepAt_lt j.1 j.2)] at hjeq
    have hev_eq : ∀ (rw : List (ℕ × ℕ)), (∀ p ∈ rw, p.1 < 211) →
        evalCombFnNat
          (fun i => (BTree.ofFnFuel 8 219 (n1ShiftNat (idxBAt (r.1 - 41)))).getD 0 (b2KeptAt i)) rw =
        evalCombFnNat (fun i => n1ShiftNat (idxBAt (r.1 - 41)) (b2KeptAt i)) rw := by
      intro rw hrw
      induction rw with
      | nil => rfl
      | cons p rest ih =>
        have hp : p.1 < 211 := hrw p List.mem_cons_self
        dsimp only [evalCombFnNat]
        rw [BTree.getD_ofFnFuel 0 8 219 _ (b2KeptAt p.1) (by decide) (b2KeptAt_lt p.1 hp),
            ih (fun q hq => hrw q (List.mem_cons_of_mem _ hq))]
    rw [hev_eq (c8NegAt j.1) hneg_lt, hev_eq (c8PosAt j.1) hpos_lt] at hjeq
    have hjeq_z :
        (((n1ShiftNat (idxBAt (r.1 - 41)) (b2DepAt j.1) +
          evalCombFnNat (fun i => n1ShiftNat (idxBAt (r.1 - 41)) (b2KeptAt i)) (c8NegAt j.1) +
          sumListNat (c8PosAt j.1) * 1024 : ℕ) : ℤ)) =
        (((1024 +
          evalCombFnNat (fun i => n1ShiftNat (idxBAt (r.1 - 41)) (b2KeptAt i)) (c8PosAt j.1) +
          sumListNat (c8NegAt j.1) * 1024 : ℕ) : ℤ)) := congrArg Nat.cast hjeq
    have hdiff := evalCombFnNat_shift_diff 211 1024
      (fun i => n1Entry (idxBAt (r.1 - 41)) (b2KeptAt i))
      (fun i => n1ShiftNat (idxBAt (r.1 - 41)) (b2KeptAt i))
      (fun i hi => (n1ShiftNat_spec _ hr_lt (b2KeptAt i) (b2KeptAt_lt i hi)).2)
      (c8PosAt j.1) (c8NegAt j.1) hpos_lt hneg_lt
    have hdep_sp := (n1ShiftNat_spec _ hr_lt (b2DepAt j.1) (b2DepAt_lt j.1 j.2)).2
    push_cast at hjeq_z hdiff
    have hcomm :
        (∑ i : Fin 211, c8ColFn j.1 i.1 * n1Entry (idxBAt (r.1 - 41)) (b2KeptAt i.1)) =
        (∑ i : Fin 211, n1Entry (idxBAt (r.1 - 41)) (b2KeptAt i.1) * c8ColFn j.1 i.1) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    unfold c8ColFn at hcomm ⊢
    linarith
  · have hi1 : r.1 - 336 < 94 := by omega
    have hblk := c8_k1_n0_cert
    rw [checkC8OnK1N0_eq_block] at hblk
    have hz := checkCombZeroBlock_sound (matInt := n0C8ResidInt) (M := 2 * c8ResidOffset)
      (by decide : 396 < 2 ^ 9)
      (fun rw hrw j' hj' => by
        rw [Nat.zero_add]
        exact n0C8ResidShiftNat_spec rw hrw j' hj')
      (by decide : 16384 * (2 * c8ResidOffset) + 16384 * c8ResidOffset < c8ResidPackBase)
      k1_bounds_cert hblk hi1 j.2
    rw [Nat.zero_add] at hz
    exact sum_resid_eq_zero_iff (k1RowFn (r.1 - 336))
      (fun rw => n0Entry rw (b2DepAt j.1))
      (fun rw i => n0Entry rw (b2KeptAt i))
      (c8ColFn j.1)
      hz

def M430MatZ : Matrix (Fin 430) (Fin 430) ℤ :=
  Matrix.of fun r c => m430Entry r.1 c.1

/-- `det M430 ≠ 0` over `ℂ`, from the packed elimination certificate
(`Saari.EqualMassDimThree.FastDet`; `Fast.M430Z` unfolds to `M430MatZ`). -/
lemma m430MatC_det_ne_zero :
    (M430MatZ.map (Int.castRingHom ℂ)).det ≠ 0 :=
  Fast.m430C_det_ne_zero

/-- **Injectivity of `N0 + K • N1` for all `K ≠ 0` (`0 sorry`):** -/
theorem ruppert_reduced_injective {K : ℂ} (hK : K ≠ 0) {v : Fin 219 → ℂ}
    (hv : ∀ r : Fin 396, (∑ c : Fin 219, ((n0Entry r.1 c.1 : ℂ) + K * (n1Entry r.1 c.1 : ℂ)) * v c) = 0) :
    v = 0 := by
  have hv_split : ∀ r : Fin 396,
      (∑ c : Fin 219, (n0Entry r.1 c.1 : ℂ) * v c) +
        K * (∑ c : Fin 219, (n1Entry r.1 c.1 : ℂ) * v c) = 0 := by
    intro r
    rw [← hv r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have h438_zero : ∀ r : Fin 430,
      (∑ c : Fin 219, (mLeftEntry r.1 c.1 : ℂ) * (K * v c)) +
        (∑ c : Fin 219, (mRightEntry r.1 c.1 : ℂ) * (K ^ 2 * v c)) = 0 := by
    intro r
    unfold mLeftEntry mRightEntry
    split_ifs with hr1 hr2
    · simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_sum, Int.cast_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h0_sum :
          (∑ rw : Fin 396, ∑ c : Fin 219,
            (k0RowFn r.1 rw.1 : ℂ) * (n0Entry rw.1 c.1 : ℂ) * v c) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [← Finset.sum_mul, k0_mul_n0_eq_zero ⟨r.1, hr1⟩ c, zero_mul]
      calc (∑ y : Fin 396, ∑ x : Fin 219,
              (k0RowFn r.1 y.1 : ℂ) * (n1Entry y.1 x.1 : ℂ) * (K * v x))
          = (∑ rw : Fin 396, ∑ c : Fin 219,
              (k0RowFn r.1 rw.1 : ℂ) * (n0Entry rw.1 c.1 : ℂ) * v c) +
            (∑ y : Fin 396, ∑ x : Fin 219,
              (k0RowFn r.1 y.1 : ℂ) * (n1Entry y.1 x.1 : ℂ) * (K * v x)) := by
              rw [h0_sum, zero_add]
        _ = ∑ y : Fin 396, (k0RowFn r.1 y.1 : ℂ) *
              ((∑ c : Fin 219, (n0Entry y.1 c.1 : ℂ) * v c) +
                K * (∑ c : Fin 219, (n1Entry y.1 c.1 : ℂ) * v c)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> (refine Finset.sum_congr rfl fun c _ => by ring)
        _ = 0 := Finset.sum_eq_zero fun y _ => by rw [hv_split y, mul_zero]
    · have hb_lt : idxBAt (r.1 - 41) < 396 := idxBAt_lt (r.1 - 41) (by omega)
      let rB : Fin 396 := ⟨idxBAt (r.1 - 41), hb_lt⟩
      calc (∑ c : Fin 219, (n0Entry rB.1 c.1 : ℂ) * (K * v c)) +
              (∑ c : Fin 219, (n1Entry rB.1 c.1 : ℂ) * (K ^ 2 * v c))
          = K * ((∑ c : Fin 219, (n0Entry rB.1 c.1 : ℂ) * v c) +
              K * (∑ c : Fin 219, (n1Entry rB.1 c.1 : ℂ) * v c)) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> (refine Finset.sum_congr rfl fun c _ => by ring)
        _ = 0 := by rw [hv_split rB, mul_zero]
    · simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Int.cast_sum, Int.cast_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1_sum :
          (∑ rw : Fin 396, ∑ c : Fin 219,
            (k1RowFn (r.1 - 336) rw.1 : ℂ) *
              (n1Entry rw.1 c.1 : ℂ) * (K ^ 3 * v c)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [← Finset.sum_mul, k1_mul_n1_eq_zero ⟨r.1 - 336, by omega⟩ c, zero_mul]
      calc (∑ y : Fin 396, ∑ x : Fin 219,
              (k1RowFn (r.1 - 336) y.1 : ℂ) *
                (n0Entry y.1 x.1 : ℂ) * (K ^ 2 * v x))
          = (∑ y : Fin 396, ∑ x : Fin 219,
              (k1RowFn (r.1 - 336) y.1 : ℂ) *
                (n0Entry y.1 x.1 : ℂ) * (K ^ 2 * v x)) +
            (∑ rw : Fin 396, ∑ c : Fin 219,
              (k1RowFn (r.1 - 336) rw.1 : ℂ) *
                (n1Entry rw.1 c.1 : ℂ) * (K ^ 3 * v c)) := by
              rw [h1_sum, add_zero]
        _ = ∑ y : Fin 396, (k1RowFn (r.1 - 336) y.1 : ℂ) * K ^ 2 *
              ((∑ c : Fin 219, (n0Entry y.1 c.1 : ℂ) * v c) +
                K * (∑ c : Fin 219, (n1Entry y.1 c.1 : ℂ) * v c)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> (refine Finset.sum_congr rfl fun c _ => by ring)
        _ = 0 := Finset.sum_eq_zero fun y _ => by rw [hv_split y, mul_zero]
  have hb2 := perm430_cert
  unfold checkB2Split219 at hb2
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb2
  let b2Equiv : Fin 211 ⊕ Fin 8 ≃ Fin 219 :=
    { toFun := fun s => match s with
        | .inl i => ⟨b2KeptAt i.1, (hb2.1.1 i.1 (List.mem_range.mpr i.2)).1⟩
        | .inr j => ⟨b2DepAt j.1, (hb2.1.2 j.1 (List.mem_range.mpr j.2)).1⟩
      invFun := fun c =>
        if h : invB2At c.1 < 211 then .inl ⟨invB2At c.1, h⟩
        else .inr ⟨invB2At c.1 - 211, by
          have hc := (hb2.2 c.1 (List.mem_range.mpr c.2)).1
          omega⟩
      left_inv := fun s => by
        cases s with
        | inl i =>
          have hi := beq_iff_eq.mp (hb2.1.1 i.1 (List.mem_range.mpr i.2)).2
          have hlt : invB2At (b2KeptAt i.1) < 211 := by rw [hi]; exact i.2
          dsimp only
          simp only [hlt, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext hi)
        | inr j =>
          have hj := beq_iff_eq.mp (hb2.1.2 j.1 (List.mem_range.mpr j.2)).2
          have hnlt : ¬(invB2At (b2DepAt j.1) < 211) := by rw [hj]; omega
          dsimp only
          simp only [hnlt, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      right_inv := fun c => by
        have hc := hb2.2 c.1 (List.mem_range.mpr c.2)
        dsimp only
        split_ifs with h
        · have hc2 := hc.2
          rw [ite_eq_left_iff.mpr fun hn => absurd h hn] at hc2
          exact Fin.ext (beq_iff_eq.mp hc2)
        · have hc2 := hc.2
          rw [ite_eq_right_iff.mpr fun hp => absurd hp h] at hc2
          exact Fin.ext (beq_iff_eq.mp hc2) }
  let u430 : Fin 430 → ℂ := fun c =>
    if hc : c.1 < 219 then
      K * v ⟨c.1, hc⟩
    else
      let i : Fin 211 := ⟨c.1 - 219, by omega⟩
      K ^ 2 * v ⟨b2KeptAt i.1, (hb2.1.1 i.1 (List.mem_range.mpr i.2)).1⟩ +
        ∑ j : Fin 8, (c8ColFn j.1 i.1 : ℂ) *
          (K ^ 2 * v ⟨b2DepAt j.1, (hb2.1.2 j.1 (List.mem_range.mpr j.2)).1⟩)
  let MC := M430MatZ.map (Int.castRingHom ℂ)
  have hMC_kill : MC.mulVec u430 = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, MC, M430MatZ, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Pi.zero_apply]
    let split430 : Fin 219 ⊕ Fin 211 ≃ Fin 430 :=
      { toFun := fun s => match s with
          | .inl c => ⟨c.1, by omega⟩
          | .inr i => ⟨219 + i.1, by omega⟩
        invFun := fun c =>
          if h : c.1 < 219 then .inl ⟨c.1, h⟩ else .inr ⟨c.1 - 219, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl c => dsimp only; simp only [c.2, ↓reduceDIte]
          | inr i =>
            have hn : ¬(219 + i.1 < 219) := by omega
            dsimp only; simp only [hn, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        right_inv := fun c => by
          dsimp only
          split_ifs with h
          · exact Fin.ext rfl
          · exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.sum_comp split430, Fintype.sum_sum_type]
    have hleft_part :
        (∑ x : Fin 219, (m430Entry r.1 (split430 (.inl x)).1 : ℂ) * u430 (split430 (.inl x))) =
          ∑ c : Fin 219, (mLeftEntry r.1 c.1 : ℂ) * (K * v c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsc : split430 (.inl c) = ⟨c.1, by omega⟩ := rfl
      rw [hsc]
      dsimp only [m430Entry, u430]
      simp only [c.2, ↓reduceIte, ↓reduceDIte]
    have hright_part :
        (∑ i : Fin 211, (m430Entry r.1 (split430 (.inr i)).1 : ℂ) * u430 (split430 (.inr i))) =
          ∑ c : Fin 219, (mRightEntry r.1 c.1 : ℂ) * (K ^ 2 * v c) := by
      conv_rhs => rw [← Equiv.sum_comp b2Equiv, Fintype.sum_sum_type]
      have hdep_fold :
          (∑ j : Fin 8, (mRightEntry r.1 (b2Equiv (.inr j)).1 : ℂ) *
              (K ^ 2 * v (b2Equiv (.inr j)))) =
            ∑ i : Fin 211, (mRightEntry r.1 (b2KeptAt i.1) : ℂ) *
              (∑ j : Fin 8, (c8ColFn j.1 i.1 : ℂ) *
                (K ^ 2 * v (b2Equiv (.inr j)))) := by
        have hc8_cast : ∀ j : Fin 8,
            (mRightEntry r.1 (b2Equiv (.inr j)).1 : ℂ) =
              ∑ i : Fin 211, (mRightEntry r.1 (b2KeptAt i.1) : ℂ) *
                (c8ColFn j.1 i.1 : ℂ) := by
          intro j
          have hbj : (b2Equiv (.inr j)).1 = b2DepAt j.1 := rfl
          rw [hbj]
          exact_mod_cast c8_col_identity r j
        simp_rw [hc8_cast, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdep_fold, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsi : split430 (.inr i) = ⟨219 + i.1, by omega⟩ := rfl
      have hbi : b2Equiv (.inl i) = ⟨b2KeptAt i.1, (hb2.1.1 i.1 (List.mem_range.mpr i.2)).1⟩ := rfl
      have hbj_fn : ∀ j : Fin 8, b2Equiv (.inr j) =
          ⟨b2DepAt j.1, (hb2.1.2 j.1 (List.mem_range.mpr j.2)).1⟩ := fun _ => rfl
      rw [hsi, hbi]
      simp_rw [hbj_fn]
      have hnot : ¬(219 + i.1 < 219) := by omega
      have hsub : 219 + i.1 - 219 = i.1 := by omega
      dsimp only [m430Entry, u430]
      simp only [hnot, ↓reduceIte, ↓reduceDIte, hsub, mul_add]
    rw [hleft_part, hright_part]
    exact h438_zero r
  have hunit : IsUnit MC.det := isUnit_iff_ne_zero.mpr m430MatC_det_ne_zero
  have hu0 : u430 = 0 := by
    calc u430 = (1 : Matrix (Fin 430) (Fin 430) ℂ).mulVec u430 := (Matrix.one_mulVec u430).symm
      _ = (MC⁻¹ * MC).mulVec u430 := by rw [Matrix.nonsing_inv_mul MC hunit]
      _ = MC⁻¹.mulVec (MC.mulVec u430) := (Matrix.mulVec_mulVec u430 MC⁻¹ MC).symm
      _ = MC⁻¹.mulVec 0 := by rw [hMC_kill]
      _ = 0 := Matrix.mulVec_zero _
  ext c
  have hc_lt : c.1 < 430 := by omega
  have huc := congrFun hu0 ⟨c.1, hc_lt⟩
  dsimp only [u430, Pi.zero_apply] at huc
  simp only [c.2, ↓reduceDIte] at huc
  exact (mul_eq_zero.mp huc).resolve_left hK


/-! ## 5. Bivariate Ruppert-Gao PDE & `Irreducible (sliceBPencil K)` (`0 sorry`) -/

abbrev BivPoly := Polynomial (Polynomial ℂ)

noncomputable def bivMon (ia jb : ℕ) : BivPoly :=
  Polynomial.monomial jb (Polynomial.monomial ia (1 : ℂ))

noncomputable def tableToBiv (F : ℕ → ℕ → ℤ) : BivPoly :=
  ∑ jb ∈ Finset.range 11,
    Polynomial.monomial jb (∑ ia ∈ Finset.range 11, Polynomial.monomial ia (F ia jb : ℂ))

noncomputable def sliceBF0 : BivPoly := tableToBiv sliceBF0Fn
noncomputable def sliceBQ1 : BivPoly := tableToBiv sliceBF1Fn
noncomputable def sliceBPencil (K : ℂ) : BivPoly :=
  Polynomial.C (Polynomial.C K) * sliceBQ1 + sliceBF0

lemma coeff_tableToBiv (F : ℕ → ℕ → ℤ)
    (hzero : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → F ia jb = 0) (ia jb : ℕ) :
    ((tableToBiv F).coeff jb).coeff ia = (F ia jb : ℂ) := by
  unfold tableToBiv
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hjb : jb < 11
  · rw [Finset.sum_eq_single jb
      (fun b _ hb => ite_eq_right_iff.mpr fun h => absurd h hb)
      (fun h => absurd (Finset.mem_range.mpr hjb) h),
      ite_eq_left_iff.mpr fun h => absurd rfl h,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hia : ia < 11
    · rw [Finset.sum_eq_single ia
        (fun a _ ha => ite_eq_right_iff.mpr fun h => absurd h ha)
        (fun h => absurd (Finset.mem_range.mpr hia) h),
        ite_eq_left_iff.mpr fun h => absurd rfl h]
    · rw [Finset.sum_eq_zero (fun a ha =>
          ite_eq_right_iff.mpr fun h => by have := Finset.mem_range.mp ha; omega),
          hzero (Or.inl (by omega)), Int.cast_zero]
  · rw [Finset.sum_eq_zero (fun b hb =>
        ite_eq_right_iff.mpr fun h => by have := Finset.mem_range.mp hb; omega)]
    rw [Polynomial.coeff_zero, hzero (Or.inr (by omega)), Int.cast_zero]

noncomputable def bivA : BivPoly := Polynomial.C Polynomial.X
noncomputable def bivB : BivPoly := Polynomial.X

@[simp] private lemma sliceBF1Fn_v_0_0 : sliceBF1Fn 0 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_1 : sliceBF1Fn 0 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_2 : sliceBF1Fn 0 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_3 : sliceBF1Fn 0 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_4 : sliceBF1Fn 0 4 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_0_5 : sliceBF1Fn 0 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_6 : sliceBF1Fn 0 6 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_0_7 : sliceBF1Fn 0 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_8 : sliceBF1Fn 0 8 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_0_9 : sliceBF1Fn 0 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_0_10 : sliceBF1Fn 0 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_0 : sliceBF1Fn 1 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_1 : sliceBF1Fn 1 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_2 : sliceBF1Fn 1 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_3 : sliceBF1Fn 1 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_4 : sliceBF1Fn 1 4 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_5 : sliceBF1Fn 1 5 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_1_6 : sliceBF1Fn 1 6 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_7 : sliceBF1Fn 1 7 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_1_8 : sliceBF1Fn 1 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_1_9 : sliceBF1Fn 1 9 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_1_10 : sliceBF1Fn 1 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_0 : sliceBF1Fn 2 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_1 : sliceBF1Fn 2 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_2 : sliceBF1Fn 2 2 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_2_3 : sliceBF1Fn 2 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_4 : sliceBF1Fn 2 4 = 8 := rfl
@[simp] private lemma sliceBF1Fn_v_2_5 : sliceBF1Fn 2 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_6 : sliceBF1Fn 2 6 = 12 := rfl
@[simp] private lemma sliceBF1Fn_v_2_7 : sliceBF1Fn 2 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_8 : sliceBF1Fn 2 8 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_2_9 : sliceBF1Fn 2 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_2_10 : sliceBF1Fn 2 10 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_3_0 : sliceBF1Fn 3 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_1 : sliceBF1Fn 3 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_2 : sliceBF1Fn 3 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_3 : sliceBF1Fn 3 3 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_3_4 : sliceBF1Fn 3 4 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_5 : sliceBF1Fn 3 5 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_3_6 : sliceBF1Fn 3 6 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_7 : sliceBF1Fn 3 7 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_3_8 : sliceBF1Fn 3 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_3_9 : sliceBF1Fn 3 9 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_3_10 : sliceBF1Fn 3 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_0 : sliceBF1Fn 4 0 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_4_1 : sliceBF1Fn 4 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_2 : sliceBF1Fn 4 2 = 8 := rfl
@[simp] private lemma sliceBF1Fn_v_4_3 : sliceBF1Fn 4 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_4 : sliceBF1Fn 4 4 = -32 := rfl
@[simp] private lemma sliceBF1Fn_v_4_5 : sliceBF1Fn 4 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_6 : sliceBF1Fn 4 6 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_4_7 : sliceBF1Fn 4 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_8 : sliceBF1Fn 4 8 = 12 := rfl
@[simp] private lemma sliceBF1Fn_v_4_9 : sliceBF1Fn 4 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_4_10 : sliceBF1Fn 4 10 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_5_0 : sliceBF1Fn 5 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_5_1 : sliceBF1Fn 5 1 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_5_2 : sliceBF1Fn 5 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_5_3 : sliceBF1Fn 5 3 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_5_4 : sliceBF1Fn 5 4 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_5_5 : sliceBF1Fn 5 5 = 48 := rfl
@[simp] private lemma sliceBF1Fn_v_5_6 : sliceBF1Fn 5 6 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_5_7 : sliceBF1Fn 5 7 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_5_8 : sliceBF1Fn 5 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_5_9 : sliceBF1Fn 5 9 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_5_10 : sliceBF1Fn 5 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_0 : sliceBF1Fn 6 0 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_6_1 : sliceBF1Fn 6 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_2 : sliceBF1Fn 6 2 = 12 := rfl
@[simp] private lemma sliceBF1Fn_v_6_3 : sliceBF1Fn 6 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_4 : sliceBF1Fn 6 4 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_6_5 : sliceBF1Fn 6 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_6 : sliceBF1Fn 6 6 = -32 := rfl
@[simp] private lemma sliceBF1Fn_v_6_7 : sliceBF1Fn 6 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_8 : sliceBF1Fn 6 8 = 8 := rfl
@[simp] private lemma sliceBF1Fn_v_6_9 : sliceBF1Fn 6 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_6_10 : sliceBF1Fn 6 10 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_7_0 : sliceBF1Fn 7 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_1 : sliceBF1Fn 7 1 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_7_2 : sliceBF1Fn 7 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_3 : sliceBF1Fn 7 3 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_7_4 : sliceBF1Fn 7 4 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_5 : sliceBF1Fn 7 5 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_7_6 : sliceBF1Fn 7 6 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_7 : sliceBF1Fn 7 7 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_7_8 : sliceBF1Fn 7 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_9 : sliceBF1Fn 7 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_7_10 : sliceBF1Fn 7 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_0 : sliceBF1Fn 8 0 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_8_1 : sliceBF1Fn 8 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_2 : sliceBF1Fn 8 2 = -16 := rfl
@[simp] private lemma sliceBF1Fn_v_8_3 : sliceBF1Fn 8 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_4 : sliceBF1Fn 8 4 = 12 := rfl
@[simp] private lemma sliceBF1Fn_v_8_5 : sliceBF1Fn 8 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_6 : sliceBF1Fn 8 6 = 8 := rfl
@[simp] private lemma sliceBF1Fn_v_8_7 : sliceBF1Fn 8 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_8 : sliceBF1Fn 8 8 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_8_9 : sliceBF1Fn 8 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_8_10 : sliceBF1Fn 8 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_0 : sliceBF1Fn 9 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_1 : sliceBF1Fn 9 1 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_9_2 : sliceBF1Fn 9 2 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_3 : sliceBF1Fn 9 3 = 16 := rfl
@[simp] private lemma sliceBF1Fn_v_9_4 : sliceBF1Fn 9 4 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_5 : sliceBF1Fn 9 5 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_9_6 : sliceBF1Fn 9 6 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_7 : sliceBF1Fn 9 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_8 : sliceBF1Fn 9 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_9 : sliceBF1Fn 9 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_9_10 : sliceBF1Fn 9 10 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_0 : sliceBF1Fn 10 0 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_1 : sliceBF1Fn 10 1 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_2 : sliceBF1Fn 10 2 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_10_3 : sliceBF1Fn 10 3 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_4 : sliceBF1Fn 10 4 = -8 := rfl
@[simp] private lemma sliceBF1Fn_v_10_5 : sliceBF1Fn 10 5 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_6 : sliceBF1Fn 10 6 = 4 := rfl
@[simp] private lemma sliceBF1Fn_v_10_7 : sliceBF1Fn 10 7 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_8 : sliceBF1Fn 10 8 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_9 : sliceBF1Fn 10 9 = 0 := rfl
@[simp] private lemma sliceBF1Fn_v_10_10 : sliceBF1Fn 10 10 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_0_0 : sliceBF0Fn 0 0 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_0_1 : sliceBF0Fn 0 1 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_0_2 : sliceBF0Fn 0 2 = -27 := rfl
@[simp] private lemma sliceBF0Fn_v_0_3 : sliceBF0Fn 0 3 = 36 := rfl
@[simp] private lemma sliceBF0Fn_v_0_4 : sliceBF0Fn 0 4 = -30 := rfl
@[simp] private lemma sliceBF0Fn_v_0_5 : sliceBF0Fn 0 5 = 96 := rfl
@[simp] private lemma sliceBF0Fn_v_0_6 : sliceBF0Fn 0 6 = 61 := rfl
@[simp] private lemma sliceBF0Fn_v_0_7 : sliceBF0Fn 0 7 = -36 := rfl
@[simp] private lemma sliceBF0Fn_v_0_8 : sliceBF0Fn 0 8 = -148 := rfl
@[simp] private lemma sliceBF0Fn_v_0_9 : sliceBF0Fn 0 9 = -96 := rfl
@[simp] private lemma sliceBF0Fn_v_0_10 : sliceBF0Fn 0 10 = -32 := rfl
@[simp] private lemma sliceBF0Fn_v_1_0 : sliceBF0Fn 1 0 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_1_1 : sliceBF0Fn 1 1 = -90 := rfl
@[simp] private lemma sliceBF0Fn_v_1_2 : sliceBF0Fn 1 2 = 60 := rfl
@[simp] private lemma sliceBF0Fn_v_1_3 : sliceBF0Fn 1 3 = -96 := rfl
@[simp] private lemma sliceBF0Fn_v_1_4 : sliceBF0Fn 1 4 = 244 := rfl
@[simp] private lemma sliceBF0Fn_v_1_5 : sliceBF0Fn 1 5 = 566 := rfl
@[simp] private lemma sliceBF0Fn_v_1_6 : sliceBF0Fn 1 6 = -156 := rfl
@[simp] private lemma sliceBF0Fn_v_1_7 : sliceBF0Fn 1 7 = -644 := rfl
@[simp] private lemma sliceBF0Fn_v_1_8 : sliceBF0Fn 1 8 = -244 := rfl
@[simp] private lemma sliceBF0Fn_v_1_9 : sliceBF0Fn 1 9 = 104 := rfl
@[simp] private lemma sliceBF0Fn_v_1_10 : sliceBF0Fn 1 10 = 96 := rfl
@[simp] private lemma sliceBF0Fn_v_2_0 : sliceBF0Fn 2 0 = -75 := rfl
@[simp] private lemma sliceBF0Fn_v_2_1 : sliceBF0Fn 2 1 = -36 := rfl
@[simp] private lemma sliceBF0Fn_v_2_2 : sliceBF0Fn 2 2 = -164 := rfl
@[simp] private lemma sliceBF0Fn_v_2_3 : sliceBF0Fn 2 3 = 140 := rfl
@[simp] private lemma sliceBF0Fn_v_2_4 : sliceBF0Fn 2 4 = 1407 := rfl
@[simp] private lemma sliceBF0Fn_v_2_5 : sliceBF0Fn 2 5 = -352 := rfl
@[simp] private lemma sliceBF0Fn_v_2_6 : sliceBF0Fn 2 6 = -1850 := rfl
@[simp] private lemma sliceBF0Fn_v_2_7 : sliceBF0Fn 2 7 = -380 := rfl
@[simp] private lemma sliceBF0Fn_v_2_8 : sliceBF0Fn 2 8 = 1102 := rfl
@[simp] private lemma sliceBF0Fn_v_2_9 : sliceBF0Fn 2 9 = 628 := rfl
@[simp] private lemma sliceBF0Fn_v_2_10 : sliceBF0Fn 2 10 = 108 := rfl
@[simp] private lemma sliceBF0Fn_v_3_0 : sliceBF0Fn 3 0 = -60 := rfl
@[simp] private lemma sliceBF0Fn_v_3_1 : sliceBF0Fn 3 1 = -160 := rfl
@[simp] private lemma sliceBF0Fn_v_3_2 : sliceBF0Fn 3 2 = -84 := rfl
@[simp] private lemma sliceBF0Fn_v_3_3 : sliceBF0Fn 3 3 = 1916 := rfl
@[simp] private lemma sliceBF0Fn_v_3_4 : sliceBF0Fn 3 4 = -320 := rfl
@[simp] private lemma sliceBF0Fn_v_3_5 : sliceBF0Fn 3 5 = -3676 := rfl
@[simp] private lemma sliceBF0Fn_v_3_6 : sliceBF0Fn 3 6 = -688 := rfl
@[simp] private lemma sliceBF0Fn_v_3_7 : sliceBF0Fn 3 7 = 2884 := rfl
@[simp] private lemma sliceBF0Fn_v_3_8 : sliceBF0Fn 3 8 = 1500 := rfl
@[simp] private lemma sliceBF0Fn_v_3_9 : sliceBF0Fn 3 9 = -324 := rfl
@[simp] private lemma sliceBF0Fn_v_3_10 : sliceBF0Fn 3 10 = -348 := rfl
@[simp] private lemma sliceBF0Fn_v_4_0 : sliceBF0Fn 4 0 = -62 := rfl
@[simp] private lemma sliceBF0Fn_v_4_1 : sliceBF0Fn 4 1 = -236 := rfl
@[simp] private lemma sliceBF0Fn_v_4_2 : sliceBF0Fn 4 2 = 1743 := rfl
@[simp] private lemma sliceBF0Fn_v_4_3 : sliceBF0Fn 4 3 = 192 := rfl
@[simp] private lemma sliceBF0Fn_v_4_4 : sliceBF0Fn 4 4 = -4868 := rfl
@[simp] private lemma sliceBF0Fn_v_4_5 : sliceBF0Fn 4 5 = -480 := rfl
@[simp] private lemma sliceBF0Fn_v_4_6 : sliceBF0Fn 4 6 = 4880 := rfl
@[simp] private lemma sliceBF0Fn_v_4_7 : sliceBF0Fn 4 7 = 1728 := rfl
@[simp] private lemma sliceBF0Fn_v_4_8 : sliceBF0Fn 4 8 = -1946 := rfl
@[simp] private lemma sliceBF0Fn_v_4_9 : sliceBF0Fn 4 9 = -1204 := rfl
@[simp] private lemma sliceBF0Fn_v_4_10 : sliceBF0Fn 4 10 = -99 := rfl
@[simp] private lemma sliceBF0Fn_v_5_0 : sliceBF0Fn 5 0 = -160 := rfl
@[simp] private lemma sliceBF0Fn_v_5_1 : sliceBF0Fn 5 1 = 950 := rfl
@[simp] private lemma sliceBF0Fn_v_5_2 : sliceBF0Fn 5 2 = 416 := rfl
@[simp] private lemma sliceBF0Fn_v_5_3 : sliceBF0Fn 5 3 = -4444 := rfl
@[simp] private lemma sliceBF0Fn_v_5_4 : sliceBF0Fn 5 4 = 288 := rfl
@[simp] private lemma sliceBF0Fn_v_5_5 : sliceBF0Fn 5 5 = 6284 := rfl
@[simp] private lemma sliceBF0Fn_v_5_6 : sliceBF0Fn 5 6 = 880 := rfl
@[simp] private lemma sliceBF0Fn_v_5_7 : sliceBF0Fn 5 7 = -3996 := rfl
@[simp] private lemma sliceBF0Fn_v_5_8 : sliceBF0Fn 5 8 = -1568 := rfl
@[simp] private lemma sliceBF0Fn_v_5_9 : sliceBF0Fn 5 9 = 246 := rfl
@[simp] private lemma sliceBF0Fn_v_5_10 : sliceBF0Fn 5 10 = 144 := rfl
@[simp] private lemma sliceBF0Fn_v_6_0 : sliceBF0Fn 6 0 = 269 := rfl
@[simp] private lemma sliceBF0Fn_v_6_1 : sliceBF0Fn 6 1 = 196 := rfl
@[simp] private lemma sliceBF0Fn_v_6_2 : sliceBF0Fn 6 2 = -2842 := rfl
@[simp] private lemma sliceBF0Fn_v_6_3 : sliceBF0Fn 6 3 = 720 := rfl
@[simp] private lemma sliceBF0Fn_v_6_4 : sliceBF0Fn 6 4 = 5968 := rfl
@[simp] private lemma sliceBF0Fn_v_6_5 : sliceBF0Fn 6 5 = -528 := rfl
@[simp] private lemma sliceBF0Fn_v_6_6 : sliceBF0Fn 6 6 = -5188 := rfl
@[simp] private lemma sliceBF0Fn_v_6_7 : sliceBF0Fn 6 7 = -880 := rfl
@[simp] private lemma sliceBF0Fn_v_6_8 : sliceBF0Fn 6 8 = 1567 := rfl
@[simp] private lemma sliceBF0Fn_v_6_9 : sliceBF0Fn 6 9 = 492 := rfl
@[simp] private lemma sliceBF0Fn_v_6_10 : sliceBF0Fn 6 10 = -126 := rfl
@[simp] private lemma sliceBF0Fn_v_7_0 : sliceBF0Fn 7 0 = 60 := rfl
@[simp] private lemma sliceBF0Fn_v_7_1 : sliceBF0Fn 7 1 = -1220 := rfl
@[simp] private lemma sliceBF0Fn_v_7_2 : sliceBF0Fn 7 2 = 484 := rfl
@[simp] private lemma sliceBF0Fn_v_7_3 : sliceBF0Fn 7 3 = 4164 := rfl
@[simp] private lemma sliceBF0Fn_v_7_4 : sliceBF0Fn 7 4 = -1600 := rfl
@[simp] private lemma sliceBF0Fn_v_7_5 : sliceBF0Fn 7 5 = -4764 := rfl
@[simp] private lemma sliceBF0Fn_v_7_6 : sliceBF0Fn 7 6 = 528 := rfl
@[simp] private lemma sliceBF0Fn_v_7_7 : sliceBF0Fn 7 7 = 2556 := rfl
@[simp] private lemma sliceBF0Fn_v_7_8 : sliceBF0Fn 7 8 = 420 := rfl
@[simp] private lemma sliceBF0Fn_v_7_9 : sliceBF0Fn 7 9 = -96 := rfl
@[simp] private lemma sliceBF0Fn_v_7_10 : sliceBF0Fn 7 10 = 108 := rfl
@[simp] private lemma sliceBF0Fn_v_8_0 : sliceBF0Fn 8 0 = -276 := rfl
@[simp] private lemma sliceBF0Fn_v_8_1 : sliceBF0Fn 8 1 = 236 := rfl
@[simp] private lemma sliceBF0Fn_v_8_2 : sliceBF0Fn 8 2 = 1838 := rfl
@[simp] private lemma sliceBF0Fn_v_8_3 : sliceBF0Fn 8 3 = -1668 := rfl
@[simp] private lemma sliceBF0Fn_v_8_4 : sliceBF0Fn 8 4 = -2938 := rfl
@[simp] private lemma sliceBF0Fn_v_8_5 : sliceBF0Fn 8 5 = 1504 := rfl
@[simp] private lemma sliceBF0Fn_v_8_6 : sliceBF0Fn 8 6 = 1903 := rfl
@[simp] private lemma sliceBF0Fn_v_8_7 : sliceBF0Fn 8 7 = -252 := rfl
@[simp] private lemma sliceBF0Fn_v_8_8 : sliceBF0Fn 8 8 = 28 := rfl
@[simp] private lemma sliceBF0Fn_v_8_9 : sliceBF0Fn 8 9 = 180 := rfl
@[simp] private lemma sliceBF0Fn_v_8_10 : sliceBF0Fn 8 10 = -27 := rfl
@[simp] private lemma sliceBF0Fn_v_9_0 : sliceBF0Fn 9 0 = 160 := rfl
@[simp] private lemma sliceBF0Fn_v_9_1 : sliceBF0Fn 9 1 = 360 := rfl
@[simp] private lemma sliceBF0Fn_v_9_2 : sliceBF0Fn 9 2 = -876 := rfl
@[simp] private lemma sliceBF0Fn_v_9_3 : sliceBF0Fn 9 3 = -900 := rfl
@[simp] private lemma sliceBF0Fn_v_9_4 : sliceBF0Fn 9 4 = 1388 := rfl
@[simp] private lemma sliceBF0Fn_v_9_5 : sliceBF0Fn 9 5 = 630 := rfl
@[simp] private lemma sliceBF0Fn_v_9_6 : sliceBF0Fn 9 6 = -564 := rfl
@[simp] private lemma sliceBF0Fn_v_9_7 : sliceBF0Fn 9 7 = -160 := rfl
@[simp] private lemma sliceBF0Fn_v_9_8 : sliceBF0Fn 9 8 = -108 := rfl
@[simp] private lemma sliceBF0Fn_v_9_9 : sliceBF0Fn 9 9 = -90 := rfl
@[simp] private lemma sliceBF0Fn_v_9_10 : sliceBF0Fn 9 10 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_10_0 : sliceBF0Fn 10 0 = -32 := rfl
@[simp] private lemma sliceBF0Fn_v_10_1 : sliceBF0Fn 10 1 = -160 := rfl
@[simp] private lemma sliceBF0Fn_v_10_2 : sliceBF0Fn 10 2 = -20 := rfl
@[simp] private lemma sliceBF0Fn_v_10_3 : sliceBF0Fn 10 3 = 580 := rfl
@[simp] private lemma sliceBF0Fn_v_10_4 : sliceBF0Fn 10 4 = 109 := rfl
@[simp] private lemma sliceBF0Fn_v_10_5 : sliceBF0Fn 10 5 = -240 := rfl
@[simp] private lemma sliceBF0Fn_v_10_6 : sliceBF0Fn 10 6 = -158 := rfl
@[simp] private lemma sliceBF0Fn_v_10_7 : sliceBF0Fn 10 7 = -180 := rfl
@[simp] private lemma sliceBF0Fn_v_10_8 : sliceBF0Fn 10 8 = -75 := rfl
@[simp] private lemma sliceBF0Fn_v_10_9 : sliceBF0Fn 10 9 = 0 := rfl
@[simp] private lemma sliceBF0Fn_v_10_10 : sliceBF0Fn 10 10 = 0 := rfl

set_option maxHeartbeats 800000 in
lemma sliceBQ1_factored_eq :
    sliceBQ1 =
      4 * (bivA - 1) ^ 2 * (bivA + 1) ^ 2 * (bivA - bivB) ^ 2 * (bivA + bivB) ^ 2 *
        (bivB - 1) ^ 2 * (bivB + 1) ^ 2 * (bivA * bivB - 1) ^ 2 := by
  unfold sliceBQ1 tableToBiv bivA bivB
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [sliceBF1Fn_v_0_0, sliceBF1Fn_v_0_1, sliceBF1Fn_v_0_2, sliceBF1Fn_v_0_3, sliceBF1Fn_v_0_4,
    sliceBF1Fn_v_0_5, sliceBF1Fn_v_0_6, sliceBF1Fn_v_0_7, sliceBF1Fn_v_0_8, sliceBF1Fn_v_0_9, sliceBF1Fn_v_0_10,
    sliceBF1Fn_v_1_0, sliceBF1Fn_v_1_1, sliceBF1Fn_v_1_2, sliceBF1Fn_v_1_3, sliceBF1Fn_v_1_4,
    sliceBF1Fn_v_1_5, sliceBF1Fn_v_1_6, sliceBF1Fn_v_1_7, sliceBF1Fn_v_1_8, sliceBF1Fn_v_1_9, sliceBF1Fn_v_1_10,
    sliceBF1Fn_v_2_0, sliceBF1Fn_v_2_1, sliceBF1Fn_v_2_2, sliceBF1Fn_v_2_3, sliceBF1Fn_v_2_4,
    sliceBF1Fn_v_2_5, sliceBF1Fn_v_2_6, sliceBF1Fn_v_2_7, sliceBF1Fn_v_2_8, sliceBF1Fn_v_2_9, sliceBF1Fn_v_2_10,
    sliceBF1Fn_v_3_0, sliceBF1Fn_v_3_1, sliceBF1Fn_v_3_2, sliceBF1Fn_v_3_3, sliceBF1Fn_v_3_4,
    sliceBF1Fn_v_3_5, sliceBF1Fn_v_3_6, sliceBF1Fn_v_3_7, sliceBF1Fn_v_3_8, sliceBF1Fn_v_3_9, sliceBF1Fn_v_3_10,
    sliceBF1Fn_v_4_0, sliceBF1Fn_v_4_1, sliceBF1Fn_v_4_2, sliceBF1Fn_v_4_3, sliceBF1Fn_v_4_4,
    sliceBF1Fn_v_4_5, sliceBF1Fn_v_4_6, sliceBF1Fn_v_4_7, sliceBF1Fn_v_4_8, sliceBF1Fn_v_4_9, sliceBF1Fn_v_4_10,
    sliceBF1Fn_v_5_0, sliceBF1Fn_v_5_1, sliceBF1Fn_v_5_2, sliceBF1Fn_v_5_3, sliceBF1Fn_v_5_4,
    sliceBF1Fn_v_5_5, sliceBF1Fn_v_5_6, sliceBF1Fn_v_5_7, sliceBF1Fn_v_5_8, sliceBF1Fn_v_5_9, sliceBF1Fn_v_5_10,
    sliceBF1Fn_v_6_0, sliceBF1Fn_v_6_1, sliceBF1Fn_v_6_2, sliceBF1Fn_v_6_3, sliceBF1Fn_v_6_4,
    sliceBF1Fn_v_6_5, sliceBF1Fn_v_6_6, sliceBF1Fn_v_6_7, sliceBF1Fn_v_6_8, sliceBF1Fn_v_6_9, sliceBF1Fn_v_6_10,
    sliceBF1Fn_v_7_0, sliceBF1Fn_v_7_1, sliceBF1Fn_v_7_2, sliceBF1Fn_v_7_3, sliceBF1Fn_v_7_4,
    sliceBF1Fn_v_7_5, sliceBF1Fn_v_7_6, sliceBF1Fn_v_7_7, sliceBF1Fn_v_7_8, sliceBF1Fn_v_7_9, sliceBF1Fn_v_7_10,
    sliceBF1Fn_v_8_0, sliceBF1Fn_v_8_1, sliceBF1Fn_v_8_2, sliceBF1Fn_v_8_3, sliceBF1Fn_v_8_4,
    sliceBF1Fn_v_8_5, sliceBF1Fn_v_8_6, sliceBF1Fn_v_8_7, sliceBF1Fn_v_8_8, sliceBF1Fn_v_8_9, sliceBF1Fn_v_8_10,
    sliceBF1Fn_v_9_0, sliceBF1Fn_v_9_1, sliceBF1Fn_v_9_2, sliceBF1Fn_v_9_3, sliceBF1Fn_v_9_4,
    sliceBF1Fn_v_9_5, sliceBF1Fn_v_9_6, sliceBF1Fn_v_9_7, sliceBF1Fn_v_9_8, sliceBF1Fn_v_9_9, sliceBF1Fn_v_9_10,
    sliceBF1Fn_v_10_0, sliceBF1Fn_v_10_1, sliceBF1Fn_v_10_2, sliceBF1Fn_v_10_3, sliceBF1Fn_v_10_4,
    sliceBF1Fn_v_10_5, sliceBF1Fn_v_10_6, sliceBF1Fn_v_10_7, sliceBF1Fn_v_10_8, sliceBF1Fn_v_10_9, sliceBF1Fn_v_10_10,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, add_zero, zero_add,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  ring

set_option maxHeartbeats 800000 in
lemma sliceBF0_factored_eq :
    sliceBF0 =
      -(3 * (bivA * bivB - 1) ^ 2 + 8 * (bivA + bivB) ^ 2) *
        (5 * bivA ^ 4 * bivB ^ 3 + 6 * bivA ^ 4 * bivB ^ 2 - 5 * bivA ^ 4 * bivB - 2 * bivA ^ 4 +
         3 * bivA ^ 3 * bivB ^ 4 - 8 * bivA ^ 3 * bivB ^ 2 + 5 * bivA ^ 3 -
         6 * bivA ^ 2 * bivB ^ 4 - 8 * bivA ^ 2 * bivB ^ 3 + 8 * bivA ^ 2 * bivB - 2 * bivA ^ 2 -
         3 * bivA * bivB ^ 4 + 8 * bivA * bivB ^ 2 - 5 * bivA +
         2 * bivB ^ 4 + 3 * bivB ^ 3 + 2 * bivB ^ 2 - 3 * bivB) ^ 2 := by
  unfold sliceBF0 tableToBiv bivA bivB
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [sliceBF0Fn_v_0_0, sliceBF0Fn_v_0_1, sliceBF0Fn_v_0_2, sliceBF0Fn_v_0_3, sliceBF0Fn_v_0_4,
    sliceBF0Fn_v_0_5, sliceBF0Fn_v_0_6, sliceBF0Fn_v_0_7, sliceBF0Fn_v_0_8, sliceBF0Fn_v_0_9, sliceBF0Fn_v_0_10,
    sliceBF0Fn_v_1_0, sliceBF0Fn_v_1_1, sliceBF0Fn_v_1_2, sliceBF0Fn_v_1_3, sliceBF0Fn_v_1_4,
    sliceBF0Fn_v_1_5, sliceBF0Fn_v_1_6, sliceBF0Fn_v_1_7, sliceBF0Fn_v_1_8, sliceBF0Fn_v_1_9, sliceBF0Fn_v_1_10,
    sliceBF0Fn_v_2_0, sliceBF0Fn_v_2_1, sliceBF0Fn_v_2_2, sliceBF0Fn_v_2_3, sliceBF0Fn_v_2_4,
    sliceBF0Fn_v_2_5, sliceBF0Fn_v_2_6, sliceBF0Fn_v_2_7, sliceBF0Fn_v_2_8, sliceBF0Fn_v_2_9, sliceBF0Fn_v_2_10,
    sliceBF0Fn_v_3_0, sliceBF0Fn_v_3_1, sliceBF0Fn_v_3_2, sliceBF0Fn_v_3_3, sliceBF0Fn_v_3_4,
    sliceBF0Fn_v_3_5, sliceBF0Fn_v_3_6, sliceBF0Fn_v_3_7, sliceBF0Fn_v_3_8, sliceBF0Fn_v_3_9, sliceBF0Fn_v_3_10,
    sliceBF0Fn_v_4_0, sliceBF0Fn_v_4_1, sliceBF0Fn_v_4_2, sliceBF0Fn_v_4_3, sliceBF0Fn_v_4_4,
    sliceBF0Fn_v_4_5, sliceBF0Fn_v_4_6, sliceBF0Fn_v_4_7, sliceBF0Fn_v_4_8, sliceBF0Fn_v_4_9, sliceBF0Fn_v_4_10,
    sliceBF0Fn_v_5_0, sliceBF0Fn_v_5_1, sliceBF0Fn_v_5_2, sliceBF0Fn_v_5_3, sliceBF0Fn_v_5_4,
    sliceBF0Fn_v_5_5, sliceBF0Fn_v_5_6, sliceBF0Fn_v_5_7, sliceBF0Fn_v_5_8, sliceBF0Fn_v_5_9, sliceBF0Fn_v_5_10,
    sliceBF0Fn_v_6_0, sliceBF0Fn_v_6_1, sliceBF0Fn_v_6_2, sliceBF0Fn_v_6_3, sliceBF0Fn_v_6_4,
    sliceBF0Fn_v_6_5, sliceBF0Fn_v_6_6, sliceBF0Fn_v_6_7, sliceBF0Fn_v_6_8, sliceBF0Fn_v_6_9, sliceBF0Fn_v_6_10,
    sliceBF0Fn_v_7_0, sliceBF0Fn_v_7_1, sliceBF0Fn_v_7_2, sliceBF0Fn_v_7_3, sliceBF0Fn_v_7_4,
    sliceBF0Fn_v_7_5, sliceBF0Fn_v_7_6, sliceBF0Fn_v_7_7, sliceBF0Fn_v_7_8, sliceBF0Fn_v_7_9, sliceBF0Fn_v_7_10,
    sliceBF0Fn_v_8_0, sliceBF0Fn_v_8_1, sliceBF0Fn_v_8_2, sliceBF0Fn_v_8_3, sliceBF0Fn_v_8_4,
    sliceBF0Fn_v_8_5, sliceBF0Fn_v_8_6, sliceBF0Fn_v_8_7, sliceBF0Fn_v_8_8, sliceBF0Fn_v_8_9, sliceBF0Fn_v_8_10,
    sliceBF0Fn_v_9_0, sliceBF0Fn_v_9_1, sliceBF0Fn_v_9_2, sliceBF0Fn_v_9_3, sliceBF0Fn_v_9_4,
    sliceBF0Fn_v_9_5, sliceBF0Fn_v_9_6, sliceBF0Fn_v_9_7, sliceBF0Fn_v_9_8, sliceBF0Fn_v_9_9, sliceBF0Fn_v_9_10,
    sliceBF0Fn_v_10_0, sliceBF0Fn_v_10_1, sliceBF0Fn_v_10_2, sliceBF0Fn_v_10_3, sliceBF0Fn_v_10_4,
    sliceBF0Fn_v_10_5, sliceBF0Fn_v_10_6, sliceBF0Fn_v_10_7, sliceBF0Fn_v_10_8, sliceBF0Fn_v_10_9, sliceBF0Fn_v_10_10,
    Int.cast_zero, Int.cast_neg, Int.cast_ofNat, add_zero, zero_add,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
  ring

noncomputable abbrev derivB (f : BivPoly) : BivPoly := Polynomial.derivative f

noncomputable def derivA (f : BivPoly) : BivPoly :=
  ∑ jb ∈ Finset.range (f.natDegree + 1),
    Polynomial.monomial jb (Polynomial.derivative (f.coeff jb))

@[simp] lemma coeff_derivA (f : BivPoly) (jb : ℕ) :
    (derivA f).coeff jb = Polynomial.derivative (f.coeff jb) := by
  unfold derivA
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hjb : jb < f.natDegree + 1
  · rw [Finset.sum_eq_single jb
      (fun b _ hb => ite_eq_right_iff.mpr fun h => absurd h hb)
      (fun h => absurd (Finset.mem_range.mpr hjb) h),
      ite_eq_left_iff.mpr fun h => absurd rfl h]
  · rw [Finset.sum_eq_zero (fun b hb =>
        ite_eq_right_iff.mpr fun h => by have := Finset.mem_range.mp hb; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

@[simp] lemma derivA_zero : derivA 0 = 0 := by
  apply Polynomial.ext; intro jb; simp

lemma natDegree_derivA_le (f : BivPoly) : (derivA f).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun jb hjb => ?_
  rw [coeff_derivA, Polynomial.coeff_eq_zero_of_natDegree_lt hjb, map_zero]

lemma derivA_add (f g : BivPoly) : derivA (f + g) = derivA f + derivA g := by
  apply Polynomial.ext; intro jb
  simp [coeff_derivA]

lemma derivA_sub (f g : BivPoly) : derivA (f - g) = derivA f - derivA g := by
  apply Polynomial.ext; intro jb
  simp [coeff_derivA]

lemma derivA_C_C_mul (c : ℂ) (f : BivPoly) :
    derivA (Polynomial.C (Polynomial.C c) * f) = Polynomial.C (Polynomial.C c) * derivA f := by
  apply Polynomial.ext; intro jb
  simp [coeff_derivA, Polynomial.coeff_C_mul]

lemma derivB_C_C_mul (c : ℂ) (f : BivPoly) :
    derivB (Polynomial.C (Polynomial.C c) * f) = Polynomial.C (Polynomial.C c) * derivB f :=
  Polynomial.derivative_C_mul _ _

lemma derivA_mul (f g : BivPoly) : derivA (f * g) = f * derivA g + derivA f * g := by
  apply Polynomial.ext; intro jb
  simp only [coeff_derivA, Polynomial.coeff_add, Polynomial.coeff_mul,
    map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib]
  rw [add_comm]

lemma coeff_mul_nat_add_one (p : Polynomial ℂ) (m n : ℕ) :
    (p * ((m : Polynomial ℂ) + 1)).coeff n = p.coeff n * ((m : ℂ) + 1) := by
  have hc : ((m : Polynomial ℂ) + 1) = Polynomial.C ((m : ℂ) + 1) := by simp
  rw [hc, mul_comm, Polynomial.coeff_C_mul, mul_comm]

lemma derivA_derivB_comm (f : BivPoly) : derivB (derivA f) = derivA (derivB f) := by
  apply Polynomial.ext; intro jb
  apply Polynomial.ext; intro ia
  simp only [coeff_derivA, derivB, Polynomial.coeff_derivative, coeff_mul_nat_add_one]
  ring

noncomputable def ruppertOp (f G H : BivPoly) : BivPoly :=
  f * (derivB G - derivA H) + H * derivA f - G * derivB f

lemma ruppertOp_self (f : BivPoly) : ruppertOp f (derivA f) (derivB f) = 0 := by
  unfold ruppertOp
  rw [derivA_derivB_comm]
  ring

lemma ruppertOp_factor (g h : BivPoly) :
    ruppertOp (g * h) (h * derivA g) (h * derivB g) = 0 := by
  unfold ruppertOp
  have hdB : derivB (g * h) = derivB g * h + g * derivB h := by
    unfold derivB; rw [Polynomial.derivative_mul]
  have hdBG : derivB (h * derivA g) = derivB h * derivA g + h * derivB (derivA g) := by
    unfold derivB; rw [Polynomial.derivative_mul]
  rw [hdB, hdBG, derivA_mul g h, derivA_mul h (derivB g), derivA_derivB_comm]
  ring

lemma ruppertOp_sub_right (f G₁ H₁ G₂ H₂ : BivPoly) :
    ruppertOp f (G₁ - G₂) (H₁ - H₂) = ruppertOp f G₁ H₁ - ruppertOp f G₂ H₂ := by
  unfold ruppertOp derivB
  rw [map_sub, derivA_sub]
  ring

lemma ruppertOp_add_right (f G₁ H₁ G₂ H₂ : BivPoly) :
    ruppertOp f (G₁ + G₂) (H₁ + H₂) = ruppertOp f G₁ H₁ + ruppertOp f G₂ H₂ := by
  unfold ruppertOp derivB
  rw [map_add, derivA_add]
  ring

lemma ruppertOp_C_C_mul_right (f : BivPoly) (c : ℂ) (G H : BivPoly) :
    ruppertOp f (Polynomial.C (Polynomial.C c) * G) (Polynomial.C (Polynomial.C c) * H) =
      Polynomial.C (Polynomial.C c) * ruppertOp f G H := by
  unfold ruppertOp
  rw [derivB_C_C_mul, derivA_C_C_mul]
  ring

lemma ruppertOp_pencil (K : ℂ) (G H : BivPoly) :
    ruppertOp (sliceBPencil K) G H =
      Polynomial.C (Polynomial.C K) * ruppertOp sliceBQ1 G H + ruppertOp sliceBF0 G H := by
  unfold sliceBPencil ruppertOp
  have hdB : derivB (Polynomial.C (Polynomial.C K) * sliceBQ1 + sliceBF0) =
      Polynomial.C (Polynomial.C K) * derivB sliceBQ1 + derivB sliceBF0 := by
    unfold derivB; rw [map_add, Polynomial.derivative_C_mul]
  have hdA : derivA (Polynomial.C (Polynomial.C K) * sliceBQ1 + sliceBF0) =
      Polynomial.C (Polynomial.C K) * derivA sliceBQ1 + derivA sliceBF0 := by
    rw [derivA_add, derivA_C_C_mul]
  rw [hdB, hdA]
  ring

noncomputable def innerToOuterHom : Polynomial ℂ →+* BivPoly :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X

noncomputable def swapBivHom : BivPoly →+* BivPoly :=
  Polynomial.eval₂RingHom innerToOuterHom (Polynomial.C Polynomial.X)

lemma coeff_innerToOuterHom (p : Polynomial ℂ) (ia jb : ℕ) :
    ((innerToOuterHom p).coeff jb).coeff ia = if ia = 0 then p.coeff jb else 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n c =>
    unfold innerToOuterHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hia : ia = 0 <;> by_cases hnj : n = jb <;> simp [hia, hnj, Polynomial.coeff_C]

lemma coeff_swapBivHom (f : BivPoly) (ia jb : ℕ) :
    ((swapBivHom f).coeff ia).coeff jb = (f.coeff jb).coeff ia := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂,
        Polynomial.coeff_add, Polynomial.coeff_add]
  | monomial n p =>
    unfold swapBivHom
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    rw [← Polynomial.C_pow, mul_comm, Polynomial.coeff_C_mul, mul_comm, Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · rw [coeff_innerToOuterHom]
      split_ifs with h0
      · have hnj : n = jb := by omega
        subst hnj
        rw [Polynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => absurd rfl h]
      · have hne : n ≠ jb := by omega
        rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hne, Polynomial.coeff_zero]
    · have hne : n ≠ jb := by omega
      rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hne, Polynomial.coeff_zero]

lemma swapBivHom_involutive (f : BivPoly) : swapBivHom (swapBivHom f) = f := by
  apply Polynomial.ext; intro jb
  apply Polynomial.ext; intro ia
  rw [coeff_swapBivHom, coeff_swapBivHom]

lemma swapBivHom_eq_zero_iff (f : BivPoly) : swapBivHom f = 0 ↔ f = 0 :=
  ⟨fun h => by rw [← swapBivHom_involutive f, h, map_zero], fun h => by rw [h, map_zero]⟩

lemma swapBivHom_derivA (f : BivPoly) : swapBivHom (derivA f) = derivB (swapBivHom f) := by
  apply Polynomial.ext; intro ia
  apply Polynomial.ext; intro jb
  rw [coeff_swapBivHom]
  simp only [coeff_derivA, derivB, Polynomial.coeff_derivative, coeff_mul_nat_add_one]
  rw [coeff_swapBivHom]

lemma coeff_natDegree_le_swap (f : BivPoly) (jb : ℕ) :
    (f.coeff jb).natDegree ≤ (swapBivHom f).natDegree := by
  by_cases h0 : f.coeff jb = 0
  · simp [h0]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun ia hia => ?_
    rw [← coeff_swapBivHom, Polynomial.coeff_eq_zero_of_natDegree_lt hia, Polynomial.coeff_zero]

lemma swap_natDegree_le_of_coeff_le {f : BivPoly} {m : ℕ}
    (h : ∀ jb, (f.coeff jb).natDegree ≤ m) : (swapBivHom f).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun ia hia => ?_
  apply Polynomial.ext; intro jb
  rw [Polynomial.coeff_zero, coeff_swapBivHom]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h jb) hia)

lemma coeff_mul_bivMon (f : BivPoly) (ia d ra rb : ℕ) :
    ((f * bivMon ia d).coeff rb).coeff ra =
      if ia ≤ ra ∧ d ≤ rb then (f.coeff (rb - d)).coeff (ra - ia) else 0 := by
  unfold bivMon
  have hcomm : f * Polynomial.monomial d (Polynomial.monomial ia (1 : ℂ)) =
      Polynomial.C (Polynomial.monomial ia (1 : ℂ)) * (f * Polynomial.X ^ d) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
  rw [hcomm, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  by_cases hd : d ≤ rb
  · rw [ite_eq_left_iff.mpr fun h => absurd hd h,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
        mul_comm, Polynomial.coeff_mul_X_pow']
    by_cases hia : ia ≤ ra <;> simp [hd, hia]
  · simp [hd]

lemma coeff_ruppertOp_G_monomial (F : ℕ → ℕ → ℤ)
    (hzero : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → F ia jb = 0)
    (ia jb : ℕ) (hia : ia < 10) (hjb : jb < 11) (ra rb : ℕ) (_hra : ra < 20) (hrb : rb < 20) :
    ((ruppertOp (tableToBiv F) (bivMon ia jb) 0).coeff rb).coeff ra =
      (ruppertEntry400x220 F (ra * 20 + rb) (ia * 11 + jb) : ℂ) := by
  have hr_div : (ra * 20 + rb) / 20 = ra := by omega
  have hr_mod : (ra * 20 + rb) % 20 = rb := by omega
  have hc_lt : ia * 11 + jb < 110 := by omega
  have hc_div : (ia * 11 + jb) / 11 = ia := by omega
  have hc_mod : (ia * 11 + jb) % 11 = jb := by omega
  unfold ruppertEntry400x220
  simp only [hr_div, hr_mod, ite_eq_left_iff.mpr fun h => absurd hc_lt h, hc_div, hc_mod]
  unfold ruppertOp
  rw [derivA_zero, sub_zero, zero_mul, add_zero, Polynomial.coeff_sub, Polynomial.coeff_sub]
  have hdG : derivB (bivMon ia jb) =
      Polynomial.C (Polynomial.C (jb : ℂ)) * bivMon ia (jb - 1) := by
    unfold derivB bivMon
    cases jb with
    | zero => simp
    | succ k =>
      rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
      apply Polynomial.ext; intro m
      apply Polynomial.ext; intro n
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
      split_ifs with hkm
      · subst hkm
        have hc : ((k + 1 : ℕ) : Polynomial ℂ) = Polynomial.C ((k + 1 : ℕ) : ℂ) := by simp
        rw [hc, mul_comm, Polynomial.coeff_C_mul]
      · simp
  have ht1 : ((tableToBiv F * derivB (bivMon ia jb)).coeff rb).coeff ra =
      if ia ≤ ra ∧ jb ≤ rb + 1 then
        (jb : ℂ) * (F (ra - ia) (rb + 1 - jb) : ℂ)
      else 0 := by
    rw [hdG, ← mul_assoc, mul_comm (tableToBiv F), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_mul_bivMon]
    cases jb with
    | zero => simp
    | succ k =>
      have hk1 : k + 1 ≤ rb + 1 ↔ k ≤ rb := by omega
      have hk2 : rb - k = rb + 1 - (k + 1) := by omega
      simp only [Nat.add_sub_cancel, hk1, mul_ite, mul_zero, hk2,
        coeff_tableToBiv F hzero]
  have ht2 : ((bivMon ia jb * derivB (tableToBiv F)).coeff rb).coeff ra =
      if ia ≤ ra ∧ jb ≤ rb + 1 then
        (((rb + 1 - jb : ℕ) : ℂ) * (F (ra - ia) (rb + 1 - jb) : ℂ))
      else 0 := by
    rw [mul_comm, coeff_mul_bivMon]
    by_cases h1 : ia ≤ ra
    · by_cases h2 : jb ≤ rb
      · have h2' : jb ≤ rb + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2'⟩ h]
        unfold derivB
        rw [Polynomial.coeff_derivative, coeff_mul_nat_add_one, coeff_tableToBiv F hzero]
        have hsub : rb - jb + 1 = rb + 1 - jb := by omega
        rw [hsub, Nat.cast_sub h2, Nat.cast_sub h2']; push_cast; ring
      · rw [ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb) => absurd h.2 h2]
        by_cases h2' : jb ≤ rb + 1
        · have heq : jb = rb + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2'⟩ h,
              heq, Nat.sub_self, Nat.cast_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb + 1) => absurd h.2 h2']
    · rw [ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb) => absurd h.1 h1,
          ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb + 1) => absurd h.1 h1]
  rw [ht1, ht2]
  split_ifs with h
  · have hcast : (((rb + 1 - jb : ℕ) : ℂ)) = (rb : ℂ) + 1 - (jb : ℂ) := by
      rw [Nat.cast_sub h.2]; push_cast; ring
    rw [hcast]; push_cast; ring
  · simp

lemma coeff_ruppertOp_H_monomial (F : ℕ → ℕ → ℤ)
    (hzero : ∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → F ia jb = 0)
    (ia jb : ℕ) (hia : ia < 11) (hjb : jb < 10) (ra rb : ℕ) (_hra : ra < 20) (hrb : rb < 20) :
    ((ruppertOp (tableToBiv F) 0 (bivMon ia jb)).coeff rb).coeff ra =
      (ruppertEntry400x220 F (ra * 20 + rb) (110 + ia * 10 + jb) : ℂ) := by
  have hr_div : (ra * 20 + rb) / 20 = ra := by omega
  have hr_mod : (ra * 20 + rb) % 20 = rb := by omega
  have hc_nlt : ¬(110 + ia * 10 + jb < 110) := by omega
  have hc_sub : 110 + ia * 10 + jb - 110 = ia * 10 + jb := by omega
  have hc_div : (ia * 10 + jb) / 10 = ia := by omega
  have hc_mod : (ia * 10 + jb) % 10 = jb := by omega
  unfold ruppertEntry400x220
  simp only [hr_div, hr_mod, ite_eq_right_iff.mpr fun h => absurd h hc_nlt, hc_sub, hc_div, hc_mod]
  have hrop : ruppertOp (tableToBiv F) 0 (bivMon ia jb) =
      bivMon ia jb * derivA (tableToBiv F) - tableToBiv F * derivA (bivMon ia jb) := by
    unfold ruppertOp derivB
    rw [map_zero]
    ring
  have hdH : derivA (bivMon ia jb) =
      Polynomial.C (Polynomial.C (ia : ℂ)) * bivMon (ia - 1) jb := by
    cases ia with
    | zero =>
      apply Polynomial.ext; intro m; apply Polynomial.ext; intro n
      simp only [coeff_derivA, bivMon, Polynomial.coeff_monomial, Nat.cast_zero, map_zero, zero_mul,
        Polynomial.coeff_zero]
      split_ifs <;> simp
    | succ k =>
      apply Polynomial.ext; intro m; apply Polynomial.ext; intro n
      simp only [coeff_derivA, bivMon, Polynomial.coeff_C_mul, Polynomial.coeff_monomial,
        Nat.add_sub_cancel]
      split_ifs with hjm
      · subst hjm
        rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, one_mul,
            Polynomial.coeff_monomial]
        by_cases hkn : k = n <;> simp [hkn, Polynomial.coeff_monomial]
      · simp
  have ht1 : ((tableToBiv F * derivA (bivMon ia jb)).coeff rb).coeff ra =
      if jb ≤ rb ∧ ia ≤ ra + 1 then
        (ia : ℂ) * (F (ra + 1 - ia) (rb - jb) : ℂ)
      else 0 := by
    rw [hdH, ← mul_assoc, mul_comm (tableToBiv F), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_mul_bivMon]
    cases ia with
    | zero => simp
    | succ k =>
      have hk1 : k ≤ ra ∧ jb ≤ rb ↔ jb ≤ rb ∧ k + 1 ≤ ra + 1 := by omega
      have hk2 : ra - k = ra + 1 - (k + 1) := by omega
      simp only [Nat.add_sub_cancel, hk1, mul_ite, mul_zero, hk2,
        coeff_tableToBiv F hzero]
  have ht2 : ((bivMon ia jb * derivA (tableToBiv F)).coeff rb).coeff ra =
      if jb ≤ rb ∧ ia ≤ ra + 1 then
        (((ra + 1 - ia : ℕ) : ℂ) * (F (ra + 1 - ia) (rb - jb) : ℂ))
      else 0 := by
    rw [mul_comm, coeff_mul_bivMon]
    by_cases h1 : jb ≤ rb
    · by_cases h2 : ia ≤ ra
      · have h2' : ia ≤ ra + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h => absurd ⟨h2, h1⟩ h,
            ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2'⟩ h,
            coeff_derivA, Polynomial.coeff_derivative, coeff_tableToBiv F hzero]
        have hsub : ra - ia + 1 = ra + 1 - ia := by omega
        rw [hsub, Nat.cast_sub h2, Nat.cast_sub h2']; push_cast; ring
      · rw [ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb) => absurd h.1 h2]
        by_cases h2' : ia ≤ ra + 1
        · have heq : ia = ra + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2'⟩ h,
              heq, Nat.sub_self, Nat.cast_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr fun (h : jb ≤ rb ∧ ia ≤ ra + 1) => absurd h.2 h2']
    · rw [ite_eq_right_iff.mpr fun (h : ia ≤ ra ∧ jb ≤ rb) => absurd h.2 h1,
          ite_eq_right_iff.mpr fun (h : jb ≤ rb ∧ ia ≤ ra + 1) => absurd h.1 h1]
  rw [hrop, Polynomial.coeff_sub, Polynomial.coeff_sub, ht2, ht1]
  split_ifs with h
  · have hcast : (((ra + 1 - ia : ℕ) : ℂ)) = (ra : ℂ) + 1 - (ia : ℂ) := by
      rw [Nat.cast_sub h.2]; push_cast; ring
    rw [hcast]; push_cast; ring
  · simp

lemma bivPoly_eq_sum_monomials {P : BivPoly} {m n : ℕ}
    (hdb : P.natDegree ≤ n) (hda : ∀ jb, (P.coeff jb).natDegree ≤ m) :
    P = ∑ jb ∈ Finset.range (n + 1), ∑ ia ∈ Finset.range (m + 1),
      Polynomial.C (Polynomial.C ((P.coeff jb).coeff ia)) * bivMon ia jb := by
  apply Polynomial.ext; intro jb
  apply Polynomial.ext; intro ia
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, bivMon,
    Polynomial.coeff_monomial]
  by_cases hjb : jb < n + 1
  · rw [Finset.sum_eq_single jb
      (fun b _ hb => by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right_iff.mpr fun h => absurd h hb, Polynomial.coeff_zero, mul_zero])
      (fun h => absurd (Finset.mem_range.mpr hjb) h)]
    simp only [↓reduceIte]
    by_cases hia : ia < m + 1
    · rw [Finset.sum_eq_single ia
        (fun a _ ha => by
          rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h ha, mul_zero])
        (fun h => absurd (Finset.mem_range.mpr hia) h)]
      rw [Polynomial.coeff_monomial, ite_eq_left_iff.mpr fun h => absurd rfl h, mul_one]
    · rw [Finset.sum_eq_zero (fun a ha => by
          have hne : a ≠ ia := by have := Finset.mem_range.mp ha; omega
          rw [Polynomial.coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero])]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hda jb) (by omega))
  · rw [Finset.sum_eq_zero (fun b hb => by
        have hne : b ≠ jb := by have := Finset.mem_range.mp hb; omega
        exact Finset.sum_eq_zero fun a _ => by
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, Polynomial.coeff_zero, mul_zero])]
    have hp0 : P.coeff jb = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdb (by omega))
    simp [hp0]

lemma ruppertOp_sliceBPencil_trivial_of_drop_zero {K : ℂ} (hK : K ≠ 0) {G H : BivPoly}
    (hGb : G.natDegree ≤ 10) (hGa : ∀ jb, (G.coeff jb).natDegree ≤ 9)
    (hHb : H.natDegree ≤ 9) (hHa : ∀ jb, (H.coeff jb).natDegree ≤ 10)
    (hdrop : (G.coeff 8).coeff 9 = 0)
    (hrup : ruppertOp (sliceBPencil K) G H = 0) :
    G = 0 ∧ H = 0 := by
  let vec220 : Fin 220 → ℂ := fun c =>
    if c.1 < 110 then
      (G.coeff (c.1 % 11)).coeff (c.1 / 11)
    else
      let c2 := c.1 - 110
      (H.coeff (c2 % 10)).coeff (c2 / 10)
  have hvec_drop : vec220 ⟨107, by decide⟩ = 0 := by
    dsimp only [vec220]
    rw [ite_eq_left_iff.mpr fun h => absurd (by decide : 107 < 110) h]
    exact hdrop
  let v219 : Fin 219 → ℂ := fun c => vec220 ⟨colIdx219To220 c.1, colIdx219To220_lt c.1 c.2⟩
  let basisG : Fin 220 → BivPoly := fun c =>
    if c.1 < 110 then bivMon (c.1 / 11) (c.1 % 11) else 0
  let basisH : Fin 220 → BivPoly := fun c =>
    if c.1 < 110 then 0 else bivMon ((c.1 - 110) / 10) ((c.1 - 110) % 10)
  have hG_sum : G = ∑ c : Fin 220, Polynomial.C (Polynomial.C (vec220 c)) * basisG c := by
    rw [bivPoly_eq_sum_monomials hGb hGa]
    symm
    have hsplit : (∑ c : Fin 220, Polynomial.C (Polynomial.C (vec220 c)) * basisG c) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin 220 => c.1 < 110),
          Polynomial.C (Polynomial.C (vec220 c)) * basisG c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hge : ¬(c.1 < 110) := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
      simp [basisG, hge]
    rw [hsplit, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (c : Fin 220) (_ : c ∈ Finset.univ.filter (fun c : Fin 220 => c.1 < 110)) =>
        (c.1 / 11, c.1 % 11))
      (fun c hc => by
        have hlt := (Finset.mem_filter.mp hc).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
      (fun c₁ _ c₂ _ heq => by
        rcases Prod.mk.inj heq with ⟨_, _⟩
        ext; omega)
      (fun ⟨ia, jb⟩ hmem => by
        rcases Finset.mem_product.mp hmem with ⟨hia, hjb⟩
        have hia' := Finset.mem_range.mp hia
        have hjb' := Finset.mem_range.mp hjb
        refine ⟨⟨ia * 11 + jb, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        ext <;> dsimp <;> omega)
      (fun c hc => by
        have hlt := (Finset.mem_filter.mp hc).2
        simp [vec220, basisG, hlt])
  have hH_sum : H = ∑ c : Fin 220, Polynomial.C (Polynomial.C (vec220 c)) * basisH c := by
    rw [bivPoly_eq_sum_monomials hHb hHa]
    symm
    have hsplit : (∑ c : Fin 220, Polynomial.C (Polynomial.C (vec220 c)) * basisH c) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin 220 => ¬(c.1 < 110)),
          Polynomial.C (Polynomial.C (vec220 c)) * basisH c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      have hlt : c.1 < 110 := Classical.not_not.mp
        fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
      simp [basisH, hlt]
    rw [hsplit, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (c : Fin 220) (_ : c ∈ Finset.univ.filter (fun c : Fin 220 => ¬(c.1 < 110))) =>
        ((c.1 - 110) / 10, (c.1 - 110) % 10))
      (fun c hc => by
        have hge := (Finset.mem_filter.mp hc).2
        have hc2 := c.2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have hge₁ := (Finset.mem_filter.mp hc₁).2
        have hge₂ := (Finset.mem_filter.mp hc₂).2
        rcases Prod.mk.inj heq with ⟨_, _⟩
        ext; omega)
      (fun ⟨ia, jb⟩ hmem => by
        rcases Finset.mem_product.mp hmem with ⟨hia, hjb⟩
        have hia' := Finset.mem_range.mp hia
        have hjb' := Finset.mem_range.mp hjb
        refine ⟨⟨110 + ia * 10 + jb, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        ext <;> dsimp <;> omega)
      (fun c hc => by
        have hge := (Finset.mem_filter.mp hc).2
        simp [vec220, basisH, hge])
  have hrup_sum : ∀ (f : BivPoly),
      ruppertOp f G H =
        ∑ c : Fin 220, Polynomial.C (Polynomial.C (vec220 c)) *
          ruppertOp f (basisG c) (basisH c) := by
    intro f
    rw [hG_sum, hH_sum]
    have haux : ∀ (s : Finset (Fin 220)),
        ruppertOp f (∑ c ∈ s, Polynomial.C (Polynomial.C (vec220 c)) * basisG c)
          (∑ c ∈ s, Polynomial.C (Polynomial.C (vec220 c)) * basisH c) =
        ∑ c ∈ s, Polynomial.C (Polynomial.C (vec220 c)) * ruppertOp f (basisG c) (basisH c) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ruppertOp]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
            ruppertOp_add_right, ruppertOp_C_C_mul_right, ih]
    exact haux Finset.univ
  have hv219_eq : ∀ r : Fin 396,
      (∑ c : Fin 219, ((n0Entry r.1 c.1 : ℂ) + K * (n1Entry r.1 c.1 : ℂ)) * v219 c) = 0 := by
    intro r
    let r400 := nzRowTo400 r.1
    have hr400 : r400 < 400 := nzRowTo400_lt r.1 r.2
    let ra := r400 / 20
    let rb := r400 % 20
    have hra : ra < 20 := by omega
    have hrb : rb < 20 := by omega
    have hr_re : ra * 20 + rb = r400 := by omega
    have h0_coeff : ((ruppertOp (sliceBPencil K) G H).coeff rb).coeff ra = 0 := by
      rw [hrup]; simp
    rw [ruppertOp_pencil, hrup_sum sliceBQ1, hrup_sum sliceBF0] at h0_coeff
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      at h0_coeff
    have hbasis_coeff : ∀ (F : ℕ → ℕ → ℤ),
        (∀ {ia jb}, 11 ≤ ia ∨ 11 ≤ jb → F ia jb = 0) →
        ∀ c : Fin 220,
          ((ruppertOp (tableToBiv F) (basisG c) (basisH c)).coeff rb).coeff ra =
            (ruppertEntry400x220 F r400 c.1 : ℂ) := by
      intro F hF c
      dsimp only [basisG, basisH]
      split_ifs with hlt
      · have h1 := coeff_ruppertOp_G_monomial F hF (c.1 / 11) (c.1 % 11)
          (by omega) (by omega) ra rb hra hrb
        have hc_eq : (c.1 / 11) * 11 + c.1 % 11 = c.1 := by omega
        rwa [hr_re, hc_eq] at h1
      · have hc2 := c.2
        have h1 := coeff_ruppertOp_H_monomial F hF ((c.1 - 110) / 10) ((c.1 - 110) % 10)
          (by omega) (by omega) ra rb hra hrb
        have hc_eq : 110 + ((c.1 - 110) / 10) * 10 + (c.1 - 110) % 10 = c.1 := by omega
        rwa [hr_re, hc_eq] at h1
    simp_rw [show sliceBQ1 = tableToBiv sliceBF1Fn from rfl,
             show sliceBF0 = tableToBiv sliceBF0Fn from rfl,
             hbasis_coeff sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
             hbasis_coeff sliceBF0Fn sliceBF0Fn_eq_zero_of_ge] at h0_coeff
    let dropEquiv : Option (Fin 219) ≃ Fin 220 :=
      { toFun := fun o => match o with
          | none => ⟨107, by decide⟩
          | some c => ⟨colIdx219To220 c.1, colIdx219To220_lt c.1 c.2⟩
        invFun := fun c =>
          if h1 : c.1 = 107 then none
          else if h2 : c.1 < 107 then some ⟨c.1, by omega⟩
          else some ⟨c.1 - 1, by have := c.2; omega⟩
        left_inv := fun o => by
          cases o with
          | none => rfl
          | some c =>
            unfold colIdx219To220
            by_cases hc : c.1 < 107
            · simp [hc, show c.1 ≠ 107 by omega]
            · have hne : c.1 + 1 ≠ 107 := by omega
              have hnl : ¬(c.1 + 1 < 107) := by omega
              simp [hc, hne, hnl]
        right_inv := fun c => by
          by_cases h1 : c.1 = 107
          · simp [h1]; ext; exact h1.symm
          · by_cases h2 : c.1 < 107
            · simp [h1, h2, colIdx219To220]
            · have hnl : ¬(c.1 - 1 < 107) := by omega
              simp [h1, h2, hnl, colIdx219To220]; ext; dsimp; omega }
    rw [← Equiv.sum_comp dropEquiv, ← Equiv.sum_comp dropEquiv (fun c => vec220 c * _)] at h0_coeff
    simp only [Fintype.sum_option, dropEquiv, Equiv.coe_fn_mk, hvec_drop, zero_mul, zero_add]
      at h0_coeff
    calc (∑ c : Fin 219, ((n0Entry r.1 c.1 : ℂ) + K * (n1Entry r.1 c.1 : ℂ)) * v219 c)
        = K * (∑ x : Fin 219, v219 x * (ruppertEntry400x220 sliceBF1Fn r400 (colIdx219To220 x.1) : ℂ)) +
            ∑ x : Fin 219, v219 x * (ruppertEntry400x220 sliceBF0Fn r400 (colIdx219To220 x.1) : ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [n0Entry, n1Entry, r400]
          ring
      _ = 0 := h0_coeff
  have hv0 : v219 = 0 := ruppert_reduced_injective hK hv219_eq
  have hvec0 : ∀ c : Fin 220, vec220 c = 0 := by
    intro c
    by_cases h1 : c.1 = 107
    · rw [show c = ⟨107, by decide⟩ from Fin.ext h1]; exact hvec_drop
    · by_cases h2 : c.1 < 107
      · have h := congrFun hv0 ⟨c.1, by omega⟩
        dsimp only [v219, Pi.zero_apply] at h
        have hfin : (⟨colIdx219To220 c.1, colIdx219To220_lt c.1 (by omega)⟩ : Fin 220) = c := by
          ext; simp [colIdx219To220, h2]
        rwa [hfin] at h
      · have h := congrFun hv0 ⟨c.1 - 1, by have := c.2; omega⟩
        dsimp only [v219, Pi.zero_apply] at h
        have hfin : (⟨colIdx219To220 (c.1 - 1),
            colIdx219To220_lt (c.1 - 1) (by have := c.2; omega)⟩ : Fin 220) = c := by
          ext; dsimp [colIdx219To220]
          rw [ite_eq_right_iff.mpr fun hp => absurd hp (by omega : ¬(c.1 - 1 < 107))]
          omega
        rwa [hfin] at h
  constructor
  · rw [hG_sum]
    refine Finset.sum_eq_zero fun c _ => by rw [hvec0 c, map_zero, map_zero, zero_mul]
  · rw [hH_sum]
    refine Finset.sum_eq_zero fun c _ => by rw [hvec0 c, map_zero, map_zero, zero_mul]

/-! ### Boundary Evaluations, Primitivity, No Pure-Power, and `Irreducible (sliceBPencil K)` -/

lemma sliceBPencil_natDegree (K : ℂ) : (sliceBPencil K).natDegree = 10 := by
  have hle : (sliceBPencil K).natDegree ≤ 10 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun jb hjb => ?_
    apply Polynomial.ext; intro ia
    unfold sliceBPencil sliceBQ1 sliceBF0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      coeff_tableToBiv sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
      coeff_tableToBiv sliceBF0Fn sliceBF0Fn_eq_zero_of_ge]
    rw [sliceBF1Fn_eq_zero_of_ge (Or.inr (by omega)),
        sliceBF0Fn_eq_zero_of_ge (Or.inr (by omega))]
    simp
  have hge : 10 ≤ (sliceBPencil K).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    intro h0
    have hc8 := congrArg (fun p : Polynomial ℂ => p.coeff 8) h0
    unfold sliceBPencil sliceBQ1 sliceBF0 at hc8
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      coeff_tableToBiv sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
      coeff_tableToBiv sliceBF0Fn sliceBF0Fn_eq_zero_of_ge,
      sliceBF1Fn_v_8_10, sliceBF0Fn_v_8_10] at hc8
    norm_num at hc8
  omega

lemma sliceBPencil_ne_zero (K : ℂ) : sliceBPencil K ≠ 0 := by
  intro h0
  have := sliceBPencil_natDegree K
  rw [h0, Polynomial.natDegree_zero] at this
  omega

lemma sliceBPencil_swap_natDegree (K : ℂ) : (swapBivHom (sliceBPencil K)).natDegree = 10 := by
  have hle : (swapBivHom (sliceBPencil K)).natDegree ≤ 10 := by
    refine swap_natDegree_le_of_coeff_le fun jb => ?_
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun ia hia => ?_
    unfold sliceBPencil sliceBQ1 sliceBF0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_tableToBiv sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
      coeff_tableToBiv sliceBF0Fn sliceBF0Fn_eq_zero_of_ge]
    rw [sliceBF1Fn_eq_zero_of_ge (Or.inl (by omega)),
        sliceBF0Fn_eq_zero_of_ge (Or.inl (by omega))]
    simp
  have hge : 10 ≤ (swapBivHom (sliceBPencil K)).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    intro h0
    have hc8 := congrArg (fun p : Polynomial ℂ => p.coeff 8) h0
    rw [Polynomial.coeff_zero, coeff_swapBivHom] at hc8
    unfold sliceBPencil sliceBQ1 sliceBF0 at hc8
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_tableToBiv sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
      coeff_tableToBiv sliceBF0Fn sliceBF0Fn_eq_zero_of_ge,
      sliceBF1Fn_v_10_8, sliceBF0Fn_v_10_8] at hc8
    norm_num at hc8
  omega

lemma derivA_sliceBPencil_coeff_8_9 (K : ℂ) :
    (((derivA (sliceBPencil K)).coeff 8).coeff 9) = (-750 : ℂ) := by
  rw [coeff_derivA, Polynomial.coeff_derivative]
  unfold sliceBPencil sliceBQ1 sliceBF0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    coeff_tableToBiv sliceBF1Fn sliceBF1Fn_eq_zero_of_ge,
    coeff_tableToBiv sliceBF0Fn sliceBF0Fn_eq_zero_of_ge]
  norm_num

noncomputable def evalBiv (a0 b0 : ℂ) : BivPoly →+* ℂ :=
  (Polynomial.evalRingHom b0).comp (Polynomial.mapRingHom (Polynomial.evalRingHom a0))

lemma evalBiv_bivA (a0 b0 : ℂ) : evalBiv a0 b0 bivA = a0 := by
  simp [evalBiv, bivA]

lemma evalBiv_bivB (a0 b0 : ℂ) : evalBiv a0 b0 bivB = b0 := by
  simp [evalBiv, bivB]

lemma sliceBPencil_eval_b_one (K : ℂ) :
    (sliceBPencil K).eval 1 =
      -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4 *
        (11 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11) := by
  unfold sliceBPencil
  rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
  simp only [bivA, bivB, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  ring

lemma sliceBPencil_eval_b_neg_one (K : ℂ) :
    (sliceBPencil K).eval (-1) =
      -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4 *
        (11 * Polynomial.X ^ 2 - 10 * Polynomial.X + 11) := by
  unfold sliceBPencil
  rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
  simp only [bivA, bivB, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  ring

lemma sliceBPencil_eval_pm_one_zero (K : ℂ) :
    evalBiv 1 0 (sliceBPencil K) = -176 ∧ evalBiv (-1) 0 (sliceBPencil K) = -176 := by
  unfold sliceBPencil
  rw [sliceBQ1_factored_eq, sliceBF0_factored_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one,
    evalBiv_bivA, evalBiv_bivB]
  constructor <;> norm_num

lemma sliceBPencil_no_Ca_factor (K : ℂ) {c : Polynomial ℂ}
    (hdvd : Polynomial.C c ∣ sliceBPencil K) : IsUnit c := by
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [Polynomial.C_0, zero_dvd_iff] at hdvd
    exact sliceBPencil_ne_zero K hdvd
  by_cases hdeg : c.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hc_ne ⊢
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hc_ne (by simp [h0]))
  · exfalso
    have hdeg_ne : c.degree ≠ 0 := fun h0 =>
      hdeg (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le)
    obtain ⟨a0, ha0⟩ := IsAlgClosed.exists_root c hdeg_ne
    rcases hdvd with ⟨q, hq⟩
    have hev1 : ((sliceBPencil K).eval 1).eval a0 = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, ha0, zero_mul]
    have hevm1 : ((sliceBPencil K).eval (-1)).eval a0 = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, ha0, zero_mul]
    have hev0 : evalBiv a0 0 (sliceBPencil K) = 0 := by
      unfold evalBiv
      change ((sliceBPencil K).map (Polynomial.evalRingHom a0)).eval 0 = 0
      rw [hq, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom,
          Polynomial.IsRoot.def.mp ha0, Polynomial.C_0, zero_mul, Polynomial.eval_zero]
    rw [sliceBPencil_eval_b_one] at hev1
    rw [sliceBPencil_eval_b_neg_one] at hevm1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] at hev1 hevm1
    have hpm : a0 = 1 ∨ a0 = -1 := by
      rcases mul_eq_zero.mp hev1 with h1 | hq1
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · have hm1 : a0 - 1 = 0 :=
            eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1a).resolve_left (by norm_num))
          exact Or.inl (sub_eq_zero.mp hm1)
        · have hp1 : a0 + 1 = 0 := eq_zero_of_pow_eq_zero h1b
          exact Or.inr (eq_neg_of_add_eq_zero_left hp1)
      · rcases mul_eq_zero.mp hevm1 with h2 | hq2
        · rcases mul_eq_zero.mp h2 with h2a | h2b
          · have hm1 : a0 - 1 = 0 :=
              eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
            exact Or.inl (sub_eq_zero.mp hm1)
          · have hp1 : a0 + 1 = 0 := eq_zero_of_pow_eq_zero h2b
            exact Or.inr (eq_neg_of_add_eq_zero_left hp1)
        · have ha0_zero : a0 = 0 := by
            have : (20 : ℂ) * a0 = 0 := by linear_combination hq1 - hq2
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          rw [ha0_zero] at hq1
          norm_num at hq1
    obtain ⟨h10, hm10⟩ := sliceBPencil_eval_pm_one_zero K
    rcases hpm with rfl | rfl
    · rw [h10] at hev0; norm_num at hev0
    · rw [hm10] at hev0; norm_num at hev0

lemma sliceBPencil_not_unit_mul_pow (K : ℂ) {u p : BivPoly} (hu : IsUnit u)
    {k : ℕ} (hk : 2 ≤ k) (hfac : sliceBPencil K = u * p ^ k) : False := by
  let P1 : Polynomial ℂ := (sliceBPencil K).eval 1
  have hP1 : P1 = u.eval 1 * (p.eval 1) ^ k := by
    dsimp only [P1]; rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow]
  have hu_deg0 : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hu_C : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
  have hu0_unit : IsUnit (u.coeff 0) := by
    rcases hu with ⟨u_unit, hu_eq⟩
    have hinv : u * ↑u_unit⁻¹ = 1 := by rw [← hu_eq]; exact Units.mul_inv u_unit
    have hc0 : (Polynomial.C (u.coeff 0) * (↑u_unit⁻¹ : BivPoly)).coeff 0 = (1 : BivPoly).coeff 0 := by
      rw [← hu_C, hinv]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_zero] at hc0
    exact IsUnit.of_mul_eq_one ((↑u_unit⁻¹ : BivPoly).coeff 0) hc0
  have hu0_deg0 : (u.coeff 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu0_unit
  have huev : u.eval 1 = u.coeff 0 := by
    conv_lhs => rw [hu_C]
    exact Polynomial.eval_C
  have hdu0 : Polynomial.derivative (u.eval 1) = 0 := by
    rw [huev, Polynomial.eq_C_of_natDegree_eq_zero hu0_deg0, Polynomial.derivative_C]
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
  have hs6_sq : s6 ^ 2 = 6 := by
    dsimp only [s6]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  let a_star : ℂ := (-5 + 4 * s6 * Complex.I) / 11
  have ha_quad : 11 * a_star ^ 2 + 10 * a_star + 11 = 0 := by
    dsimp only [a_star]
    calc 11 * ((-5 + 4 * s6 * Complex.I) / 11) ^ 2 + 10 * ((-5 + 4 * s6 * Complex.I) / 11) + 11
        = (96 - 16 * s6 ^ 2 * (-Complex.I ^ 2)) / 11 := by ring
      _ = 0 := by rw [Complex.I_sq, hs6_sq]; norm_num
  have hP1_ev : P1.eval a_star = 0 := by
    dsimp only [P1]
    rw [sliceBPencil_eval_b_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, ha_quad, mul_zero]
  have hu_ev_ne : (u.eval 1).eval a_star ≠ 0 := by
    rw [huev]
    rcases hu0_unit with ⟨w, hw⟩
    intro h0
    rw [← hw] at h0
    have hmul1 : (w : Polynomial ℂ).eval a_star *
        ((w⁻¹ : (Polynomial ℂ)ˣ) : Polynomial ℂ).eval a_star = 1 := by
      rw [← Polynomial.eval_mul, Units.mul_inv, Polynomial.eval_one]
    rw [h0, zero_mul] at hmul1
    exact zero_ne_one hmul1
  have hp_ev : (p.eval 1).eval a_star = 0 := by
    rw [hP1, Polynomial.eval_mul, Polynomial.eval_pow] at hP1_ev
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hP1_ev).resolve_left hu_ev_ne)
  have hdP1_zero : (Polynomial.derivative P1).eval a_star = 0 := by
    rw [hP1, Polynomial.derivative_mul, hdu0, zero_mul, zero_add]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [Polynomial.derivative_pow (p.eval 1) (m + 2), hsub,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_pow, hp_ev, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul, mul_zero]
  have hdP1_explicit : (Polynomial.derivative P1).eval a_star ≠ 0 := by
    dsimp only [P1]
    rw [sliceBPencil_eval_b_one]
    let A_poly : Polynomial ℂ := -16 * (Polynomial.X - 1) ^ 4 * (Polynomial.X + 1) ^ 4
    let B_poly : Polynomial ℂ := 11 * Polynomial.X ^ 2 + 10 * Polynomial.X + 11
    change (Polynomial.derivative (A_poly * B_poly)).eval a_star ≠ 0
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    have hB_ev : B_poly.eval a_star = 0 := by
      dsimp only [B_poly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      exact ha_quad
    rw [hB_ev, mul_zero, zero_add]
    have hdB_ev : (Polynomial.derivative B_poly).eval a_star = 8 * s6 * Complex.I := by
      dsimp only [B_poly]
      simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.derivative_ofNat, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_zero, Nat.cast_ofNat]
      dsimp only [a_star]; ring
    have hA_ev_ne : A_poly.eval a_star ≠ 0 := by
      dsimp only [A_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ?_)) (pow_ne_zero 4 ?_)
      · intro h1
        have ha1 : a_star = 1 := sub_eq_zero.mp h1
        rw [ha1] at ha_quad; norm_num at ha_quad
      · intro h2
        have ham1 : a_star = -1 := eq_neg_of_add_eq_zero_left h2
        rw [ham1] at ha_quad; norm_num at ha_quad
    have hs6_ne : s6 ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hs6_sq; norm_num at hs6_sq
    refine mul_ne_zero hA_ev_ne ?_
    rw [hdB_ev]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs6_ne) Complex.I_ne_zero
  exact hdP1_explicit hdP1_zero

noncomputable def bivDegTot (f : BivPoly) : ℕ :=
  f.natDegree + (swapBivHom f).natDegree

lemma bivDegTot_mul {f g : BivPoly} (hf : f ≠ 0) (hg : g ≠ 0) :
    bivDegTot (f * g) = bivDegTot f + bivDegTot g := by
  unfold bivDegTot
  have hfs : swapBivHom f ≠ 0 := fun h => hf ((swapBivHom_eq_zero_iff f).mp h)
  have hgs : swapBivHom g ≠ 0 := fun h => hg ((swapBivHom_eq_zero_iff g).mp h)
  rw [Polynomial.natDegree_mul hf hg, map_mul, Polynomial.natDegree_mul hfs hgs]
  omega

lemma isUnit_iff_bivDegTot_eq_zero {f : BivPoly} (hf : f ≠ 0) :
    IsUnit f ↔ bivDegTot f = 0 := by
  constructor
  · intro hu
    have hdb : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdb
    rcases hu with ⟨u, hu_eq⟩
    have hinv : f * ↑u⁻¹ = 1 := by rw [← hu_eq]; exact Units.mul_inv u
    have hc0 : (Polynomial.C (f.coeff 0) * (↑u⁻¹ : BivPoly)).coeff 0 = (1 : BivPoly).coeff 0 := by
      rw [← hfC, hinv]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_zero] at hc0
    have hu0 : IsUnit (f.coeff 0) := IsUnit.of_mul_eq_one _ hc0
    have hda0 : (f.coeff 0).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu0
    have hswap : (swapBivHom f).natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (swap_natDegree_le_of_coeff_le fun jb => ?_)
      conv_lhs => rw [hfC]
      rw [Polynomial.coeff_C]
      split_ifs
      · omega
      · rw [Polynomial.natDegree_zero]
    unfold bivDegTot; omega
  · intro h0
    unfold bivDegTot at h0
    have hdb : f.natDegree = 0 := by omega
    have hds : (swapBivHom f).natDegree = 0 := by omega
    have hda0 : (f.coeff 0).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((coeff_natDegree_le_swap f 0).trans hds.le)
    have hfCC : f = Polynomial.C (Polynomial.C ((f.coeff 0).coeff 0)) := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdb,
                      Polynomial.eq_C_of_natDegree_eq_zero hda0]
    have hz_ne : (f.coeff 0).coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero, map_zero] at hfCC
      exact hf hfCC
    rw [hfCC]
    exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hz_ne))

/-- **Main Theorem of `Saari.EqualMassDimThree.Ruppert` (`0 sorry`):**
For every `K ∈ ℂ` with `K ≠ 0`, `sliceBPencil K` is irreducible in `Polynomial (Polynomial ℂ)`. -/
theorem irreducible_sliceBPencil (K : ℂ) (hK : K ≠ 0) :
    Irreducible (sliceBPencil K) := by
  let f := sliceBPencil K
  have hf_ne : f ≠ 0 := sliceBPencil_ne_zero K
  have hf_degB : f.natDegree = 10 := sliceBPencil_natDegree K
  have hf_degA : (swapBivHom f).natDegree = 10 := sliceBPencil_swap_natDegree K
  have hf_tot : bivDegTot f = 20 := by unfold bivDegTot; omega
  have hf_nunit : ¬IsUnit f := by
    rw [isUnit_iff_bivDegTot_eq_zero hf_ne]; omega
  by_contra hnot_irr
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nunit hf_ne
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  have hp_tot_pos : 1 ≤ bivDegTot p := by
    have hnu := hp_irr.not_isUnit
    rw [isUnit_iff_bivDegTot_eq_zero hp_ne] at hnu
    omega
  have hex_max : ∃ (k : ℕ) (h : BivPoly), 1 ≤ k ∧ f = p ^ k * h ∧ ¬(p ∣ h) := by
    have haux : ∀ (rem : ℕ) (k : ℕ) (h : BivPoly),
        1 ≤ k → f = p ^ k * h → bivDegTot h ≤ rem →
        ∃ (k' : ℕ) (h' : BivPoly), 1 ≤ k' ∧ f = p ^ k' * h' ∧ ¬(p ∣ h') := by
      intro rem
      induction rem with
      | zero =>
        intro k h hk hfh hrem
        have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hfh, h0, mul_zero])
        have hh_unit : IsUnit h :=
          (isUnit_iff_bivDegTot_eq_zero hh_ne).mpr (Nat.eq_zero_of_le_zero hrem)
        refine ⟨k, h, hk, hfh, fun hpd => hp_irr.not_isUnit (isUnit_of_dvd_unit hpd hh_unit)⟩
      | succ r ih =>
        intro k h hk hfh hrem
        by_cases hpd : p ∣ h
        · rcases hpd with ⟨h₁, rfl⟩
          have hh₁_ne : h₁ ≠ 0 := fun h0 => hf_ne (by rw [hfh, h0, mul_zero, mul_zero])
          have hdeg_split : bivDegTot (p * h₁) = bivDegTot p + bivDegTot h₁ :=
            bivDegTot_mul hp_ne hh₁_ne
          exact ih (k + 1) h₁ (by omega) (by rw [hfh, pow_succ, mul_assoc]) (by omega)
        · exact ⟨k, h, hk, hfh, hpd⟩
    rcases hp_dvd with ⟨h0, hh0⟩
    have hh0_ne : h0 ≠ 0 := fun h0_z => hf_ne (by rw [hh0, h0_z, mul_zero])
    have htot0 : bivDegTot f = bivDegTot p + bivDegTot h0 := by
      rw [hh0, bivDegTot_mul hp_ne hh0_ne]
    exact haux 20 1 h0 le_rfl (by simpa using hh0) (by omega)
  obtain ⟨k, h, hk1, hfh, hnp_h⟩ := hex_max
  let g := p ^ k
  have hg_ne : g ≠ 0 := pow_ne_zero k hp_ne
  have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hfh, h0, mul_zero])
  have hg_nunit : ¬IsUnit g := fun hu =>
    hp_irr.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p (by omega)) hu)
  have hh_nunit : ¬IsUnit h := by
    intro hu
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hassoc : Associated p f := by
        rcases hu with ⟨u_unit, rfl⟩
        exact ⟨u_unit, by simpa using hfh.symm⟩
      exact hnot_irr (hassoc.irreducible hp_irr)
    · have hk2 : 2 ≤ k := by omega
      exact sliceBPencil_not_unit_mul_pow K hu hk2 (by rw [mul_comm]; exact hfh)
  have hrel : IsRelPrime g h := by
    intro d hdg hdh
    by_contra hd_nunit
    have hd_ne : d ≠ 0 := fun h0 => hg_ne (zero_dvd_iff.mp (h0 ▸ hdg))
    obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nunit hd_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_p : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hqd hdg)
    have hassoc : Associated q p := hq_irr.associated_of_dvd hp_irr hq_p
    exact hnp_h (dvd_trans hassoc.symm.dvd (dvd_trans hqd hdh))
  let G : BivPoly := h * derivA g
  let H : BivPoly := h * derivB g
  have hrup_GH : ruppertOp f G H = 0 := by
    dsimp only [G, H]; rw [hfh]; exact ruppertOp_factor g h
  have hdegB_sum : g.natDegree + h.natDegree = 10 := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hfh, hf_degB]
  have hgs_ne : swapBivHom g ≠ 0 := fun h0 => hg_ne ((swapBivHom_eq_zero_iff g).mp h0)
  have hhs_ne : swapBivHom h ≠ 0 := fun h0 => hh_ne ((swapBivHom_eq_zero_iff h).mp h0)
  have hdegA_sum : (swapBivHom g).natDegree + (swapBivHom h).natDegree = 10 := by
    rw [← Polynomial.natDegree_mul hgs_ne hhs_ne, ← map_mul, ← hfh, hf_degA]
  have hG_degB : G.natDegree ≤ 10 := by
    by_cases hd0 : derivA g = 0
    · simp [G, hd0]
    · calc (h * derivA g).natDegree
          = h.natDegree + (derivA g).natDegree := Polynomial.natDegree_mul hh_ne hd0
        _ ≤ h.natDegree + g.natDegree := Nat.add_le_add_left (natDegree_derivA_le g) _
        _ = 10 := by omega
  have hG_degA : ∀ jb, (G.coeff jb).natDegree ≤ 9 := by
    intro jb
    refine (coeff_natDegree_le_swap G jb).trans ?_
    dsimp only [G]
    rw [map_mul, swapBivHom_derivA]
    by_cases hd0 : derivB (swapBivHom g) = 0
    · simp [hd0]
    · have hpos : 1 ≤ (swapBivHom g).natDegree := by
        by_contra h0
        have heq0 : (swapBivHom g).natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero heq0] at hd0
        exact hd0 Polynomial.derivative_C
      calc (swapBivHom h * derivB (swapBivHom g)).natDegree
          = (swapBivHom h).natDegree + (derivB (swapBivHom g)).natDegree :=
            Polynomial.natDegree_mul hhs_ne hd0
        _ ≤ (swapBivHom h).natDegree + ((swapBivHom g).natDegree - 1) :=
            Nat.add_le_add_left (Polynomial.natDegree_derivative_le (swapBivHom g)) _
        _ = 9 := by omega
  have hH_degB : H.natDegree ≤ 9 := by
    dsimp only [H]
    by_cases hd0 : derivB g = 0
    · simp [hd0]
    · have hpos : 1 ≤ g.natDegree := by
        by_contra h0
        have heq0 : g.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero heq0] at hd0
        exact hd0 Polynomial.derivative_C
      calc (h * derivB g).natDegree
          = h.natDegree + (derivB g).natDegree := Polynomial.natDegree_mul hh_ne hd0
        _ ≤ h.natDegree + (g.natDegree - 1) :=
            Nat.add_le_add_left (Polynomial.natDegree_derivative_le g) _
        _ = 9 := by omega
  have hH_degA : ∀ jb, (H.coeff jb).natDegree ≤ 10 := by
    intro jb
    refine (coeff_natDegree_le_swap H jb).trans ?_
    dsimp only [H]
    rw [map_mul]
    by_cases hd0 : swapBivHom (derivB g) = 0
    · simp [hd0]
    · have hle_g : (swapBivHom (derivB g)).natDegree ≤ (swapBivHom g).natDegree := by
        refine swap_natDegree_le_of_coeff_le fun m => ?_
        unfold derivB
        rw [Polynomial.coeff_derivative]
        have hdeg_c : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact Polynomial.natDegree_natCast (m + 1)
        exact Polynomial.natDegree_mul_le.trans (by
          rw [hdeg_c, add_zero]
          exact coeff_natDegree_le_swap g (m + 1))
      calc (swapBivHom h * swapBivHom (derivB g)).natDegree
          = (swapBivHom h).natDegree + (swapBivHom (derivB g)).natDegree :=
            Polynomial.natDegree_mul hhs_ne hd0
        _ ≤ (swapBivHom h).natDegree + (swapBivHom g).natDegree :=
            Nat.add_le_add_left hle_g _
        _ = 10 := by omega
  have hdfA_degB : (derivA f).natDegree ≤ 10 :=
    (natDegree_derivA_le f).trans hf_degB.le
  have hdfA_degA : ∀ jb, ((derivA f).coeff jb).natDegree ≤ 9 := by
    intro jb
    refine (coeff_natDegree_le_swap (derivA f) jb).trans ?_
    rw [swapBivHom_derivA]
    unfold derivB
    have := Polynomial.natDegree_derivative_le (swapBivHom f)
    omega
  have hdfB_degB : (derivB f).natDegree ≤ 9 := by
    unfold derivB
    have := Polynomial.natDegree_derivative_le f
    omega
  have hdfB_degA : ∀ jb, ((derivB f).coeff jb).natDegree ≤ 10 := by
    intro jb
    unfold derivB
    rw [Polynomial.coeff_derivative]
    have hdeg_c : ((jb : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Polynomial.natDegree_natCast (jb + 1)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [hdeg_c, add_zero]
      exact (coeff_natDegree_le_swap f (jb + 1)).trans hf_degA.le)
  let c : ℂ := ((G.coeff 8).coeff 9) / (-750 : ℂ)
  let G' : BivPoly := G - Polynomial.C (Polynomial.C c) * derivA f
  let H' : BivPoly := H - Polynomial.C (Polynomial.C c) * derivB f
  have hG'_degB : G'.natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hG_degB ((Polynomial.natDegree_C_mul_le _ _).trans hdfA_degB))
  have hG'_degA : ∀ jb, (G'.coeff jb).natDegree ≤ 9 := fun jb => by
    dsimp only [G']
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (hG_degA jb) ((Polynomial.natDegree_C_mul_le _ _).trans (hdfA_degA jb)))
  have hH'_degB : H'.natDegree ≤ 9 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le hH_degB ((Polynomial.natDegree_C_mul_le _ _).trans hdfB_degB))
  have hH'_degA : ∀ jb, (H'.coeff jb).natDegree ≤ 10 := fun jb => by
    dsimp only [H']
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (hH_degA jb) ((Polynomial.natDegree_C_mul_le _ _).trans (hdfB_degA jb)))
  have hdrop' : (G'.coeff 8).coeff 9 = 0 := by
    dsimp only [G', c]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        derivA_sliceBPencil_coeff_8_9 K]
    ring
  have hrup' : ruppertOp f G' H' = 0 := by
    dsimp only [G', H']
    rw [ruppertOp_sub_right, ruppertOp_C_C_mul_right, ruppertOp_self, mul_zero, sub_zero]
    exact hrup_GH
  obtain ⟨_, hH'0⟩ :=
    ruppertOp_sliceBPencil_trivial_of_drop_zero hK hG'_degB hG'_degA hH'_degB hH'_degA hdrop' hrup'
  have hH_eq : h * derivB g = Polynomial.C (Polynomial.C c) * derivB f :=
    sub_eq_zero.mp hH'0
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, map_zero, zero_mul] at hH_eq
    have hdBg : derivB g = 0 := (mul_eq_zero.mp hH_eq).resolve_left hh_ne
    have hg_degB0 : g.natDegree = 0 := by
      by_contra hpos
      have hne0 : (g.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      have hlc : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      obtain ⟨m, hm⟩ : ∃ m, g.natDegree = m + 1 := ⟨g.natDegree - 1, by omega⟩
      have hcoeff := congrArg (fun q : BivPoly => q.coeff m) hdBg
      unfold derivB at hcoeff
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, ← hm] at hcoeff
      have hcast_poly : ((m : Polynomial ℂ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℂ) := by
        simp
      rw [hm] at hlc hne0
      rw [hm, hcast_poly] at hcoeff
      have hc_ne : Polynomial.C ((m + 1 : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Polynomial.C_eq_zero]; exact hne0
      exact hlc ((mul_eq_zero.mp hcoeff).resolve_right hc_ne)
    have hg_C : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_degB0
    have hdvd_Cg : Polynomial.C (g.coeff 0) ∣ f := ⟨h, by rw [← hg_C]; exact hfh⟩
    rw [hg_C] at hg_nunit
    exact hg_nunit (Polynomial.isUnit_C.mpr (sliceBPencil_no_Ca_factor K hdvd_Cg))
  · have hdBf : derivB f = derivB g * h + g * derivB h := by
      rw [hfh]; unfold derivB; rw [Polynomial.derivative_mul]
    have hrel_lin :
        Polynomial.C (Polynomial.C (1 - c)) * (h * derivB g) =
          Polynomial.C (Polynomial.C c) * (g * derivB h) := by
      have h1 : h * derivB g = Polynomial.C (Polynomial.C c) * (derivB g * h + g * derivB h) := by
        rwa [hdBf] at hH_eq
      calc Polynomial.C (Polynomial.C (1 - c)) * (h * derivB g)
          = (1 - Polynomial.C (Polynomial.C c)) * (h * derivB g) := by simp
        _ = h * derivB g - Polynomial.C (Polynomial.C c) * (h * derivB g) := by ring
        _ = Polynomial.C (Polynomial.C c) * (g * derivB h) := by
              conv_lhs => enter [1]; rw [h1]
              ring
    have hdvd1 : h ∣ Polynomial.C (Polynomial.C c) * (g * derivB h) :=
      ⟨Polynomial.C (Polynomial.C (1 - c)) * derivB g, by rw [← hrel_lin]; ring⟩
    have hdvd2 : h ∣ g * derivB h := by
      rcases hdvd1 with ⟨q, hq⟩
      refine ⟨Polynomial.C (Polynomial.C c⁻¹) * q, ?_⟩
      calc g * derivB h
          = Polynomial.C (Polynomial.C (c⁻¹ * c)) * (g * derivB h) := by
              rw [inv_mul_cancel₀ hc0, map_one, map_one, one_mul]
        _ = Polynomial.C (Polynomial.C c⁻¹) * (Polynomial.C (Polynomial.C c) * (g * derivB h)) := by
              simp only [Polynomial.C_mul]; ring
        _ = h * (Polynomial.C (Polynomial.C c⁻¹) * q) := by rw [hq]; ring
    have hdvd_dh : h ∣ derivB h := hrel.symm.dvd_of_dvd_mul_left hdvd2
    have hdBh0 : derivB h = 0 := by
      by_contra hne
      have hle_deg : h.natDegree ≤ (derivB h).natDegree := Polynomial.natDegree_le_of_dvd hdvd_dh hne
      have hpos : 1 ≤ h.natDegree := by
        by_contra h0
        have heq0 : h.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero heq0] at hne
        exact hne Polynomial.derivative_C
      have hlt_deg : (derivB h).natDegree ≤ h.natDegree - 1 := Polynomial.natDegree_derivative_le h
      omega
    have hh_degB0 : h.natDegree = 0 := by
      by_contra hpos
      have hne0 : (h.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
      have hlc : h.coeff h.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
      obtain ⟨m, hm⟩ : ∃ m, h.natDegree = m + 1 := ⟨h.natDegree - 1, by omega⟩
      have hcoeff := congrArg (fun q : BivPoly => q.coeff m) hdBh0
      unfold derivB at hcoeff
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, ← hm] at hcoeff
      have hcast_poly : ((m : Polynomial ℂ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℂ) := by
        simp
      rw [hm] at hlc hne0
      rw [hm, hcast_poly] at hcoeff
      have hc_ne : Polynomial.C ((m + 1 : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Polynomial.C_eq_zero]; exact hne0
      exact hlc ((mul_eq_zero.mp hcoeff).resolve_right hc_ne)
    have hh_C : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh_degB0
    have hdvd_Ch : Polynomial.C (h.coeff 0) ∣ f := ⟨g, by rw [← hh_C, mul_comm]; exact hfh⟩
    rw [hh_C] at hh_nunit
    exact hh_nunit (Polynomial.isUnit_C.mpr (sliceBPencil_no_Ca_factor K hdvd_Ch))

end Saari.EqualMass
