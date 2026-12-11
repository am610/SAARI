import Saari.EqualMassDimOne.Infinity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d = 1 & 2`): Local Finite-Time Uniformizer Calculus, `S₄ × ℤ₂` Graph Canonicalization, & `3`-Path / `1`-True-Pair Triangle Exclusions (`0 sorry`)

Polymorphic over `{κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]` so both `no_dim_one` (`κ = ℂ`)
and `no_dim_two` (`κ = AlgebraicClosure κ_D`) reuse every local collision exclusion directly:
1. `FiniteInertialLaurentModel.chiralSwap`: `ℤ₂` chiral symmetry (`qPlusPS ↔ qMinusPS`, `L0 ↦ -L0`).
2. `FiniteInertialLaurentModel.t_L`, `m_t`, `Dt_sq_orderTop_and_coeff`,
   `exists_const_linear_approx_of_Dt_sq_ge`, `exists_const_approx_of_Dt_ge`: exact formal-Laurent
   integration and second-derivative uniformizer calculus (`0` analytic convergence assumptions).
3. `Z_sub_Z_eq_mul_r_add_sub` and `rel_inv_sqrt_taylor`: algebraic relative squared-distance
   difference and second-order reciprocal / inverse-cube Taylor bounds from `(1 + δ) * (1 + ρ)² = 1`.
4. `no_unique_maximal_vanishing_edge` and `no_canonical_adj_maximal_opposite`: potential-pole
   no-lone-maximum and opposite-type double-maximum exclusions (allowing slower vanishing edges).
5. `no_six_zeros`, `no_canonical_four_cycle`, `no_canonical_three_star`,
   `no_canonical_three_path`, and `no_canonical_one_true_pair_triangle` (`0 sorry`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Additional `Fin 64` Edge-Mask Canonicalizations (`0 sorry`) -/

private lemma code_canon_three' :
    ∀ c : Fin 64,
      maskCount (maskOfCode c) = 3 →
      ∃ σ ∈ allPerms4,
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 1 ∨ e = 3)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 3 ∨ e = 5)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 2 ∨ e = 4 ∨ e = 5)) := by
  decide

/-- Every 3-edge subset of `K₄` is `S₄`-equivalent to triangle `{0, 1, 3}`, path `{0, 3, 5}`,
or star `{2, 4, 5}` (`0 sorry`). -/
theorem exists_perm_of_maskCount_eq_three' {mask : Fin 6 → Bool} (h3 : maskCount mask = 3) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 1 ∨ e = 3)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 3 ∨ e = 5)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 2 ∨ e = 4 ∨ e = 5)) := by
  have heq : maskOfCode (codeOfMask mask) = mask := funext (maskOfCode_codeOfMask mask)
  have hc : maskCount (maskOfCode (codeOfMask mask)) = 3 := by rwa [heq]
  obtain ⟨σ, _, hσ⟩ := code_canon_three' (codeOfMask mask) hc
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

private lemma code_canon_four' :
    ∀ c : Fin 64,
      maskCount (maskOfCode c) = 4 →
      ∃ σ ∈ allPerms4,
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 5)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e ≠ 0 ∧ e ≠ 5)) := by
  decide

/-- Every 4-edge subset of `K₄` is `S₄`-equivalent to attached-triangle `{0, 1, 3, 5}`
(triangle `{0, 1, 2}` + edge `(2, 3)`) or `4`-cycle `{1, 2, 3, 4}` (`e ≠ 0 ∧ e ≠ 5`, `0 sorry`). -/
theorem exists_perm_of_maskCount_eq_four' {mask : Fin 6 → Bool} (h4 : maskCount mask = 4) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 1 ∨ e = 3 ∨ e = 5)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e ≠ 0 ∧ e ≠ 5)) := by
  have heq : maskOfCode (codeOfMask mask) = mask := funext (maskOfCode_codeOfMask mask)
  have hc : maskCount (maskOfCode (codeOfMask mask)) = 4 := by rwa [heq]
  obtain ⟨σ, _, hσ⟩ := code_canon_four' (codeOfMask mask) hc
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

private lemma code_canon_five :
    ∀ c : Fin 64,
      maskCount (maskOfCode c) = 5 →
      ∃ σ ∈ allPerms4,
        ∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e ≠ 5) := by
  decide

/-- Every 5-edge subset of `K₄` is `S₄`-equivalent to `{0, 1, 2, 3, 4}` (`e ≠ 5`, `0 sorry`). -/
theorem exists_perm_of_maskCount_eq_five {mask : Fin 6 → Bool} (h5 : maskCount mask = 5) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ e : Fin 6, permEdgeMask σ mask e = decide (e ≠ 5) := by
  have heq : maskOfCode (codeOfMask mask) = mask := funext (maskOfCode_codeOfMask mask)
  have hc : maskCount (maskOfCode (codeOfMask mask)) = 5 := by rwa [heq]
  obtain ⟨σ, _, hσ⟩ := code_canon_five (codeOfMask mask) hc
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

lemma maskCount_le_six (mask : Fin 6 → Bool) : maskCount mask ≤ 6 := by
  dsimp [maskCount]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

/-! ## 2. Relative Reciprocal & Inverse-Cube Algebraic Taylor Lemmas (`0 sorry`) -/

/-- Second-order algebraic Taylor bounds for `(1 + δ) * (1 + ρ) ^ 2 = 1` in `LaurentSeries κ`
when `1 ≤ h` and `(h : WithTop ℤ) ≤ δ.orderTop` (`1 ≤ ρ.orderTop`):
1. `(h : WithTop ℤ) ≤ ρ.orderTop`,
2. `((2 * h : ℤ) : WithTop ℤ) ≤ (ρ + C(1/2) * δ).orderTop`,
3. `((3 * h : ℤ) : WithTop ℤ) ≤ (ρ + C(1/2) * δ - C(3/8) * δ ^ 2).orderTop`,
4. `((2 * h : ℤ) : WithTop ℤ) ≤ ((1 + ρ) ^ 3 - 1 + C(3/2) * δ).orderTop`. -/
lemma rel_inv_sqrt_taylor {κ : Type*} [Field κ] [CharZero κ]
    {δ ρ : LaurentSeries κ} {h : ℤ} (hh : 1 ≤ h)
    (hδ : ((h : ℤ) : WithTop ℤ) ≤ δ.orderTop)
    (hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρ.orderTop)
    (hrel : (1 + δ) * (1 + ρ) ^ 2 = 1) :
    (((h : ℤ) : WithTop ℤ) ≤ ρ.orderTop) ∧
    (((2 * h : ℤ) : WithTop ℤ) ≤ (ρ + HahnSeries.C ((2 : κ)⁻¹) * δ).orderTop) ∧
    (((3 * h : ℤ) : WithTop ℤ) ≤
      (ρ + HahnSeries.C ((2 : κ)⁻¹) * δ -
        HahnSeries.C ((3 : κ) * ((8 : κ)⁻¹)) * δ ^ 2).orderTop) ∧
    (((2 * h : ℤ) : WithTop ℤ) ≤
      ((1 + ρ) ^ 3 - 1 + HahnSeries.C ((3 : κ) * ((2 : κ)⁻¹)) * δ).orderTop) := by
  have h1_eq : (1 : LaurentSeries κ) = HahnSeries.C (1 : κ) :=
    (map_one (HahnSeries.C : κ →+* LaurentSeries κ)).symm
  have h2_eq : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
    (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [h1_eq]; exact orderTop_C_nonneg 1
  have h2_nn : ((0 : ℤ) : WithTop ℤ) ≤ (2 : LaurentSeries κ).orderTop := by
    rw [h2_eq]; exact orderTop_C_nonneg 2
  have hρ_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρ.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρ1
  -- 1. `h ≤ ρ.orderTop`:
  have h2ρ_ord : (2 + ρ) ≠ 0 ∧ (2 + ρ).order = 0 := by
    refine order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_add_ge h2_nn hρ_nn, ?_⟩
    rw [HahnSeries.coeff_add, h2_eq, HahnSeries.C_apply, HahnSeries.coeff_single_same,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρ1), add_zero]
    norm_num
  have hρ_prod : (2 + ρ) * ρ = -δ * (1 + ρ) ^ 2 := by linear_combination hrel
  have hrhs1_ge : ((h : ℤ) : WithTop ℤ) ≤ (-δ * (1 + ρ) ^ 2).orderTop := by
    rw [neg_mul, orderTop_neg_eq, sq]
    have h1p : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρ).orderTop := orderTop_add_ge h1_nn hρ_nn
    exact (WithTop.coe_le_coe.mpr (by omega : h ≤ h + (0 + 0))).trans
      (orderTop_mul_ge hδ (orderTop_mul_ge h1p h1p))
  obtain ⟨hρ_ge, _⟩ := orderTop_and_coeff_of_mul_eq h2ρ_ord.1 h2ρ_ord.2 hrhs1_ge hρ_prod
  rw [sub_zero] at hρ_ge
  -- 2. `2 * h ≤ (ρ + C(1/2) * δ).orderTop`:
  let u : LaurentSeries κ := ρ + HahnSeries.C ((2 : κ)⁻¹) * δ
  have hc2_inv : (2 : LaurentSeries κ) * HahnSeries.C ((2 : κ)⁻¹) = 1 := by
    rw [h2_eq, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hu_eq : u = HahnSeries.C ((2 : κ)⁻¹) * (-(ρ ^ 2 + (2 : LaurentSeries κ) * δ * ρ + δ * ρ ^ 2)) := by
    dsimp only [u]
    linear_combination HahnSeries.C ((2 : κ)⁻¹) * hrel - ρ * hc2_inv
  have hρ2_ge : ((2 * h : ℤ) : WithTop ℤ) ≤ (ρ ^ 2).orderTop := by
    rw [sq, show (2 * h : ℤ) = h + h by omega]; exact orderTop_mul_ge hρ_ge hρ_ge
  have hδ2_ge : ((2 * h : ℤ) : WithTop ℤ) ≤ (δ ^ 2).orderTop := by
    rw [sq, show (2 * h : ℤ) = h + h by omega]; exact orderTop_mul_ge hδ hδ
  have hu_ge : ((2 * h : ℤ) : WithTop ℤ) ≤ u.orderTop := by
    rw [hu_eq, show (2 * h : ℤ) = 0 + 2 * h by omega]
    refine orderTop_mul_ge (orderTop_C_nonneg _) ?_
    rw [orderTop_neg_eq]
    refine orderTop_add_ge (orderTop_add_ge hρ2_ge ?_) ?_
    · exact (WithTop.coe_le_coe.mpr (by omega : 2 * h ≤ (0 + h) + h)).trans
        (orderTop_mul_ge (orderTop_mul_ge h2_nn hδ) hρ_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 2 * h ≤ h + 2 * h)).trans
        (orderTop_mul_ge hδ hρ2_ge)
  -- 3. `3 * h ≤ (u - C(3/8) * δ^2).orderTop`:
  let v : LaurentSeries κ := u - HahnSeries.C ((3 : κ) * ((8 : κ)⁻¹)) * δ ^ 2
  have hc4 : (HahnSeries.C ((4 : κ)⁻¹) : LaurentSeries κ) =
      HahnSeries.C ((2 : κ)⁻¹) * HahnSeries.C ((2 : κ)⁻¹) := by
    rw [← map_mul]; congr 1; norm_num
  have hc34 : (HahnSeries.C ((3 : κ) * ((4 : κ)⁻¹)) : LaurentSeries κ) =
      (2 : LaurentSeries κ) * HahnSeries.C ((3 : κ) * ((8 : κ)⁻¹)) := by
    rw [h2_eq, ← map_mul]; congr 1; norm_num
  have hv_eq : v = HahnSeries.C ((2 : κ)⁻¹) *
      (-(u ^ 2 + δ * u + δ * u ^ 2 - HahnSeries.C ((2 : κ)⁻¹) * (2 : LaurentSeries κ) * δ ^ 2 * u +
        HahnSeries.C ((4 : κ)⁻¹) * δ ^ 3)) := by
    have hsub_ρ : ρ = u - HahnSeries.C ((2 : κ)⁻¹) * δ := by dsimp only [u]; ring
    have hrel' := hrel
    rw [hsub_ρ] at hrel'
    dsimp only [v]
    rw [hc4]
    have h38 : (2 : LaurentSeries κ) * HahnSeries.C ((3 : κ) * ((8 : κ)⁻¹)) =
        (3 : LaurentSeries κ) * HahnSeries.C ((2 : κ)⁻¹) * HahnSeries.C ((2 : κ)⁻¹) := by
      rw [← hc34, mul_assoc, ← hc4, ← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3, ← map_mul]
    linear_combination
      HahnSeries.C ((2 : κ)⁻¹) * hrel' -
      (u - HahnSeries.C ((2 : κ)⁻¹) * δ -
        HahnSeries.C ((2 : κ)⁻¹) * δ * u -
        HahnSeries.C ((3 : κ) * ((8 : κ)⁻¹)) * δ ^ 2 +
        (2 : LaurentSeries κ) * HahnSeries.C ((2 : κ)⁻¹) ^ 2 * δ ^ 2) * hc2_inv -
      (HahnSeries.C ((2 : κ)⁻¹) * δ ^ 2) * h38
  have hu2_ge : ((4 * h : ℤ) : WithTop ℤ) ≤ (u ^ 2).orderTop := by
    rw [sq, show (4 * h : ℤ) = 2 * h + 2 * h by omega]; exact orderTop_mul_ge hu_ge hu_ge
  have hv_ge : ((3 * h : ℤ) : WithTop ℤ) ≤ v.orderTop := by
    rw [hv_eq, show (3 * h : ℤ) = 0 + 3 * h by omega]
    refine orderTop_mul_ge (orderTop_C_nonneg _) ?_
    rw [orderTop_neg_eq]
    refine orderTop_add_ge (orderTop_sub_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) ?_) ?_
    · exact (WithTop.coe_le_coe.mpr (by omega : 3 * h ≤ 4 * h)).trans hu2_ge
    · rw [show (3 * h : ℤ) = h + 2 * h by omega]; exact orderTop_mul_ge hδ hu_ge
    · exact (WithTop.coe_le_coe.mpr (by omega : 3 * h ≤ h + 4 * h)).trans
        (orderTop_mul_ge hδ hu2_ge)
    · exact (WithTop.coe_le_coe.mpr (by omega : 3 * h ≤ ((0 + 0) + 2 * h) + 2 * h)).trans
        (orderTop_mul_ge
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) h2_nn) hδ2_ge) hu_ge)
    · rw [show δ ^ 3 = δ ^ 2 * δ by ring]
      exact (WithTop.coe_le_coe.mpr (by omega : 3 * h ≤ 0 + (2 * h + h))).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hδ2_ge hδ))
  -- 4. `2 * h ≤ ((1 + ρ)^3 - 1 + C(3/2) * δ).orderTop`:
  have hc32 : (HahnSeries.C ((3 : κ) * ((2 : κ)⁻¹)) : LaurentSeries κ) =
      (3 : LaurentSeries κ) * HahnSeries.C ((2 : κ)⁻¹) := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3, ← map_mul]
  have h3_eq : (1 + ρ) ^ 3 - 1 + HahnSeries.C ((3 : κ) * ((2 : κ)⁻¹)) * δ =
      HahnSeries.C (3 : κ) * u + HahnSeries.C (3 : κ) * ρ ^ 2 + ρ ^ 3 := by
    dsimp only [u]
    rw [hc32, map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3]
    ring
  have h3_ge : ((2 * h : ℤ) : WithTop ℤ) ≤
      ((1 + ρ) ^ 3 - 1 + HahnSeries.C ((3 : κ) * ((2 : κ)⁻¹)) * δ).orderTop := by
    rw [h3_eq]
    refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
    · rw [show (2 * h : ℤ) = 0 + 2 * h by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg _) hu_ge
    · rw [show (2 * h : ℤ) = 0 + 2 * h by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg _) hρ2_ge
    · rw [show ρ ^ 3 = ρ ^ 2 * ρ by ring]
      exact (WithTop.coe_le_coe.mpr (by omega : 2 * h ≤ 2 * h + h)).trans
        (orderTop_mul_ge hρ2_ge hρ_ge)
  exact ⟨hρ_ge, hu_ge, hv_ge, h3_ge⟩

/-! ## 3. `FiniteInertialLaurentModel` Chiral Swap & Formal-Laurent Time Calculus (`0 sorry`) -/

namespace FiniteInertialLaurentModel

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- `ℤ₂` chiral-swap symmetry (`qPlusPS ↔ qMinusPS`, `L0 ↦ -L0`) preserving `U0, dt_dz, Z_PS, r, d`
(`0 sorry`). -/
noncomputable def chiralSwap (M : FiniteInertialLaurentModel κ) :
    FiniteInertialLaurentModel κ where
  U0 := M.U0
  L0 := -M.L0
  hU0_sq := M.hU0_sq
  hUL_pos := by simpa [neg_sq] using M.hUL_pos
  dt_dz := M.dt_dz
  hdt_ne := M.hdt_ne
  qPlusPS := M.qMinusPS
  qMinusPS := M.qPlusPS
  Z_PS := M.Z_PS
  r := M.r
  d := M.d
  hsum_qPlus := M.hsum_qMinus
  hsum_qMinus := M.hsum_qPlus
  hZ_PS_eq := fun e => by rw [M.hZ_PS_eq e, mul_comm]
  hZ_sum := M.hZ_sum
  hZ_gram := M.hZ_gram
  hinertia := by
    rw [← M.hinertia]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hZr_inv := M.hZr_inv
  hd_def := M.hd_def
  hr_sum := M.hr_sum
  hNewton_plus := M.hNewton_minus
  hNewton_minus := M.hNewton_plus
  hVirial := by
    dsimp only
    rw [← M.hVirial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hAngMom := by
    dsimp only
    have h := M.hAngMom
    dsimp only at h
    have hneg_sum :
        (∑ i : Fin 4,
          (HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i) *
              ((HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹ *
                derivLaurent (HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i))) -
            HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i) *
              ((HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹ *
                derivLaurent (HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i))))) =
        -(∑ i : Fin 4,
          (HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i) *
              ((HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹ *
                derivLaurent (HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i))) -
            HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i) *
              ((HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹ *
                derivLaurent (HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i))))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcast : algebraMap ℂ κ (((-M.L0 : ℝ) : ℂ)) = -algebraMap ℂ κ (M.L0 : ℂ) := by
      rw [Complex.ofReal_neg, map_neg]
    rw [hneg_sum, h, hcast, map_neg (HahnSeries.C : κ →+* LaurentSeries κ)]
    ring

@[simp] private lemma edgeOfPair_01 : edgeOfPair 0 1 = 0 := rfl
@[simp] private lemma edgeOfPair_10 : edgeOfPair 1 0 = 0 := rfl
@[simp] private lemma edgeOfPair_02 : edgeOfPair 0 2 = 1 := rfl
@[simp] private lemma edgeOfPair_20 : edgeOfPair 2 0 = 1 := rfl
@[simp] private lemma edgeOfPair_03 : edgeOfPair 0 3 = 2 := rfl
@[simp] private lemma edgeOfPair_30 : edgeOfPair 3 0 = 2 := rfl
@[simp] private lemma edgeOfPair_12 : edgeOfPair 1 2 = 3 := rfl
@[simp] private lemma edgeOfPair_21 : edgeOfPair 2 1 = 3 := rfl
@[simp] private lemma edgeOfPair_13 : edgeOfPair 1 3 = 4 := rfl
@[simp] private lemma edgeOfPair_31 : edgeOfPair 3 1 = 4 := rfl
@[simp] private lemma edgeOfPair_23 : edgeOfPair 2 3 = 5 := rfl
@[simp] private lemma edgeOfPair_32 : edgeOfPair 3 2 = 5 := rfl

@[simp] lemma chiralSwap_d (M : FiniteInertialLaurentModel κ) : M.chiralSwap.d = M.d := rfl
@[simp] lemma chiralSwap_r (M : FiniteInertialLaurentModel κ) : M.chiralSwap.r = M.r := rfl
@[simp] lemma chiralSwap_dt_dz (M : FiniteInertialLaurentModel κ) :
    M.chiralSwap.dt_dz = M.dt_dz := rfl

lemma perm_d (M : FiniteInertialLaurentModel κ) (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    (M.perm σ).d e = M.d (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)) := rfl

lemma perm_dt_dz (M : FiniteInertialLaurentModel κ) (σ : Equiv.Perm (Fin 4)) :
    (M.perm σ).dt_dz = M.dt_dz := rfl

/-- Laurent lifts of `qPlusPS, qMinusPS, Z_PS, dt_dz⁻¹`, physical-time derivative `Dt`,
formal time integral `t_L`, and integer time order `m_t ≥ 1`. -/
noncomputable def qP (M : FiniteInertialLaurentModel κ) (i : Fin 4) : LaurentSeries κ :=
  HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i)

noncomputable def qM (M : FiniteInertialLaurentModel κ) (i : Fin 4) : LaurentSeries κ :=
  HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i)

noncomputable def ZL (M : FiniteInertialLaurentModel κ) (e : Fin 6) : LaurentSeries κ :=
  HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e)

noncomputable def τ_inv (M : FiniteInertialLaurentModel κ) : LaurentSeries κ :=
  (HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹

noncomputable def Dt (M : FiniteInertialLaurentModel κ) (f : LaurentSeries κ) : LaurentSeries κ :=
  M.τ_inv * derivLaurent f

noncomputable def t_L (M : FiniteInertialLaurentModel κ) : LaurentSeries κ :=
  HahnSeries.ofPowerSeries ℤ κ (intPS M.dt_dz)

noncomputable def m_t (M : FiniteInertialLaurentModel κ) : ℤ :=
  (HahnSeries.ofPowerSeries ℤ κ M.dt_dz).order + 1

noncomputable def T_0 (M : FiniteInertialLaurentModel κ) : κ :=
  M.τ_inv.coeff (1 - M.m_t)

lemma d_ne_zero (M : FiniteInertialLaurentModel κ) (e : Fin 6) : M.d e ≠ 0 := fun h0 => by
  have h1 := M.hZr_inv e
  have hd_sq : (M.d e) ^ 2 = M.ZL e := by
    dsimp [ZL]
    calc (M.d e) ^ 2
        = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) *
            (HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) * (M.r e) ^ 2) := by
          rw [M.hd_def e]; ring
      _ = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) := by rw [h1, mul_one]
  rw [h0, zero_pow (by norm_num)] at hd_sq
  dsimp [ZL] at hd_sq
  rw [← hd_sq, zero_mul] at h1
  exact zero_ne_one h1

lemma r_ne_zero (M : FiniteInertialLaurentModel κ) (e : Fin 6) : M.r e ≠ 0 := fun h0 => by
  have h1 := M.hZr_inv e; rw [h0, zero_pow (by norm_num), mul_zero] at h1; exact zero_ne_one h1

lemma ZL_eq_d_sq (M : FiniteInertialLaurentModel κ) (e : Fin 6) : M.ZL e = (M.d e) ^ 2 := by
  dsimp [ZL]
  have h1 := M.hZr_inv e
  symm
  calc (M.d e) ^ 2
      = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) *
          (HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) * (M.r e) ^ 2) := by
        rw [M.hd_def e]; ring
    _ = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) := by rw [h1, mul_one]

lemma ZL_ne_zero (M : FiniteInertialLaurentModel κ) (e : Fin 6) : M.ZL e ≠ 0 := by
  rw [M.ZL_eq_d_sq e]; exact pow_ne_zero 2 (M.d_ne_zero e)

lemma d_mul_r (M : FiniteInertialLaurentModel κ) (e : Fin 6) : M.d e * M.r e = 1 := by
  rw [M.hd_def e, mul_assoc, ← sq, M.hZr_inv e]

lemma order_r_and_coeff (M : FiniteInertialLaurentModel κ) (e : Fin 6) :
    (M.r e).order = -(M.d e).order ∧
    (M.r e).coeff (-(M.d e).order) = ((M.d e).coeff (M.d e).order)⁻¹ := by
  have hi : M.r e = (M.d e)⁻¹ := eq_inv_of_mul_eq_one_right (M.d_mul_r e)
  rw [hi]; exact order_inv_laurent (M.d_ne_zero e)

lemma order_ZL_and_coeff (M : FiniteInertialLaurentModel κ) (e : Fin 6) :
    (M.ZL e).order = 2 * (M.d e).order ∧
    (M.ZL e).coeff (2 * (M.d e).order) = (((M.r e).coeff (-(M.d e).order))⁻¹) ^ 2 := by
  let s := (M.d e).order
  have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (M.d e).orderTop := by
    dsimp [s]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.d_ne_zero e)]
  have hrc := (M.order_r_and_coeff e).2
  have hdc : (M.d e).coeff s = ((M.r e).coeff (-s))⁻¹ := by
    dsimp [s] at hrc ⊢; rw [hrc, inv_inv]
  have hZ_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
    rw [M.ZL_eq_d_sq e, sq, show (2 * s : ℤ) = s + s by omega]
    exact orderTop_mul_ge hd_ge hd_ge
  have hZ_c : (M.ZL e).coeff (2 * s) = (((M.r e).coeff (-s))⁻¹) ^ 2 := by
    rw [M.ZL_eq_d_sq e, sq, show (2 * s : ℤ) = s + s by omega,
        coeff_mul_at_sum_orderTop hd_ge hd_ge, hdc, sq]
  have hr_c_ne : (M.r e).coeff (-s) ≠ 0 := by
    dsimp [s]; rw [← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have hZ_c_ne : (M.ZL e).coeff (2 * s) ≠ 0 := by
    rw [hZ_c]; exact pow_ne_zero 2 (inv_ne_zero hr_c_ne)
  exact ⟨(order_eq_iff_orderTop_and_coeff.mpr ⟨hZ_ge, hZ_c_ne⟩).2, hZ_c⟩

/-- Exact algebraic difference of two squared distances in terms of `r e1 ± r e2` (`0 sorry`). -/
lemma Z_sub_Z_eq_mul_r_add_sub (M : FiniteInertialLaurentModel κ) (e1 e2 : Fin 6) :
    M.ZL e1 - M.ZL e2 =
      -(M.ZL e1 * M.ZL e2) * (M.r e1 + M.r e2) * (M.r e1 - M.r e2) := by
  have h1 : M.ZL e1 * (M.r e1) ^ 2 = 1 := M.hZr_inv e1
  have h2 : M.ZL e2 * (M.r e2) ^ 2 = 1 := M.hZr_inv e2
  linear_combination (M.ZL e2) * h1 - (M.ZL e1) * h2

lemma qP_orderTop_nonneg (M : FiniteInertialLaurentModel κ) (i : Fin 4) :
    ((0 : ℤ) : WithTop ℤ) ≤ (M.qP i).orderTop :=
  (zero_le_orderTop_iff_exists_powerSeries (M.qP i)).mpr ⟨M.qPlusPS i, rfl⟩

lemma qM_orderTop_nonneg (M : FiniteInertialLaurentModel κ) (i : Fin 4) :
    ((0 : ℤ) : WithTop ℤ) ≤ (M.qM i).orderTop :=
  (zero_le_orderTop_iff_exists_powerSeries (M.qM i)).mpr ⟨M.qMinusPS i, rfl⟩

lemma ZL_eq_qP_sub_mul_qM_sub (M : FiniteInertialLaurentModel κ) (e : Fin 6) :
    M.ZL e = (M.qP (sqDistPair e).2 - M.qP (sqDistPair e).1) *
      (M.qM (sqDistPair e).2 - M.qM (sqDistPair e).1) := by
  dsimp [ZL, qP, qM]; rw [M.hZ_PS_eq e]; simp only [map_mul, map_sub]

lemma sum_qP_eq_zero (M : FiniteInertialLaurentModel κ) : (∑ i : Fin 4, M.qP i) = 0 := by
  dsimp [qP]; rw [← map_sum, M.hsum_qPlus, map_zero]

lemma sum_qM_eq_zero (M : FiniteInertialLaurentModel κ) : (∑ i : Fin 4, M.qM i) = 0 := by
  dsimp [qM]; rw [← map_sum, M.hsum_qMinus, map_zero]

lemma sum_qP_mul_qM_eq_one (M : FiniteInertialLaurentModel κ) :
    (∑ i : Fin 4, M.qP i * M.qM i) = 1 := by
  dsimp [qP, qM]
  have h : (∑ i : Fin 4,
      HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i) *
        HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i)) =
      HahnSeries.ofPowerSeries ℤ κ (∑ i : Fin 4, M.qPlusPS i * M.qMinusPS i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  rw [h, M.hinertia, map_one]

lemma sum_ZL_eq_four (M : FiniteInertialLaurentModel κ) : (∑ e : Fin 6, M.ZL e) = 4 := by
  dsimp [ZL]; rw [← map_sum, M.hZ_sum, map_ofNat]

lemma m_t_ge_one (M : FiniteInertialLaurentModel κ) : 1 ≤ M.m_t := by
  have hdt_ne_L : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
    M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  have hnn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ κ M.dt_dz).orderTop :=
    (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨M.dt_dz, rfl⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdt_ne_L, WithTop.coe_le_coe] at hnn
  dsimp [m_t]; omega

lemma τ_inv_ne_zero (M : FiniteInertialLaurentModel κ) : M.τ_inv ≠ 0 := by
  have hdt_ne_L : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
    M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  exact inv_ne_zero hdt_ne_L

lemma order_τ_inv (M : FiniteInertialLaurentModel κ) : M.τ_inv.order = 1 - M.m_t := by
  have hdt_ne_L : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
    M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  dsimp [τ_inv, m_t]
  rw [(order_inv_laurent hdt_ne_L).1]; omega

lemma T_0_ne_zero (M : FiniteInertialLaurentModel κ) : M.T_0 ≠ 0 := by
  dsimp [T_0]; rw [← M.order_τ_inv]
  exact HahnSeries.coeff_order_eq_zero.not.mpr M.τ_inv_ne_zero

lemma Dt_add (M : FiniteInertialLaurentModel κ) (f g : LaurentSeries κ) :
    M.Dt (f + g) = M.Dt f + M.Dt g := by
  dsimp [Dt]; rw [map_add, mul_add]

lemma Dt_sub (M : FiniteInertialLaurentModel κ) (f g : LaurentSeries κ) :
    M.Dt (f - g) = M.Dt f - M.Dt g := by
  dsimp [Dt]; rw [map_sub, mul_sub]

lemma Dt_neg (M : FiniteInertialLaurentModel κ) (f : LaurentSeries κ) :
    M.Dt (-f) = -M.Dt f := by
  dsimp [Dt]; rw [map_neg, mul_neg]

lemma Dt_C (M : FiniteInertialLaurentModel κ) (c : κ) :
    M.Dt (HahnSeries.C c) = 0 := by
  dsimp [Dt]; rw [derivLaurent_C, mul_zero]

lemma Dt_one (M : FiniteInertialLaurentModel κ) :
    M.Dt 1 = 0 := by
  rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C]

lemma Dt_C_mul (M : FiniteInertialLaurentModel κ) (c : κ) (f : LaurentSeries κ) :
    M.Dt (HahnSeries.C c * f) = HahnSeries.C c * M.Dt f := by
  dsimp [Dt]
  rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]
  ring

lemma Dt_mul (M : FiniteInertialLaurentModel κ) (f g : LaurentSeries κ) :
    M.Dt (f * g) = f * M.Dt g + g * M.Dt f := by
  dsimp [Dt]
  rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma Dt_t_L (M : FiniteInertialLaurentModel κ) : M.Dt M.t_L = 1 := by
  have hdt_ne_L : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
    M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  dsimp [Dt, t_L, τ_inv]
  rw [derivLaurent_ofPowerSeries, derivPS_intPS, inv_mul_cancel₀ hdt_ne_L]

lemma Dt_sq_t_L (M : FiniteInertialLaurentModel κ) : M.Dt (M.Dt M.t_L) = 0 := by
  rw [M.Dt_t_L, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C]

/-- First-derivative leading-term formula for `M.Dt f` (`0 sorry`). -/
lemma Dt_orderTop_and_coeff (M : FiniteInertialLaurentModel κ) {f : LaurentSeries κ} {a : ℤ}
    (hf : ((a : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    (((a - M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt f).orderTop) ∧
    (M.Dt f).coeff (a - M.m_t) = M.T_0 * ((a : ℤ) : κ) * f.coeff a := by
  have hcov : M.Dt f = covDeriv M.τ_inv 0 f := by dsimp [Dt, covDeriv]; simp
  have hα0 : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : LaurentSeries κ) * M.τ_inv⁻¹).orderTop := by simp
  have hcα0 : ((0 : LaurentSeries κ) * M.τ_inv⁻¹).coeff (-1) = 0 := by simp
  obtain ⟨hge, hc⟩ := coeff_covDeriv_of_ge_neg_one M.τ_inv_ne_zero hα0 hf
  rw [← hcov, M.order_τ_inv, show a + (1 - M.m_t) - 1 = a - M.m_t by omega] at hge
  rw [← hcov, hcα0, add_zero] at hc
  dsimp only [T_0]
  rw [← M.order_τ_inv]
  have hidx : a + M.τ_inv.order - 1 = a - M.m_t := by rw [M.order_τ_inv]; omega
  rw [hidx] at hc
  exact ⟨hge, hc⟩

/-- Second-derivative leading-term formula for `M.Dt (M.Dt f)` (`0 sorry`). -/
lemma Dt_sq_orderTop_and_coeff (M : FiniteInertialLaurentModel κ) {f : LaurentSeries κ} {a : ℤ}
    (hf : ((a : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    (((a - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) ∧
    (M.Dt (M.Dt f)).coeff (a - 2 * M.m_t) =
      M.T_0 ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ)) * f.coeff a := by
  have hcov : ∀ g : LaurentSeries κ,
      M.Dt (M.Dt g) = covDeriv M.τ_inv 0 (covDeriv M.τ_inv 0 g) := by
    intro g; dsimp [Dt, covDeriv]; simp
  have hα0 : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : LaurentSeries κ) * M.τ_inv⁻¹).orderTop := by simp
  have hcα0 : ((0 : LaurentSeries κ) * M.τ_inv⁻¹).coeff (-1) = 0 := by simp
  obtain ⟨hge, hc⟩ := coeff_covDeriv_sq_of_ge_neg_one M.τ_inv_ne_zero hα0 hf
  have hidx : a + 2 * M.τ_inv.order - 2 = a - 2 * M.m_t := by rw [M.order_τ_inv]; omega
  have hidx1 : a + M.τ_inv.order - 1 = a - M.m_t := by rw [M.order_τ_inv]; omega
  rw [← hcov f, hidx] at hge
  rw [← hcov f, hcα0, add_zero, add_zero, hidx, hidx1] at hc
  dsimp only [T_0]
  rw [← M.order_τ_inv]
  exact ⟨hge, hc⟩

lemma order_t_L (M : FiniteInertialLaurentModel κ) :
    M.t_L ≠ 0 ∧ M.t_L.order = M.m_t ∧
    M.T_0 * ((M.m_t : ℤ) : κ) * M.t_L.coeff M.m_t = 1 := by
  have ht_ne : M.t_L ≠ 0 := fun h0 => by
    have h1 := M.Dt_t_L; rw [h0, ← map_zero (HahnSeries.C : κ →+* LaurentSeries κ), M.Dt_C] at h1
    exact zero_ne_one h1
  have ht_nn : ((0 : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop :=
    (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨intPS M.dt_dz, rfl⟩
  have ht_c0 : M.t_L.coeff 0 = 0 := by
    dsimp [t_L]
    change (HahnSeries.ofPowerSeries ℤ κ (intPS M.dt_dz)).coeff (0 : ℕ) = 0
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_intPS]
  have ht_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop :=
    succ_le_orderTop_of_coeff_eq_zero ht_nn ht_c0
  let a := M.t_L.order
  have ha_pos : 1 ≤ a := by
    dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne, WithTop.coe_le_coe] at ht_ge1
  have ht_a : ((a : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop := by
    dsimp [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne]
  obtain ⟨hge, hc⟩ := M.Dt_orderTop_and_coeff ht_a
  have hca_ne : M.t_L.coeff a ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
  have hDt_c_ne : (M.Dt M.t_L).coeff (a - M.m_t) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero M.T_0_ne_zero (Int.cast_ne_zero.mpr (by omega))) hca_ne
  have ha_eq : a = M.m_t := by
    rw [M.Dt_t_L] at hDt_c_ne
    by_contra hne
    apply hDt_c_ne
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne (by omega)]
  rw [ha_eq, sub_self, M.Dt_t_L, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
      HahnSeries.coeff_single_same] at hc
  exact ⟨ht_ne, ha_eq, hc.symm⟩

/-- Every holomorphic series `f` (`0 ≤ f.orderTop`) satisfies `1 - 2 * m_t ≤ (Dt (Dt f)).orderTop`
(no pole of physical-time exponent `≤ -2`, `0 sorry`). -/
lemma orderTop_Dt_sq_of_nonneg (M : FiniteInertialLaurentModel κ) {f : LaurentSeries κ}
    (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    (((1 - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) := by
  obtain ⟨hge, hc0⟩ := M.Dt_sq_orderTop_and_coeff hf
  rw [zero_sub] at hge hc0
  rw [Int.cast_zero, mul_zero, zero_mul, zero_mul] at hc0
  have h1 := succ_le_orderTop_of_coeff_eq_zero hge hc0
  rwa [show (-(2 * M.m_t) + 1 : ℤ) = 1 - 2 * M.m_t by omega] at h1

/-- First-order formal Laurent integration: if `0 ≤ f.orderTop` and `N - m_t ≤ (Dt f).orderTop`,
then `N ≤ (f - C(f.coeff 0)).orderTop` (`0 sorry`). -/
lemma orderTop_sub_const_of_Dt_ge (M : FiniteInertialLaurentModel κ) {f : LaurentSeries κ}
    {N : ℤ} (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hDt : ((N - M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt f).orderTop) :
    ((N : ℤ) : WithTop ℤ) ≤ (f - HahnSeries.C (f.coeff 0)).orderTop := by
  let g := f - HahnSeries.C (f.coeff 0)
  have hg1 : ((1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge hf (orderTop_C_nonneg _)) ?_
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  have hDt_g : M.Dt g = M.Dt f := by dsimp only [g]; rw [M.Dt_sub, M.Dt_C, sub_zero]
  by_contra hlt
  push Not at hlt
  change g.orderTop < ((N : ℤ) : WithTop ℤ) at hlt
  have hg_ne : g ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.orderTop_zero] at hlt; exact not_le_of_gt hlt le_top
  let a := g.order
  have ha1 : 1 ≤ a := by
    dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.coe_le_coe] at hg1
  have ha_lt : a < N := by
    dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.coe_lt_coe] at hlt
  have hg_a : ((a : ℤ) : WithTop ℤ) ≤ g.orderTop := by
    dsimp [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne]
  obtain ⟨_, hc⟩ := M.Dt_orderTop_and_coeff hg_a
  rw [hDt_g] at hc
  have hc0 : (M.Dt f).coeff (a - M.m_t) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : a - M.m_t < N - M.m_t)).trans_le hDt)
  rw [hc0] at hc
  have hga_ne : g.coeff a ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hg_ne
  exact mul_ne_zero (mul_ne_zero M.T_0_ne_zero (Int.cast_ne_zero.mpr (by omega))) hga_ne hc.symm

/-- Second-order formal Laurent integration: if `0 ≤ f.orderTop` and
`N - 2 * m_t ≤ (Dt (Dt f)).orderTop`, then:
1. `min N m_t ≤ (f - C(f.coeff 0)).orderTop`, and
2. setting `α := (f - C(f.coeff 0)).coeff m_t * (t_L.coeff m_t)⁻¹`,
   `N ≤ (f - C(f.coeff 0) - C(α) * t_L).orderTop` (`0 sorry`). -/
lemma orderTop_sub_const_linear_of_Dt_sq_ge (M : FiniteInertialLaurentModel κ)
    {f : LaurentSeries κ} {N : ℤ}
    (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hDt2 : ((N - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) :
    (((min N M.m_t : ℤ) : WithTop ℤ) ≤ (f - HahnSeries.C (f.coeff 0)).orderTop) ∧
    (let f0 := f - HahnSeries.C (f.coeff 0)
     let α := f0.coeff M.m_t * (M.t_L.coeff M.m_t)⁻¹
     ((N : ℤ) : WithTop ℤ) ≤ (f0 - HahnSeries.C α * M.t_L).orderTop) := by
  let f0 := f - HahnSeries.C (f.coeff 0)
  have hf0_1 : ((1 : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge hf (orderTop_C_nonneg _)) ?_
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  have hDt2_f0 : M.Dt (M.Dt f0) = M.Dt (M.Dt f) := by
    dsimp only [f0]; rw [M.Dt_sub, M.Dt_C, sub_zero]
  have hpart1 : ((min N M.m_t : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
    by_contra hlt
    push Not at hlt
    change f0.orderTop < ((min N M.m_t : ℤ) : WithTop ℤ) at hlt
    have hf0_ne : f0 ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.orderTop_zero] at hlt; exact not_le_of_gt hlt le_top
    let a := f0.order
    have ha1 : 1 ≤ a := by
      dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hf0_ne, WithTop.coe_le_coe] at hf0_1
    have ha_lt : a < min N M.m_t := by
      dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hf0_ne, WithTop.coe_lt_coe] at hlt
    have hf0_a : ((a : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
      dsimp [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf0_ne]
    obtain ⟨_, hc⟩ := M.Dt_sq_orderTop_and_coeff hf0_a
    rw [hDt2_f0] at hc
    have hc0 : (M.Dt (M.Dt f)).coeff (a - 2 * M.m_t) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by have := lt_of_lt_of_le ha_lt (min_le_left _ _); omega)).trans_le
          hDt2)
    rw [hc0] at hc
    have hca_ne : f0.coeff a ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf0_ne
    have ham_ne : a - M.m_t ≠ 0 := by have := lt_of_lt_of_le ha_lt (min_le_right _ _); omega
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
        (Int.cast_ne_zero.mpr ham_ne)) hca_ne hc.symm
  refine ⟨hpart1, ?_⟩
  dsimp only
  let α : κ := f0.coeff M.m_t * (M.t_L.coeff M.m_t)⁻¹
  let g : LaurentSeries κ := f0 - HahnSeries.C α * M.t_L
  obtain ⟨ht_ne, ht_ord, _⟩ := M.order_t_L
  have ht_ge : ((M.m_t : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne, ht_ord]
  have ht_c_ne : M.t_L.coeff M.m_t ≠ 0 := by
    rw [← ht_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
  by_cases hNm : N ≤ M.m_t
  · have hmin : min N M.m_t = N := min_eq_left hNm
    rw [hmin] at hpart1
    refine orderTop_sub_ge hpart1 ?_
    exact (WithTop.coe_le_coe.mpr (by omega : N ≤ 0 + M.m_t)).trans
      (orderTop_mul_ge (orderTop_C_nonneg α) ht_ge)
  · have hmt_lt : M.m_t < N := not_le.mp hNm
    have hmin : min N M.m_t = M.m_t := min_eq_right hmt_lt.le
    rw [hmin] at hpart1
    have hg_ge_m1 : ((M.m_t + 1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge hpart1
          (by rw [show (M.m_t : ℤ) = 0 + M.m_t by omega]
              exact orderTop_mul_ge (orderTop_C_nonneg α) ht_ge)) ?_
      dsimp only [g, α]
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          mul_assoc, inv_mul_cancel₀ ht_c_ne, mul_one, sub_self]
    have hDt2_g : M.Dt (M.Dt g) = M.Dt (M.Dt f) := by
      dsimp only [g]
      rw [M.Dt_sub, M.Dt_sub, M.Dt_C_mul, M.Dt_C_mul, M.Dt_sq_t_L, mul_zero, sub_zero, hDt2_f0]
    by_contra hlt
    push Not at hlt
    change g.orderTop < ((N : ℤ) : WithTop ℤ) at hlt
    have hg_ne : g ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.orderTop_zero] at hlt; exact not_le_of_gt hlt le_top
    let b := g.order
    have hb_gt : M.m_t + 1 ≤ b := by
      dsimp [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.coe_le_coe] at hg_ge_m1
    have hb_lt : b < N := by
      dsimp [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.coe_lt_coe] at hlt
    have hg_b : ((b : ℤ) : WithTop ℤ) ≤ g.orderTop := by
      dsimp [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne]
    obtain ⟨_, hc⟩ := M.Dt_sq_orderTop_and_coeff hg_b
    rw [hDt2_g] at hc
    have hc0 : (M.Dt (M.Dt f)).coeff (b - 2 * M.m_t) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : b - 2 * M.m_t < N - 2 * M.m_t)).trans_le hDt2)
    rw [hc0] at hc
    have hcb_ne : g.coeff b ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hg_ne
    have hmt1 := M.m_t_ge_one
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
        (Int.cast_ne_zero.mpr (by omega))) hcb_ne hc.symm

/-- Corollary: if `f` has exact order `m_t` (`((m_t : ℤ) : WithTop ℤ) ≤ f.orderTop`), then
`((1 - m_t : ℤ) : WithTop ℤ) ≤ (Dt (Dt f)).orderTop` (a linear-in-`t` leading term produces
no second derivative at or below `-m_t`, `0 sorry`). -/
lemma orderTop_Dt_sq_of_ge_m_t (M : FiniteInertialLaurentModel κ) {f : LaurentSeries κ}
    (hf : ((M.m_t : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    (((1 - M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) := by
  obtain ⟨ht_ne, ht_ord, _⟩ := M.order_t_L
  have ht_ge : ((M.m_t : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne, ht_ord]
  have ht_c_ne : M.t_L.coeff M.m_t ≠ 0 := by
    rw [← ht_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
  let α : κ := f.coeff M.m_t * (M.t_L.coeff M.m_t)⁻¹
  let g : LaurentSeries κ := f - HahnSeries.C α * M.t_L
  have hg_ge : ((M.m_t + 1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge hf
        (by rw [show (M.m_t : ℤ) = 0 + M.m_t by omega]
            exact orderTop_mul_ge (orderTop_C_nonneg α) ht_ge)) ?_
    dsimp only [g, α]
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        mul_assoc, inv_mul_cancel₀ ht_c_ne, mul_one, sub_self]
  have hDt2_eq : M.Dt (M.Dt f) = M.Dt (M.Dt g) := by
    dsimp only [g]
    rw [M.Dt_sub, M.Dt_sub, M.Dt_C_mul, M.Dt_C_mul, M.Dt_sq_t_L, mul_zero, sub_zero]
  rw [hDt2_eq, show (1 - M.m_t : ℤ) = (M.m_t + 1) - 2 * M.m_t by omega]
  exact (M.Dt_sq_orderTop_and_coeff hg_ge).1

/-! ## 4. Potential-Pole No-Lone-Maximum & Generalized Opposite-Type Double-Maximum (`0 sorry`) -/

/-- No single edge `e0` can achieve a strictly larger positive distance order `s ≥ 1` than all
other 5 edges (`0 sorry`). -/
lemma no_unique_maximal_vanishing_edge (M : FiniteInertialLaurentModel κ)
    {e0 : Fin 6} {s : ℤ} (hs : 1 ≤ s)
    (he0 : (M.d e0).order = s)
    (hother : ∀ e : Fin 6, e ≠ e0 → (M.d e).order < s) : False := by
  have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
  have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  rw [hrhs, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0), HahnSeries.coeff_add] at hc
  have herase0 : (∑ e ∈ Finset.univ.erase e0, M.r e).coeff (-s) = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 1 - s)).trans_le ?_)
    refine orderTop_sum_ge _ _ (1 - s) fun e he => ?_
    have hlt := hother e (Finset.ne_of_mem_erase he)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
        (M.order_r_and_coeff e).1, WithTop.coe_le_coe]
    omega
  rw [herase0, add_zero] at hc
  have he0_ne : (M.r e0).coeff (-s) ≠ 0 := by
    rw [← he0, ← (M.order_r_and_coeff e0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e0)
  exact he0_ne hc

set_option maxHeartbeats 400000 in
/-- **Generalized Opposite-Type Adjacent Double-Maximum Exclusion (`saari_equal_mass.tex:3424–3426`, `0 sorry`):**
Edges `0 = (0, 1)` and `1 = (0, 2)` cannot be the sole maximal vanishing edges of order `s ≥ 1`
(`∀ e ∈ {2, 3, 4, 5}, (d e).order < s`) when their nonvanishing circular components have opposite
types (`(qP 1 - qP 0).coeff 0 ≠ 0 ∧ (qM 2 - qM 0).coeff 0 ≠ 0` or vice versa). -/
lemma no_canonical_adj_maximal_opposite (M : FiniteInertialLaurentModel κ)
    {s : ℤ} (hs : 1 ≤ s)
    (hd0 : (M.d 0).order = s) (hd1 : (M.d 1).order = s)
    (hother : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (M.d e).order < s)
    (hopp :
      ((M.qP 1 - M.qP 0).coeff 0 ≠ 0 ∧ (M.qM 2 - M.qM 0).coeff 0 ≠ 0) ∨
      ((M.qM 1 - M.qM 0).coeff 0 ≠ 0 ∧ (M.qP 2 - M.qP 0).coeff 0 ≠ 0)) :
    False := by
  have hr_ge_other : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
      ((1 - s : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    intro e he
    have hlt := hother e he
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
        (M.order_r_and_coeff e).1, WithTop.coe_le_coe]
    omega
  have h_r01_sum : (M.r 0).coeff (-s) + (M.r 1).coeff (-s) = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)), (M.r e).coeff (-s) = 0 := fun e he =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -s < 1 - s)).trans_le (hr_ge_other e he))
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 2 (by decide), ho 3 (by decide), ho 4 (by decide),
      ho 5 (by decide), add_zero, hrhs] at hc
    exact hc
  let u01 : κ := (M.r 0).coeff (-s)
  let u02 : κ := (M.r 1).coeff (-s)
  have hu01_ne : u01 ≠ 0 := by
    dsimp [u01]; rw [← hd0, ← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hu02_eq : u02 = -u01 := by dsimp [u01, u02] at h_r01_sum ⊢; linear_combination h_r01_sum
  have hZL0_ord := M.order_ZL_and_coeff 0
  have hZL1_ord := M.order_ZL_and_coeff 1
  rw [hd0] at hZL0_ord
  rw [hd1] at hZL1_ord
  have hZL0_c : (M.ZL 0).coeff (2 * s) = (u01⁻¹) ^ 2 := hZL0_ord.2
  have hZL1_c : (M.ZL 1).coeff (2 * s) = (u01⁻¹) ^ 2 := by
    rw [hZL1_ord.2]
    change (u02⁻¹) ^ 2 = (u01⁻¹) ^ 2
    rw [hu02_eq, ← neg_one_mul u01, mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul]
    ring
  have hZL0_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ (M.ZL 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0), hZL0_ord.1]
  have hZL1_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ (M.ZL 1).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 1), hZL1_ord.1]
  have hr0_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 0), (M.order_r_and_coeff 0).1, hd0]
  have hr1_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 1).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 1), (M.order_r_and_coeff 1).1, hd1]
  have hr0_3 : (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3).orderTop) ∧
      ((M.r 0) ^ 3).coeff (-3 * s) = u01 ^ 3 := by
    have h2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 2).orderTop := by
      rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr0_ge hr0_ge
    have h2c : ((M.r 0) ^ 2).coeff (-2 * s) = u01 ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hr0_ge hr0_ge
      rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r 0) ^ 3 = (M.r 0) ^ 2 * M.r 0 by ring,
          show (-3 * s : ℤ) = -2 * s + -s by omega]
      exact orderTop_mul_ge h2 hr0_ge
    · have hcm := coeff_mul_at_sum_orderTop h2 hr0_ge
      rw [show (M.r 0) ^ 2 * M.r 0 = (M.r 0) ^ 3 by ring,
          show (-2 * s + -s : ℤ) = -3 * s by omega, h2c] at hcm
      rw [hcm]; ring
  have hr1_3 : (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
      ((M.r 1) ^ 3).coeff (-3 * s) = -u01 ^ 3 := by
    have h2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 2).orderTop := by
      rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr1_ge hr1_ge
    have h2c : ((M.r 1) ^ 2).coeff (-2 * s) = u02 ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hr1_ge hr1_ge
      rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r 1) ^ 3 = (M.r 1) ^ 2 * M.r 1 by ring,
          show (-3 * s : ℤ) = -2 * s + -s by omega]
      exact orderTop_mul_ge h2 hr1_ge
    · have hcm := coeff_mul_at_sum_orderTop h2 hr1_ge
      rw [show (M.r 1) ^ 2 * M.r 1 = (M.r 1) ^ 3 by ring,
          show (-2 * s + -s : ℤ) = -3 * s by omega, h2c] at hcm
      rw [hcm]; dsimp [u02] at hu02_eq ⊢; rw [hu02_eq]; ring
  have hkill : ∀ (w1_nz w1_z w2_z w2_nz B1 B2 : LaurentSeries κ),
      ((0 : ℤ) : WithTop ℤ) ≤ w1_nz.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ w2_nz.orderTop →
      w1_nz.coeff 0 ≠ 0 →
      w2_nz.coeff 0 ≠ 0 →
      w1_nz * w1_z = M.ZL 0 →
      w2_nz * w2_z = M.ZL 1 →
      ((3 - 3 * s : ℤ) : WithTop ℤ) ≤ B1.orderTop →
      ((3 - 3 * s : ℤ) : WithTop ℤ) ≤ B2.orderTop →
      M.Dt (M.Dt w1_z) = -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 →
      M.Dt (M.Dt w2_z) = -2 * (M.r 1) ^ 3 * w2_z - (M.r 0) ^ 3 * w1_nz + B2 →
      False := by
    intro w1_nz w1_z w2_z w2_nz B1 B2 hw1_nn hw2_nn hA0 hB0 hp1 hp2 hB1 hB2 heq1 heq2
    obtain ⟨hw1_ne, hw1_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hw1_nn, hA0⟩
    obtain ⟨hw2_ne, hw2_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hw2_nn, hB0⟩
    obtain ⟨hw1z_ge, hw1z_c⟩ := orderTop_and_coeff_of_mul_eq hw1_ne hw1_ord0 hZL0_ge hp1
    obtain ⟨hw2z_ge, hw2z_c⟩ := orderTop_and_coeff_of_mul_eq hw2_ne hw2_ord0 hZL1_ge hp2
    rw [sub_zero] at hw1z_ge hw1z_c hw2z_ge hw2z_c
    have hZ0_ne : (M.ZL 0).coeff (2 * s) ≠ 0 := by
      rw [hZL0_c]; exact pow_ne_zero 2 (inv_ne_zero hu01_ne)
    have hcu_ne : w1_z.coeff (2 * s) ≠ 0 := by
      rw [hw1z_c]; exact mul_ne_zero hZ0_ne (inv_ne_zero hA0)
    have h2c : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
      rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
          map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
    have hrem1_ge : ((1 - 3 * s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * w1_z + B1).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ 3 - 3 * s)).trans hB1)
      rw [h2c]
      exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg (-2 : κ)) hr0_3.1) hw1z_ge)
    have hdom1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * w2_nz).orderTop := by
      rw [neg_mul ((M.r 1) ^ 3) w2_nz, orderTop_neg_eq]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -3 * s + 0)).trans
        (orderTop_mul_ge hr1_3.1 hw2_nn)
    have hdom1_c : (-(M.r 1) ^ 3 * w2_nz).coeff (-3 * s) = u01 ^ 3 * w2_nz.coeff 0 := by
      have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hw2_nn
      rw [add_zero, hr1_3.2] at hcm
      rw [neg_mul, HahnSeries.coeff_neg, hcm]; ring
    have hrhs1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt w1_z)).orderTop := by
      rw [heq1, show -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 =
          -(M.r 1) ^ 3 * w2_nz + (-2 * (M.r 0) ^ 3 * w1_z + B1) by ring]
      exact orderTop_add_ge hdom1_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ 1 - 3 * s)).trans hrem1_ge)
    have hrhs1_c : (M.Dt (M.Dt w1_z)).coeff (-3 * s) = u01 ^ 3 * w2_nz.coeff 0 := by
      rw [heq1, show -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 =
          -(M.r 1) ^ 3 * w2_nz + (-2 * (M.r 0) ^ 3 * w1_z + B1) by ring,
          HahnSeries.coeff_add, hdom1_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 1 - 3 * s)).trans_le hrem1_ge), add_zero]
    have hrem2_ge : ((1 - 3 * s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 1) ^ 3 * w2_z + B2).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ 3 - 3 * s)).trans hB2)
      rw [h2c]
      exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg (-2 : κ)) hr1_3.1) hw2z_ge)
    have hdom2_c : (-(M.r 0) ^ 3 * w1_nz).coeff (-3 * s) = -u01 ^ 3 * w1_nz.coeff 0 := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 hw1_nn
      rw [add_zero, hr0_3.2] at hcm
      rw [neg_mul, HahnSeries.coeff_neg, hcm]; ring
    have hrhs2_c : (M.Dt (M.Dt w2_z)).coeff (-3 * s) = -u01 ^ 3 * w1_nz.coeff 0 := by
      rw [heq2, show -2 * (M.r 1) ^ 3 * w2_z - (M.r 0) ^ 3 * w1_nz + B2 =
          -(M.r 0) ^ 3 * w1_nz + (-2 * (M.r 1) ^ 3 * w2_z + B2) by ring,
          HahnSeries.coeff_add, hdom2_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 1 - 3 * s)).trans_le hrem2_ge), add_zero]
    obtain ⟨hlhs1_ge, hlhs1_c⟩ := M.Dt_sq_orderTop_and_coeff hw1z_ge
    obtain ⟨_, hlhs2_c⟩ := M.Dt_sq_orderTop_and_coeff hw2z_ge
    have h2s_ne_mt : 2 * s ≠ M.m_t := by
      intro hmt
      have hge := M.orderTop_Dt_sq_of_ge_m_t (by rwa [← hmt] : ((M.m_t : ℤ) : WithTop ℤ) ≤ w1_z.orderTop)
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 1 - M.m_t)).trans_le hge)
      rw [hrhs1_c] at hc0
      exact mul_ne_zero (pow_ne_zero 3 hu01_ne) hB0 hc0
    have hk_le : 2 * s - 2 * M.m_t ≤ -3 * s := by
      have hdom_ne : (M.Dt (M.Dt w1_z)).coeff (-3 * s) ≠ 0 := by
        rw [hrhs1_c]; exact mul_ne_zero (pow_ne_zero 3 hu01_ne) hB0
      obtain ⟨_, hord_eq⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hrhs1_ge, hdom_ne⟩
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero
            (HahnSeries.ne_zero_of_coeff_ne_zero hdom_ne), hord_eq, WithTop.coe_le_coe] at hlhs1_ge
      exact hlhs1_ge
    have hk_eq : 2 * s - 2 * M.m_t = -3 * s := by
      by_contra hne
      have hlt : 2 * s - 2 * M.m_t < -3 * s := lt_of_le_of_ne hk_le hne
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlt).trans_le hrhs1_ge)
      rw [hlhs1_c] at hc0
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))) hcu_ne hc0
    rw [hk_eq, hrhs1_c] at hlhs1_c
    rw [hk_eq, hrhs2_c] at hlhs2_c
    have hprod1 : w1_nz.coeff 0 * w1_z.coeff (2 * s) = (u01⁻¹) ^ 2 := by
      rw [hw1z_c, hZL0_c, mul_comm, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
    have hprod2 : w2_nz.coeff 0 * w2_z.coeff (2 * s) = (u01⁻¹) ^ 2 := by
      rw [hw2z_c, hZL1_c, mul_comm, mul_assoc, inv_mul_cancel₀ hB0, mul_one]
    let M0 : κ := M.T_0 ^ 2 * (((2 * s : ℤ) : κ)) * (((2 * s - M.m_t : ℤ) : κ))
    change u01 ^ 3 * w2_nz.coeff 0 = M0 * w1_z.coeff (2 * s) at hlhs1_c
    change -u01 ^ 3 * w1_nz.coeff 0 = M0 * w2_z.coeff (2 * s) at hlhs2_c
    have h2zero : (2 : κ) * u01 ^ 3 * w1_nz.coeff 0 * w2_nz.coeff 0 = 0 := by
      linear_combination
        w1_nz.coeff 0 * hlhs1_c - w2_nz.coeff 0 * hlhs2_c + M0 * hprod1 - M0 * hprod2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : κ) ≠ 0)
      (pow_ne_zero 3 hu01_ne)) hA0) hB0 h2zero
  have hB_bound : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q k).orderTop) →
      ((3 - 3 * s : ℤ) : WithTop ℤ) ≤
        ((M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
          (M.r 2) ^ 3 * (q 3 - q 0)).orderTop ∧
      ((3 - 3 * s : ℤ) : WithTop ℤ) ≤
        ((M.r 3) ^ 3 * (q 1 - q 2) + (M.r 5) ^ 3 * (q 3 - q 2) -
          (M.r 2) ^ 3 * (q 3 - q 0)).orderTop := by
    intro q hq
    have hr3_ge : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((3 - 3 * s : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := fun e he => by
      have h1 := hr_ge_other e he
      have h2 : ((2 - 2 * s : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
        rw [sq, show (2 - 2 * s : ℤ) = (1 - s) + (1 - s) by omega]; exact orderTop_mul_ge h1 h1
      rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (3 - 3 * s : ℤ) = (2 - 2 * s) + (1 - s) by omega]
      exact orderTop_mul_ge h2 h1
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 3, 4, 5} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((3 - 3 * s : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (3 - 3 * s : ℤ) = (3 - 3 * s) + 0 by omega]
      exact orderTop_mul_ge (hr3_ge e he) (orderTop_sub_ge (hq a) (hq b))
    exact ⟨orderTop_sub_ge
        (orderTop_add_ge (hterm 3 (by decide) 2 1) (hterm 4 (by decide) 3 1))
        (hterm 2 (by decide) 3 0),
      orderTop_sub_ge
        (orderTop_add_ge (hterm 3 (by decide) 1 2) (hterm 5 (by decide) 3 2))
        (hterm 2 (by decide) 3 0)⟩
  have hNewt_diff : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      M.Dt (M.Dt (q 1 - q 0)) =
        -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
          ((M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
            (M.r 2) ^ 3 * (q 3 - q 0)) ∧
      M.Dt (M.Dt (q 2 - q 0)) =
        -2 * (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 0) ^ 3 * (q 1 - q 0) +
          ((M.r 3) ^ 3 * (q 1 - q 2) + (M.r 5) ^ 3 * (q 3 - q 2) -
            (M.r 2) ^ 3 * (q 3 - q 0)) := by
    intro q hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_23] at h0 h1 h2
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    constructor
    · rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring
    · rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring
  obtain ⟨hNP1, hNP2⟩ := hNewt_diff M.qP M.hNewton_plus
  obtain ⟨hNM1, hNM2⟩ := hNewt_diff M.qM M.hNewton_minus
  obtain ⟨hBP1, hBP2⟩ := hB_bound M.qP M.qP_orderTop_nonneg
  obtain ⟨hBM1, hBM2⟩ := hB_bound M.qM M.qM_orderTop_nonneg
  have hu_prod : (M.qP 1 - M.qP 0) * (M.qM 1 - M.qM 0) = M.ZL 0 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 0]; rfl
  have hv_prod : (M.qP 2 - M.qP 0) * (M.qM 2 - M.qM 0) = M.ZL 1 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 1]; rfl
  rcases hopp with ⟨huP0, hvM0⟩ | ⟨huM0, hvP0⟩
  · exact hkill (M.qP 1 - M.qP 0) (M.qM 1 - M.qM 0) (M.qP 2 - M.qP 0) (M.qM 2 - M.qM 0) _ _
      (orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0))
      (orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 0))
      huP0 hvM0 hu_prod (by rw [mul_comm]; exact hv_prod) hBM1 hBP2 hNM1 hNP2
  · exact hkill (M.qM 1 - M.qM 0) (M.qP 1 - M.qP 0) (M.qM 2 - M.qM 0) (M.qP 2 - M.qP 0) _ _
      (orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0))
      (orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0))
      huM0 hvP0 (by rw [mul_comm]; exact hu_prod) hv_prod hBP1 hBM2 hNP1 hNM2

/-! ## 5. Limiting Circular Partitions & Instant Exclusions (`6`-Zeros, `4`-Cycle, `3`-Star) (`0 sorry`) -/

/-- Limiting `z = 0` circular coordinates `P0, M0 : Fin 4 → κ` and their fundamental conservation
and vanishing-edge laws (`0 sorry`). -/
lemma limiting_circular_invariants (M : FiniteInertialLaurentModel κ) :
    let P0 := fun i : Fin 4 => (M.qP i).coeff 0
    let M0 := fun i : Fin 4 => (M.qM i).coeff 0
    (P0 0 + P0 1 + P0 2 + P0 3 = 0) ∧
    (M0 0 + M0 1 + M0 2 + M0 3 = 0) ∧
    (P0 0 * M0 0 + P0 1 * M0 1 + P0 2 * M0 2 + P0 3 * M0 3 = 1) ∧
    (∀ e : Fin 6, 0 ≤ (M.d e).order →
      ((1 ≤ (M.d e).order) ↔
        (P0 (sqDistPair e).2 - P0 (sqDistPair e).1 = 0 ∨
         M0 (sqDistPair e).2 - M0 (sqDistPair e).1 = 0))) := by
  intro P0 M0
  have hsP := congrArg (fun f : LaurentSeries κ => f.coeff 0) M.sum_qP_eq_zero
  rw [Fin.sum_univ_four] at hsP
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hsP
  have hsM := congrArg (fun f : LaurentSeries κ => f.coeff 0) M.sum_qM_eq_zero
  rw [Fin.sum_univ_four] at hsM
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hsM
  have hin := congrArg (fun f : LaurentSeries κ => f.coeff 0) M.sum_qP_mul_qM_eq_one
  rw [Fin.sum_univ_four] at hin
  have hcm0 : ∀ i : Fin 4, (M.qP i * M.qM i).coeff 0 = P0 i * M0 i := fun i => by
    have h := coeff_mul_at_sum_orderTop (M.qP_orderTop_nonneg i) (M.qM_orderTop_nonneg i)
    rwa [add_zero] at h
  have h1c : (1 : LaurentSeries κ).coeff 0 = (1 : κ) := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  simp only [HahnSeries.coeff_add, hcm0, h1c] at hin
  refine ⟨hsP, hsM, hin, fun e hfin => ?_⟩
  let i := (sqDistPair e).1
  let j := (sqDistPair e).2
  have hZ_c0 : (M.ZL e).coeff 0 = (P0 j - P0 i) * (M0 j - M0 i) := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub e]
    have h := coeff_mul_at_sum_orderTop
      (orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i))
      (orderTop_sub_ge (M.qM_orderTop_nonneg j) (M.qM_orderTop_nonneg i))
    rw [add_zero, HahnSeries.coeff_sub, HahnSeries.coeff_sub] at h
    exact h
  rw [← mul_eq_zero, ← hZ_c0]
  obtain ⟨hZ_ord, _⟩ := M.order_ZL_and_coeff e
  have hZ_ge : ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), hZ_ord]
  constructor
  · intro h1
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * (M.d e).order)).trans_le hZ_ge)
  · intro hc0
    by_contra hlt
    have he0 : (M.d e).order = 0 := by omega
    rw [he0, mul_zero] at hZ_ord
    have hne : (M.ZL e).coeff 0 ≠ 0 := by
      rw [← hZ_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.ZL_ne_zero e)
    exact hne hc0

/-- Not all four bodies can share the same limiting `+` (or `-`) coordinate (`hinertia : 0 ≠ 1`). -/
lemma not_all_P0_eq (M : FiniteInertialLaurentModel κ) :
    ¬((M.qP 0).coeff 0 = (M.qP 1).coeff 0 ∧
      (M.qP 0).coeff 0 = (M.qP 2).coeff 0 ∧
      (M.qP 0).coeff 0 = (M.qP 3).coeff 0) := by
  obtain ⟨hsP, _, hin, _⟩ := M.limiting_circular_invariants
  dsimp only at hsP hin
  rintro ⟨h01, h02, h03⟩
  rw [← h01, ← h02, ← h03] at hsP hin
  have hp0 : (4 : κ) * (M.qP 0).coeff 0 = 0 := by linear_combination hsP
  have h0 : (M.qP 0).coeff 0 = 0 := (mul_eq_zero.mp hp0).resolve_left (by norm_num)
  rw [h0] at hin; norm_num at hin

lemma not_all_M0_eq (M : FiniteInertialLaurentModel κ) :
    ¬((M.qM 0).coeff 0 = (M.qM 1).coeff 0 ∧
      (M.qM 0).coeff 0 = (M.qM 2).coeff 0 ∧
      (M.qM 0).coeff 0 = (M.qM 3).coeff 0) :=
  M.chiralSwap.not_all_P0_eq

/-- `6` vanishing edges are impossible (`∑ Z_e = 4`, `0 sorry`). -/
lemma no_six_zeros (M : FiniteInertialLaurentModel κ)
    (hz : ∀ e : Fin 6, 1 ≤ (M.d e).order) : False := by
  obtain ⟨hsP, hsM, hin, hiff⟩ := M.limiting_circular_invariants
  dsimp only at hsP hsM hin hiff
  have hz_all : ∀ e : Fin 6,
      (M.qP (sqDistPair e).2).coeff 0 - (M.qP (sqDistPair e).1).coeff 0 = 0 ∨
      (M.qM (sqDistPair e).2).coeff 0 - (M.qM (sqDistPair e).1).coeff 0 = 0 :=
    fun e => (hiff e (by have := hz e; omega)).mp (hz e)
  -- At `z = 0`, `(∑ e, ZL e).coeff 0 = 4`, whereas every `(ZL e).coeff 0 = 0`:
  have hc4 := congrArg (fun f : LaurentSeries κ => f.coeff 0) M.sum_ZL_eq_four
  rw [Fin.sum_univ_six] at hc4
  have hZ0 : ∀ e : Fin 6, (M.ZL e).coeff 0 = 0 := fun e => by
    obtain ⟨ho, _⟩ := M.order_ZL_and_coeff e
    have hge : ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), ho]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by have := hz e; omega : (0 : ℤ) < 2 * (M.d e).order)).trans_le hge)
  have h4c : (4 : LaurentSeries κ).coeff 0 = (4 : κ) := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 4, HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  simp only [HahnSeries.coeff_add, hZ0, add_zero, h4c] at hc4
  exact (by norm_num : (4 : κ) ≠ 0) hc4.symm

/-- Canonical `4`-cycle (`{1, 2, 3, 4}` vanishing, `0 = (0,1)` and `5 = (2,3)` order `0`) is
impossible at equal masses (`hinertia` forces `0 = 1`, `saari_equal_mass.tex:3738–3745`, `0 sorry`). -/
lemma no_canonical_four_cycle (M : FiniteInertialLaurentModel κ)
    (hn0 : (M.d 0).order = 0) (hz1 : 1 ≤ (M.d 1).order) (hz2 : 1 ≤ (M.d 2).order)
    (hz3 : 1 ≤ (M.d 3).order) (hz4 : 1 ≤ (M.d 4).order) (hn5 : (M.d 5).order = 0) : False := by
  obtain ⟨hsP, hsM, hin, hiff⟩ := M.limiting_circular_invariants
  dsimp only at hsP hsM hin hiff
  let P0 := fun i : Fin 4 => (M.qP i).coeff 0
  let M0 := fun i : Fin 4 => (M.qM i).coeff 0
  have hn0' := (hiff 0 (by omega)).not.mp (by omega)
  have hn5' := (hiff 5 (by omega)).not.mp (by omega)
  have hz1' := (hiff 1 (by omega)).mp hz1
  have hz2' := (hiff 2 (by omega)).mp hz2
  have hz3' := (hiff 3 (by omega)).mp hz3
  have hz4' := (hiff 4 (by omega)).mp hz4
  dsimp [sqDistPair, Matrix.cons_val] at hn0' hn5' hz1' hz2' hz3' hz4'
  push Not at hn0' hn5'
  change (P0 1 - P0 0 ≠ 0) ∧ (M0 1 - M0 0 ≠ 0) at hn0'
  change (P0 3 - P0 2 ≠ 0) ∧ (M0 3 - M0 2 ≠ 0) at hn5'
  change P0 2 - P0 0 = 0 ∨ M0 2 - M0 0 = 0 at hz1'
  change P0 3 - P0 0 = 0 ∨ M0 3 - M0 0 = 0 at hz2'
  change P0 2 - P0 1 = 0 ∨ M0 2 - M0 1 = 0 at hz3'
  change P0 3 - P0 1 = 0 ∨ M0 3 - M0 1 = 0 at hz4'
  -- `0 - 2 - 1 - 3 - 0` alternates circular types (`P0 0 ≠ P0 1`, `M0 0 ≠ M0 1`, `P0 2 ≠ P0 3`, `M0 2 ≠ M0 3`):
  rcases hz1' with hP02 | hM02
  · have hP20 : P0 2 = P0 0 := sub_eq_zero.mp hP02
    have hM21 : M0 2 = M0 1 := by
      rcases hz3' with hP12 | hM12
      · exfalso; apply hn0'.1; rw [← hP20]; linear_combination -hP12
      · exact sub_eq_zero.mp hM12
    have hM30 : M0 3 = M0 0 := by
      rcases hz2' with hP03 | hM03
      · exfalso; apply hn5'.1; rw [hP20]; exact hP03
      · exact sub_eq_zero.mp hM03
    have hP31 : P0 3 = P0 1 := by
      rcases hz4' with hP13 | hM13
      · exact sub_eq_zero.mp hP13
      · exfalso; apply hn0'.2; rw [← hM30]; linear_combination -hM13
    change P0 0 + P0 1 + P0 2 + P0 3 = 0 at hsP
    change M0 0 + M0 1 + M0 2 + M0 3 = 0 at hsM
    change P0 0 * M0 0 + P0 1 * M0 1 + P0 2 * M0 2 + P0 3 * M0 3 = 1 at hin
    rw [hP20, hP31] at hsP hin
    rw [hM21, hM30] at hsM hin
    have h01 : (4 : κ) = 0 := by
      linear_combination -4 * hin + (P0 0 + P0 1) * hsM + (M0 0 + M0 1) * hsP
    norm_num at h01
  · have hM20 : M0 2 = M0 0 := sub_eq_zero.mp hM02
    have hP21 : P0 2 = P0 1 := by
      rcases hz3' with hP12 | hM12
      · exact sub_eq_zero.mp hP12
      · exfalso; apply hn0'.2; rw [← hM20]; linear_combination -hM12
    have hP30 : P0 3 = P0 0 := by
      rcases hz2' with hP03 | hM03
      · exact sub_eq_zero.mp hP03
      · exfalso; apply hn5'.2; rw [hM20]; exact hM03
    have hM31 : M0 3 = M0 1 := by
      rcases hz4' with hP13 | hM13
      · exfalso; apply hn0'.1; rw [← hP30]; linear_combination -hP13
      · exact sub_eq_zero.mp hM13
    change P0 0 + P0 1 + P0 2 + P0 3 = 0 at hsP
    change M0 0 + M0 1 + M0 2 + M0 3 = 0 at hsM
    change P0 0 * M0 0 + P0 1 * M0 1 + P0 2 * M0 2 + P0 3 * M0 3 = 1 at hin
    rw [hP21, hP30] at hsP hin
    rw [hM20, hM31] at hsM hin
    have h01 : (4 : κ) = 0 := by
      linear_combination -4 * hin + (P0 0 + P0 1) * hsM + (M0 0 + M0 1) * hsP
    norm_num at h01

/-- Canonical `3`-star (`{2, 4, 5}` vanishing, `{0, 1, 3}` order `0`) is impossible by pigeonhole
on circular coordinates (`saari_equal_mass.tex:3604–3607`, `0 sorry`). -/
lemma no_canonical_three_star (M : FiniteInertialLaurentModel κ)
    (hn0 : (M.d 0).order = 0) (hn1 : (M.d 1).order = 0) (hz2 : 1 ≤ (M.d 2).order)
    (hn3 : (M.d 3).order = 0) (hz4 : 1 ≤ (M.d 4).order) (hz5 : 1 ≤ (M.d 5).order) : False := by
  obtain ⟨_, _, _, hiff⟩ := M.limiting_circular_invariants
  dsimp only at hiff
  have hn0' := (hiff 0 (by omega)).not.mp (by omega)
  have hn1' := (hiff 1 (by omega)).not.mp (by omega)
  have hn3' := (hiff 3 (by omega)).not.mp (by omega)
  have hz2' := (hiff 2 (by omega)).mp hz2
  have hz4' := (hiff 4 (by omega)).mp hz4
  have hz5' := (hiff 5 (by omega)).mp hz5
  dsimp [sqDistPair, Matrix.cons_val] at hn0' hn1' hn3' hz2' hz4' hz5'
  push Not at hn0' hn1' hn3'
  rcases hz2' with hP03 | hM03 <;> rcases hz4' with hP13 | hM13 <;> rcases hz5' with hP23 | hM23
  · exact hn0'.1 (by linear_combination hP03 - hP13)
  · exact hn0'.1 (by linear_combination hP03 - hP13)
  · exact hn1'.1 (by linear_combination hP03 - hP23)
  · exact hn3'.2 (by linear_combination hM13 - hM23)
  · exact hn3'.1 (by linear_combination hP13 - hP23)
  · exact hn1'.2 (by linear_combination hM03 - hM23)
  · exact hn0'.2 (by linear_combination hM03 - hM13)
  · exact hn0'.2 (by linear_combination hM03 - hM13)

/-! ## 6. Exclusion of the `3`-Path (`saari_equal_mass.tex:3603–3714`, `0 sorry`) -/

set_option maxHeartbeats 800000 in
/-- Core exclusion of a canonical alternating `3`-path (`edges 0 = (0,1), 3 = (1,2), 5 = (2,3)`
vanish, `edges 1, 2, 4` have order `0`, with `(qP 1 - qP 0)(0) ≠ 0`, `(qM 2 - qM 1)(0) ≠ 0`,
`(qP 3 - qP 2)(0) ≠ 0`, `saari_equal_mass.tex:3610–3714`, `0 sorry`). -/
lemma no_canonical_three_path_oriented (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (hn1 : (M.d 1).order = 0) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order)
    (hA_ne : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hB_ne : (M.qM 2 - M.qM 1).coeff 0 ≠ 0)
    (hC_ne : (M.qP 3 - M.qP 2).coeff 0 ≠ 0) : False := by
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 1; let vM := M.qM 2 - M.qM 1
  let wP := M.qP 3 - M.qP 2; let wM := M.qM 3 - M.qM 2
  let A : κ := uP.coeff 0; let B : κ := vM.coeff 0; let C : κ := wP.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 1)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, hA_ne⟩
  obtain ⟨hvM_ne, hvM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_nn, hB_ne⟩
  obtain ⟨hwP_ne, hwP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_nn, hC_ne⟩
  let s1 := (M.d 0).order; let s2 := (M.d 3).order; let s3 := (M.d 5).order
  let κ1 := (M.r 0).coeff (-s1); let κ2 := (M.r 3).coeff (-s2); let κ3 := (M.r 5).coeff (-s3)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp [κ1, s1]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ2_ne : κ2 ≠ 0 := by
    dsimp [κ2, s2]; rw [← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp [κ3, s3]; rw [← (M.order_r_and_coeff 5).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 5)
  have hZ0_ge : ((2 * s1 : ℤ) : WithTop ℤ) ≤ (M.ZL 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0), (M.order_ZL_and_coeff 0).1]
  have hZ3_ge : ((2 * s2 : ℤ) : WithTop ℤ) ≤ (M.ZL 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 3), (M.order_ZL_and_coeff 3).1]
  have hZ5_ge : ((2 * s3 : ℤ) : WithTop ℤ) ≤ (M.ZL 5).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 5), (M.order_ZL_and_coeff 5).1]
  obtain ⟨huM_ge, huM_c⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 hZ0_ge
    (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  obtain ⟨hvP_ge, hvP_c⟩ := orderTop_and_coeff_of_mul_eq hvM_ne hvM_ord0 hZ3_ge
    (by rw [mul_comm]; exact (M.ZL_eq_qP_sub_mul_qM_sub 3).symm)
  obtain ⟨hwM_ge, hwM_c⟩ := orderTop_and_coeff_of_mul_eq hwP_ne hwP_ord0 hZ5_ge
    (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
  rw [sub_zero] at huM_ge huM_c hvP_ge hvP_c hwM_ge hwM_c
  rw [(M.order_ZL_and_coeff 0).2] at huM_c
  rw [(M.order_ZL_and_coeff 3).2] at hvP_c
  rw [(M.order_ZL_and_coeff 5).2] at hwM_c
  change uM.coeff (2 * s1) = (κ1⁻¹) ^ 2 * A⁻¹ at huM_c
  change vP.coeff (2 * s2) = (κ2⁻¹) ^ 2 * B⁻¹ at hvP_c
  change wM.coeff (2 * s3) = (κ3⁻¹) ^ 2 * C⁻¹ at hwM_c
  change ((2 * s1 : ℤ) : WithTop ℤ) ≤ uM.orderTop at huM_ge
  change ((2 * s2 : ℤ) : WithTop ℤ) ≤ vP.orderTop at hvP_ge
  change ((2 * s3 : ℤ) : WithTop ℤ) ≤ wM.orderTop at hwM_ge
  have ha_ne : uM.coeff (2 * s1) ≠ 0 := by
    rw [huM_c]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ1_ne)) (inv_ne_zero hA_ne)
  have hb_ne : vP.coeff (2 * s2) ≠ 0 := by
    rw [hvP_c]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ2_ne)) (inv_ne_zero hB_ne)
  have hc_ne : wM.coeff (2 * s3) ≠ 0 := by
    rw [hwM_c]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ3_ne)) (inv_ne_zero hC_ne)
  -- Nonvanishing edges `1, 2, 4` have `0 ≤ (r e).orderTop` and `0 ≤ ((r e)^3).orderTop`:
  have hr_nn : ∀ e ∈ ({1, 2, 4} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop ∧
      ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    intro e he
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, WithTop.coe_le_coe]
      rcases Finset.mem_insert.mp he with rfl | he
      · omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · omega
        · rcases Finset.mem_singleton.mp he with rfl; omega
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    refine ⟨?_, hr1⟩
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hr_pow3 : ∀ (e : Fin 6),
      (((-3 * (M.d e).order : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * (M.d e).order) = ((M.r e).coeff (-(M.d e).order)) ^ 3 := by
    intro e
    let se := (M.d e).order
    have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * se) = ((M.r e).coeff (-se)) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * se : ℤ) = -2 * se + -se by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
      rw [hcm]; ring
  -- Newton difference equations along the 3-path `(u, v, w)`:
  have hNewt_path : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q k).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev Ew : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ew.orderTop) ∧
        M.Dt (M.Dt (q 1 - q 0)) = -2 * (M.r 0) ^ 3 * (q 1 - q 0) + (M.r 3) ^ 3 * (q 2 - q 1) + Eu ∧
        M.Dt (M.Dt (q 2 - q 1)) =
          (M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 3) ^ 3 * (q 2 - q 1) +
            (M.r 5) ^ 3 * (q 3 - q 2) + Ev ∧
        M.Dt (M.Dt (q 3 - q 2)) = (M.r 3) ^ 3 * (q 2 - q 1) - 2 * (M.r 5) ^ 3 * (q 3 - q 2) + Ew := by
    intro q hq hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2; have h3 := hN 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_30, edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_31, edgeOfPair_23,
      edgeOfPair_32] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    have hterm : ∀ (e : Fin 6), e ∈ ({1, 2, 4} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_nn e he).1 (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(M.r 4) ^ 3 * (q 3 - q 1) - (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 2) ^ 3 * (q 3 - q 0),
      (M.r 1) ^ 3 * (q 0 - q 2) - (M.r 4) ^ 3 * (q 3 - q 1),
      (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) - (M.r 1) ^ 3 * (q 0 - q 2),
      orderTop_sub_ge (orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 1 (by decide) 2 0))
        (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (hterm 1 (by decide) 0 2) (hterm 4 (by decide) 3 1),
      orderTop_sub_ge (orderTop_add_ge (hterm 2 (by decide) 0 3) (hterm 4 (by decide) 1 3))
        (hterm 1 (by decide) 0 2),
      by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h2, h1]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h3, h2]; ring⟩
  obtain ⟨EuP, EvP, EwP, hEuP, hEvP, hEwP, hNP_u, hNP_v, hNP_w⟩ :=
    hNewt_path M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨EuM, EvM, EwM, hEuM, hEvM, hEwM, hNM_u, hNM_v, hNM_w⟩ :=
    hNewt_path M.qM M.qM_orderTop_nonneg M.hNewton_minus
  change M.Dt (M.Dt uP) = -2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * vP + EuP at hNP_u
  change M.Dt (M.Dt vP) = (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP at hNP_v
  change M.Dt (M.Dt wP) = (M.r 3) ^ 3 * vP - 2 * (M.r 5) ^ 3 * wP + EwP at hNP_w
  change M.Dt (M.Dt uM) = -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM at hNM_u
  change M.Dt (M.Dt wM) = (M.r 3) ^ 3 * vM - 2 * (M.r 5) ^ 3 * wM + EwM at hNM_w
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- Determine order ordering among `s1, s2, s3`:
  let s_max := max (max s1 s2) s3
  have hs_max_pos : 1 ≤ s_max := le_trans hz0 (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Exclude `s1 = s2 = s_max > s3`:
  have hnot_12 : ¬(s1 = s_max ∧ s2 = s_max ∧ s3 < s_max) := by
    rintro ⟨h1, h2, h3⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    apply (M.perm σ).no_canonical_adj_maximal_opposite hs_max_pos
    · change (M.d 0).order = s_max; exact h1
    · change (M.d 3).order = s_max; exact h2
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · change (M.d 4).order < s_max; omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · change (M.d 1).order < s_max; omega
        · rcases Finset.mem_insert.mp he with rfl | he
          · change (M.d 2).order < s_max; omega
          · rcases Finset.mem_singleton.mp he with rfl
            change (M.d 5).order < s_max; exact h3
    · refine Or.inl ⟨?_, hB_ne⟩
      change (M.qP 0 - M.qP 1).coeff 0 ≠ 0
      rw [show M.qP 0 - M.qP 1 = -uP by dsimp [uP]; ring, HahnSeries.coeff_neg]
      exact neg_ne_zero.mpr hA_ne
  -- Exclude `s2 = s3 = s_max > s1`:
  have hnot_23 : ¬(s2 = s_max ∧ s3 = s_max ∧ s1 < s_max) := by
    rintro ⟨h2, h3, h1⟩
    let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 2)
    -- `σ 0 = 2, σ 1 = 1, σ 2 = 3`? Wait: `(swap 0 2).trans (swap 1 2)` sends `0 ↦ 2 ↦ 1`?
    -- Note `(f.trans g) x = g (f x)`! Let's use `(Equiv.swap 1 3).trans (Equiv.swap 0 2)`:
    -- `(swap 1 3)` then `(swap 0 2)`: `0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1`!
    -- Wait: we want `0 ↦ 2, 1 ↦ 1, 2 ↦ 3, 3 ↦ 0` (`(Equiv.swap 0 3).trans (Equiv.swap 0 2)`?):
    -- Check `τ := Equiv.swap 0 2`: `τ 0 = 2, τ 1 = 1, τ 2 = 0, τ 3 = 3` (`(τ 0, τ 1) = (2, 1) -> edge 3`, `(τ 0, τ 2) = (2, 0) -> edge 1`!).
    -- Instead, `τ := (Equiv.swap 0 2).trans (Equiv.swap 0 3)`:
    -- `τ 0 = swap 0 3 (2) = 2`, `τ 1 = swap 0 3 (1) = 1`, `τ 2 = swap 0 3 (0) = 3`, `τ 3 = swap 0 3 (3) = 0`!
    -- Then `(τ 0, τ 1) = (2, 1)` (edge 3, order `s2 = s_max`) and `(τ 0, τ 2) = (2, 3)` (edge 5, order `s3 = s_max`)!
    let τ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 0 3)
    apply (M.perm τ).no_canonical_adj_maximal_opposite hs_max_pos
    · change (M.d 3).order = s_max; exact h2
    · change (M.d 5).order = s_max; exact h3
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · change (M.d 1).order < s_max; omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · change (M.d 4).order < s_max; omega
        · rcases Finset.mem_insert.mp he with rfl | he
          · change (M.d 0).order < s_max; exact h1
          · rcases Finset.mem_singleton.mp he with rfl
            change (M.d 2).order < s_max; omega
    · refine Or.inr ⟨?_, hC_ne⟩
      change (M.qM 1 - M.qM 2).coeff 0 ≠ 0
      rw [show M.qM 1 - M.qM 2 = -vM by dsimp [vM]; ring, HahnSeries.coeff_neg]
      exact neg_ne_zero.mpr hB_ne
  -- Subcase 1 (`s1 = s2 = s3 = s_max`):
  by_cases hall_eq : s1 = s_max ∧ s2 = s_max ∧ s3 = s_max
  · rcases hall_eq with ⟨hs1, hs2, hs3⟩
    let s := s_max
    change s1 = s at hs1; change s2 = s at hs2; change s3 = s at hs3
    have hs_pos : 1 ≤ s := hs_max_pos
    -- Potential at `-s`: `κ1 + κ2 + κ3 = 0`:
    have hpot_s : κ1 + κ2 + κ3 = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
      have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      have ho : ∀ e ∈ ({1, 2, 4} : Finset (Fin 6)), (M.r e).coeff (-s) = 0 := fun e he =>
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn e he).2)
      rw [Fin.sum_univ_six] at hc
      simp only [HahnSeries.coeff_add, ho 1 (by decide), ho 2 (by decide), ho 4 (by decide),
        add_zero, hrhs] at hc
      dsimp only [κ1, κ2, κ3]; rw [hs1, hs2, hs3]; exact hc
    -- `Dt^2 uM`, `Dt^2 wM`, `Dt^2 vP` at `-3 * s`:
    have hr0_3 := hr_pow3 0; have hr3_3 := hr_pow3 3; have hr5_3 := hr_pow3 5
    change (((-3 * s1 : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3).orderTop) ∧
      ((M.r 0) ^ 3).coeff (-3 * s1) = κ1 ^ 3 at hr0_3
    change (((-3 * s2 : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
      ((M.r 3) ^ 3).coeff (-3 * s2) = κ2 ^ 3 at hr3_3
    change (((-3 * s3 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop) ∧
      ((M.r 5) ^ 3).coeff (-3 * s3) = κ3 ^ 3 at hr5_3
    rw [hs1] at hr0_3 huM_ge huM_c ha_ne
    rw [hs2] at hr3_3 hvP_ge hvP_c hb_ne
    rw [hs3] at hr5_3 hwM_ge hwM_c hc_ne
    have hrem_uM : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uM + EuM).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hEuM)
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huM_ge)
    have hdom_uM_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * vM).orderTop := by
      rw [show (-3 * s : ℤ) = -3 * s + 0 by omega]; exact orderTop_mul_ge hr3_3.1 hvM_nn
    have hdom_uM_c : ((M.r 3) ^ 3 * vM).coeff (-3 * s) = κ2 ^ 3 * B := by
      have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hvM_nn
      rw [add_zero, hr3_3.2] at hcm; exact hcm
    have hrhs_uM_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
      rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM =
          (M.r 3) ^ 3 * vM + (-2 * (M.r 0) ^ 3 * uM + EuM) by ring]
      exact orderTop_add_ge hdom_uM_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -s)).trans hrem_uM)
    have hrhs_uM_c : (M.Dt (M.Dt uM)).coeff (-3 * s) = κ2 ^ 3 * B := by
      rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM =
          (M.r 3) ^ 3 * vM + (-2 * (M.r 0) ^ 3 * uM + EuM) by ring,
          HahnSeries.coeff_add, hdom_uM_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -s)).trans_le hrem_uM), add_zero]
    have h2s_ne_mt : 2 * s ≠ M.m_t := by
      intro hmt
      have hge := M.orderTop_Dt_sq_of_ge_m_t (by rwa [← hmt] : ((M.m_t : ℤ) : WithTop ℤ) ≤ uM.orderTop)
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 1 - M.m_t)).trans_le hge)
      rw [hrhs_uM_c] at hc0
      exact mul_ne_zero (pow_ne_zero 3 hκ2_ne) hB_ne hc0
    obtain ⟨hlhs_uM_ge, hlhs_uM_c⟩ := M.Dt_sq_orderTop_and_coeff huM_ge
    have hk_le : 2 * s - 2 * M.m_t ≤ -3 * s := by
      have hdom_ne : (M.Dt (M.Dt uM)).coeff (-3 * s) ≠ 0 := by
        rw [hrhs_uM_c]; exact mul_ne_zero (pow_ne_zero 3 hκ2_ne) hB_ne
      obtain ⟨_, ho⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hrhs_uM_ge, hdom_ne⟩
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.ne_zero_of_coeff_ne_zero hdom_ne),
          ho, WithTop.coe_le_coe] at hlhs_uM_ge
      exact hlhs_uM_ge
    have hk_eq : 2 * s - 2 * M.m_t = -3 * s := by
      by_contra hne
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hk_le hne)).trans_le hrhs_uM_ge)
      rw [hlhs_uM_c] at hc0
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))) ha_ne hc0
    rw [hk_eq, hrhs_uM_c] at hlhs_uM_c
    -- `Dt^2 wM` at `-3 * s`:
    have hrem_wM : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 5) ^ 3 * wM + EwM).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hEwM)
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwM_ge)
    have hrhs_wM_c : (M.Dt (M.Dt wM)).coeff (-3 * s) = κ2 ^ 3 * B := by
      rw [hNM_w, show (M.r 3) ^ 3 * vM - 2 * (M.r 5) ^ 3 * wM + EwM =
          (M.r 3) ^ 3 * vM + (-2 * (M.r 5) ^ 3 * wM + EwM) by ring,
          HahnSeries.coeff_add, hdom_uM_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -s)).trans_le hrem_wM), add_zero]
    obtain ⟨_, hlhs_wM_c⟩ := M.Dt_sq_orderTop_and_coeff hwM_ge
    rw [hk_eq, hrhs_wM_c] at hlhs_wM_c
    -- `Dt^2 vP` at `-3 * s`:
    have hrem_vP : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 3) ^ 3 * vP + EvP).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hEvP)
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr3_3.1) hvP_ge)
    have hc_r0uP : ((M.r 0) ^ 3 * uP).coeff (-3 * s) = κ1 ^ 3 * A := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huP_nn
      rw [add_zero, hr0_3.2] at hcm; exact hcm
    have hc_r5wP : ((M.r 5) ^ 3 * wP).coeff (-3 * s) = κ3 ^ 3 * C := by
      have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwP_nn
      rw [add_zero, hr5_3.2] at hcm; exact hcm
    have hrhs_vP_c : (M.Dt (M.Dt vP)).coeff (-3 * s) = κ1 ^ 3 * A + κ3 ^ 3 * C := by
      rw [hNP_v, show (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP =
          ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP) + (-2 * (M.r 3) ^ 3 * vP + EvP) by ring,
          HahnSeries.coeff_add, HahnSeries.coeff_add, hc_r0uP, hc_r5wP,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -s)).trans_le hrem_vP), add_zero]
    obtain ⟨_, hlhs_vP_c⟩ := M.Dt_sq_orderTop_and_coeff hvP_ge
    rw [hk_eq, hrhs_vP_c] at hlhs_vP_c
    let Λs : κ := M.T_0 ^ 2 * (((2 * s : ℤ) : κ)) * (((2 * s - M.m_t : ℤ) : κ))
    have hΛs_ne : Λs ≠ 0 := mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
      (Int.cast_ne_zero.mpr (by omega))
    change κ2 ^ 3 * B = Λs * uM.coeff (2 * s) at hlhs_uM_c
    change κ2 ^ 3 * B = Λs * wM.coeff (2 * s) at hlhs_wM_c
    change κ1 ^ 3 * A + κ3 ^ 3 * C = Λs * vP.coeff (2 * s) at hlhs_vP_c
    have hprod_A : A * uM.coeff (2 * s) * κ1 ^ 2 = 1 := by
      rw [huM_c]
      calc A * ((κ1⁻¹) ^ 2 * A⁻¹) * κ1 ^ 2
          = (A * A⁻¹) * (κ1 * κ1⁻¹) ^ 2 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hκ1_ne]; ring
    have hprod_B : B * vP.coeff (2 * s) * κ2 ^ 2 = 1 := by
      rw [hvP_c]
      calc B * ((κ2⁻¹) ^ 2 * B⁻¹) * κ2 ^ 2
          = (B * B⁻¹) * (κ2 * κ2⁻¹) ^ 2 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hB_ne, mul_inv_cancel₀ hκ2_ne]; ring
    have hprod_C : C * wM.coeff (2 * s) * κ3 ^ 2 = 1 := by
      rw [hwM_c]
      calc C * ((κ3⁻¹) ^ 2 * C⁻¹) * κ3 ^ 2
          = (C * C⁻¹) * (κ3 * κ3⁻¹) ^ 2 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hC_ne, mul_inv_cancel₀ hκ3_ne]; ring
    have hac_eq : uM.coeff (2 * s) = wM.coeff (2 * s) :=
      mul_left_cancel₀ hΛs_ne (hlhs_uM_c.symm.trans hlhs_wM_c)
    rw [← hac_eq] at hprod_C
    have h2κ2 : (2 : κ) * κ2 ^ 3 * B = 0 := by
      linear_combination
        (κ2 ^ 2 * B) * hpot_s -
        (B * uM.coeff (2 * s) * κ2 ^ 2) * hlhs_vP_c +
        (κ1 * κ2 ^ 2 * B) * hprod_A +
        (κ3 * κ2 ^ 2 * B) * hprod_C -
        (Λs * uM.coeff (2 * s)) * hprod_B +
        hlhs_uM_c
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : κ) ≠ 0) (pow_ne_zero 3 hκ2_ne)) hB_ne h2κ2
  · -- Remaining case: `s1 = s3 = s_max > s2 =: r ≥ 1`!
    have hs13_eq : s1 = s_max ∧ s3 = s_max ∧ s2 < s_max := by
      have hle1 : s1 ≤ s_max := le_trans (le_max_left _ _) (le_max_left _ _)
      have hle2 : s2 ≤ s_max := le_trans (le_max_right _ _) (le_max_left _ _)
      have hle3 : s3 ≤ s_max := le_max_right _ _
      have hmax_or : s1 = s_max ∨ s2 = s_max ∨ s3 = s_max := by
        dsimp [s_max]; omega
      rcases hmax_or with h1 | h2 | h3
      · by_cases h3' : s3 = s_max
        · exact ⟨h1, h3', lt_of_le_of_ne hle2 fun h2' => hall_eq ⟨h1, h2', h3'⟩⟩
        · by_cases h2' : s2 = s_max
          · exfalso; exact hnot_12 ⟨h1, h2', lt_of_le_of_ne hle3 h3'⟩
          · exfalso
            apply M.no_unique_maximal_vanishing_edge hs_max_pos h1
            intro e he
            fin_cases e
            · exact absurd rfl he
            · change (M.d 1).order < s_max; omega
            · change (M.d 2).order < s_max; omega
            · exact lt_of_le_of_ne hle2 h2'
            · change (M.d 4).order < s_max; omega
            · exact lt_of_le_of_ne hle3 h3'
      · by_cases h1' : s1 = s_max
        · by_cases h3' : s3 = s_max
          · exact absurd ⟨h1', h2, h3'⟩ hall_eq
          · exfalso; exact hnot_12 ⟨h1', h2, lt_of_le_of_ne hle3 h3'⟩
        · by_cases h3' : s3 = s_max
          · exfalso; exact hnot_23 ⟨h2, h3', lt_of_le_of_ne hle1 h1'⟩
          · exfalso
            apply M.no_unique_maximal_vanishing_edge hs_max_pos h2
            intro e he
            fin_cases e
            · exact lt_of_le_of_ne hle1 h1'
            · change (M.d 1).order < s_max; omega
            · change (M.d 2).order < s_max; omega
            · exact absurd rfl he
            · change (M.d 4).order < s_max; omega
            · exact lt_of_le_of_ne hle3 h3'
      · by_cases h1' : s1 = s_max
        · exact ⟨h1', h3, lt_of_le_of_ne hle2 fun h2' => hall_eq ⟨h1', h2', h3⟩⟩
        · by_cases h2' : s2 = s_max
          · exfalso; exact hnot_23 ⟨h2', h3, lt_of_le_of_ne hle1 h1'⟩
          · exfalso
            apply M.no_unique_maximal_vanishing_edge hs_max_pos h3
            intro e he
            fin_cases e
            · exact lt_of_le_of_ne hle1 h1'
            · change (M.d 1).order < s_max; omega
            · change (M.d 2).order < s_max; omega
            · exact lt_of_le_of_ne hle2 h2'
            · change (M.d 4).order < s_max; omega
            · exact absurd rfl he
    rcases hs13_eq with ⟨hs1, hs3, hr_lt⟩
    let s := s_max
    let r := s2
    change s1 = s at hs1; change s3 = s at hs3; change r < s at hr_lt
    have hr_pos : 1 ≤ r := hz3
    have hs_pos : 1 ≤ s := hs_max_pos
    -- Potential at `-s` gives `κ3 = -κ1`:
    have hpot_s : κ1 + κ3 = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
      have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      have ho : ∀ e ∈ ({1, 2, 4} : Finset (Fin 6)), (M.r e).coeff (-s) = 0 := fun e he =>
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn e he).2)
      have hr3_0 : (M.r 3).coeff (-s) = 0 := by
        have hge : ((-r : ℤ) : WithTop ℤ) ≤ (M.r 3).orderTop :=
          le_of_eq (by dsimp only [r, s2]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 3),
              (M.order_r_and_coeff 3).1])
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -s < -r)).trans_le hge)
      rw [Fin.sum_univ_six] at hc
      simp only [HahnSeries.coeff_add, ho 1 (by decide), ho 2 (by decide), ho 4 (by decide),
        hr3_0, add_zero, hrhs] at hc
      dsimp only [κ1, κ3]; rw [hs1, hs3]; exact hc
    have hκ3_eq : κ3 = -κ1 := by linear_combination hpot_s
    let a := uM.coeff (2 * s)
    let b := vP.coeff (2 * r)
    let c := wM.coeff (2 * s)
    have ha_c : a = (κ1⁻¹) ^ 2 * A⁻¹ := by dsimp [a]; rw [← hs1]; exact huM_c
    have hb_c : b = (κ2⁻¹) ^ 2 * B⁻¹ := hvP_c
    have hc_c : c = (κ1⁻¹) ^ 2 * C⁻¹ := by
      dsimp [c]; rw [← hs3, hwM_c, hκ3_eq, ← neg_one_mul κ1, mul_inv,
          show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul]
      ring
    have ha_ne' : a ≠ 0 := by dsimp [a]; rw [← hs1]; exact ha_ne
    have hb_ne' : b ≠ 0 := hb_ne
    have hc_ne' : c ≠ 0 := by dsimp [c]; rw [← hs3]; exact hc_ne
    have hAa_Cc : A * a = C * c := by
      rw [ha_c, hc_c, mul_comm A, mul_assoc, inv_mul_cancel₀ hA_ne, mul_comm C, mul_assoc,
          inv_mul_cancel₀ hC_ne]
    -- Relative squared-distance difference `Δ = δ0 - δ5` has exact order `s - r` and
    -- `Δ.coeff (s - r) = 2 * κ1⁻¹ * κ2 ≠ 0`!
    let δ0 : LaurentSeries κ := HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * M.ZL 0 - 1
    let δ5 : LaurentSeries κ := HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * M.ZL 5 - 1
    let Δ : LaurentSeries κ := δ0 - δ5
    have hZ0_s : ((2 * s : ℤ) : WithTop ℤ) ≤ (M.ZL 0).orderTop := by rw [← hs1]; exact hZ0_ge
    have hZ5_s : ((2 * s : ℤ) : WithTop ℤ) ≤ (M.ZL 5).orderTop := by rw [← hs3]; exact hZ5_ge
    have hδ0_1 : ((1 : ℤ) : WithTop ℤ) ≤ δ0.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * M.ZL 0).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hZ0_s)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - -2 * s : ℤ) = 2 * s by omega, one_mul]
      have hZc := (M.order_ZL_and_coeff 0).2
      change (M.ZL 0).coeff (2 * s1) = (κ1⁻¹) ^ 2 at hZc
      rw [hs1] at hZc
      rw [hZc, ← mul_pow, mul_inv_cancel₀ hκ1_ne, one_pow,
          ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same, sub_self]
    have hδ5_1 : ((1 : ℤ) : WithTop ℤ) ≤ δ5.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * M.ZL 5).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hZ5_s)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - -2 * s : ℤ) = 2 * s by omega, one_mul]
      have hZc := (M.order_ZL_and_coeff 5).2
      change (M.ZL 5).coeff (2 * s3) = (κ3⁻¹) ^ 2 at hZc
      rw [hs3, hκ3_eq, ← neg_one_mul κ1, mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num,
          neg_one_mul] at hZc
      have hZc' : (M.ZL 5).coeff (2 * s) = (κ1⁻¹) ^ 2 := by rw [hZc]; ring
      rw [hZc', ← mul_pow, mul_inv_cancel₀ hκ1_ne, one_pow,
          ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same, sub_self]
    have hΔ_ord : (((s - r : ℤ) : WithTop ℤ) ≤ Δ.orderTop) ∧
        Δ.coeff (s - r) = (2 : κ) * κ1⁻¹ * κ2 := by
      have hrew : Δ = HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * (M.ZL 0 - M.ZL 5) := by
        dsimp only [Δ, δ0, δ5]; ring
      have hZZ := M.Z_sub_Z_eq_mul_r_add_sub 0 5
      -- `M.r 0 + M.r 5 = C(U0) - M.r 3 - (M.r 1 + M.r 2 + M.r 4)` has order `-r` and coeff `-κ2`:
      have hr05_eq : M.r 0 + M.r 5 =
          -M.r 3 + (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) - (M.r 1 + M.r 2 + M.r 4)) := by
        have hs_r := M.hr_sum; rw [Fin.sum_univ_six] at hs_r; linear_combination hs_r
      have hreg_nn : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) - (M.r 1 + M.r 2 + M.r 4)).orderTop :=
        orderTop_sub_ge (orderTop_C_nonneg _)
          (orderTop_add_ge (orderTop_add_ge (hr_nn 1 (by decide)).2 (hr_nn 2 (by decide)).2)
            (hr_nn 4 (by decide)).2)
      have hr3_ge : ((-r : ℤ) : WithTop ℤ) ≤ (M.r 3).orderTop :=
        le_of_eq (by dsimp only [r, s2]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 3),
            (M.order_r_and_coeff 3).1])
      have hr05_ge : ((-r : ℤ) : WithTop ℤ) ≤ (M.r 0 + M.r 5).orderTop := by
        rw [hr05_eq]
        exact orderTop_add_ge (by rwa [orderTop_neg_eq])
          ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hreg_nn)
      have hr05_c : (M.r 0 + M.r 5).coeff (-r) = -κ2 := by
        rw [hr05_eq, HahnSeries.coeff_add, HahnSeries.coeff_neg,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : -r < 0)).trans_le hreg_nn), add_zero]
      have hr0_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop := by
        rw [← hs1, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 0),
            (M.order_r_and_coeff 0).1]
      have hr5_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 5).orderTop := by
        rw [← hs3, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 5),
            (M.order_r_and_coeff 5).1]
      have hr0m5_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 0 - M.r 5).orderTop :=
        orderTop_sub_ge hr0_ge hr5_ge
      have hr0m5_c : (M.r 0 - M.r 5).coeff (-s) = 2 * κ1 := by
        rw [HahnSeries.coeff_sub]
        have c0 : (M.r 0).coeff (-s) = κ1 := by dsimp [κ1]; rw [hs1]
        have c5 : (M.r 5).coeff (-s) = -κ1 := by rw [← hκ3_eq]; dsimp [κ3]; rw [hs3]
        rw [c0, c5]; ring
      have hZ05_ge : ((4 * s : ℤ) : WithTop ℤ) ≤ (M.ZL 0 * M.ZL 5).orderTop := by
        rw [show (4 * s : ℤ) = 2 * s + 2 * s by omega]; exact orderTop_mul_ge hZ0_s hZ5_s
      have hZ05_c : (M.ZL 0 * M.ZL 5).coeff (4 * s) = (κ1⁻¹) ^ 4 := by
        have hcm := coeff_mul_at_sum_orderTop hZ0_s hZ5_s
        rw [show (2 * s + 2 * s : ℤ) = 4 * s by omega] at hcm
        have c0 := (M.order_ZL_and_coeff 0).2; change (M.ZL 0).coeff (2 * s1) = (κ1⁻¹) ^ 2 at c0; rw [hs1] at c0
        have c5 := (M.order_ZL_and_coeff 5).2; change (M.ZL 5).coeff (2 * s3) = (κ3⁻¹) ^ 2 at c5
        rw [hs3, hκ3_eq, ← neg_one_mul κ1, mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul] at c5
        rw [hcm, c0, c5]; ring
      have hZZ_ge : ((3 * s - r : ℤ) : WithTop ℤ) ≤ (M.ZL 0 - M.ZL 5).orderTop := by
        rw [hZZ, neg_mul, neg_mul, orderTop_neg_eq,
            show (3 * s - r : ℤ) = (4 * s + -r) + -s by omega]
        exact orderTop_mul_ge (orderTop_mul_ge hZ05_ge hr05_ge) hr0m5_ge
      have hZZ_c : (M.ZL 0 - M.ZL 5).coeff (3 * s - r) = 2 * (κ1⁻¹) ^ 3 * κ2 := by
        rw [hZZ, neg_mul, neg_mul, HahnSeries.coeff_neg]
        have h12_ge : ((4 * s - r : ℤ) : WithTop ℤ) ≤ ((M.ZL 0 * M.ZL 5) * (M.r 0 + M.r 5)).orderTop := by
          rw [show (4 * s - r : ℤ) = 4 * s + -r by omega]; exact orderTop_mul_ge hZ05_ge hr05_ge
        have h12_c := coeff_mul_at_sum_orderTop hZ05_ge hr05_ge
        rw [show (4 * s + -r : ℤ) = 4 * s - r by omega, hZ05_c, hr05_c] at h12_c
        have h123_c := coeff_mul_at_sum_orderTop h12_ge hr0m5_ge
        rw [show (4 * s - r + -s : ℤ) = 3 * s - r by omega, h12_c, hr0m5_c] at h123_c
        rw [h123_c]
        have hκ_id : (κ1⁻¹) ^ 4 * κ1 = (κ1⁻¹) ^ 3 := by
          calc (κ1⁻¹) ^ 4 * κ1 = (κ1⁻¹) ^ 3 * (κ1⁻¹ * κ1) := by ring
            _ = (κ1⁻¹) ^ 3 := by rw [inv_mul_cancel₀ hκ1_ne, mul_one]
        calc -((κ1⁻¹) ^ 4 * -κ2 * (2 * κ1))
            = 2 * ((κ1⁻¹) ^ 4 * κ1) * κ2 := by ring
          _ = 2 * (κ1⁻¹) ^ 3 * κ2 := by rw [hκ_id]
      refine ⟨?_, ?_⟩
      · rw [hrew, mul_assoc]
        refine (WithTop.coe_le_coe.mpr (by omega : s - r ≤ 0 + (-2 * s + (3 * s - r)))).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge ?_ hZZ_ge))
        rw [HahnSeries.orderTop_single one_ne_zero]
      · rw [hrew, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, show (s - r - -2 * s : ℤ) = 3 * s - r by omega,
            one_mul, hZZ_c]
        calc κ1 ^ 2 * (2 * (κ1⁻¹) ^ 3 * κ2)
            = 2 * (κ1 * κ1⁻¹) ^ 2 * κ1⁻¹ * κ2 := by ring
          _ = 2 * κ1⁻¹ * κ2 := by rw [mul_inv_cancel₀ hκ1_ne, one_pow, mul_one]
    let D_val : κ := (2 : κ) * κ1⁻¹ * κ2
    have hD_ne : D_val ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hκ1_ne)) hκ2_ne
    -- Normalized relative circular components `uP_rel, wP_rel, uM_rel, wM_rel`:
    let uP_rel : LaurentSeries κ := HahnSeries.C (A⁻¹) * uP - 1
    let wP_rel : LaurentSeries κ := HahnSeries.C (C⁻¹) * wP - 1
    let uM_rel : LaurentSeries κ := HahnSeries.C (a⁻¹) * HahnSeries.single (-2 * s) 1 * uM - 1
    let wM_rel : LaurentSeries κ := HahnSeries.C (c⁻¹) * HahnSeries.single (-2 * s) 1 * wM - 1
    let Δ_plus : LaurentSeries κ := uP_rel - wP_rel
    let Δ_minus : LaurentSeries κ := uM_rel - wM_rel
    have huM_s : ((2 * s : ℤ) : WithTop ℤ) ≤ uM.orderTop := by rw [← hs1]; exact huM_ge
    have hwM_s : ((2 * s : ℤ) : WithTop ℤ) ≤ wM.orderTop := by rw [← hs3]; exact hwM_ge
    have huP_rel_1 : ((1 : ℤ) : WithTop ℤ) ≤ uP_rel.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤ uP_rel.orderTop :=
        orderTop_sub_ge
          (by rw [show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (orderTop_C_nonneg _) huP_nn)
          (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)
      refine succ_le_orderTop_of_coeff_eq_zero h0 ?_
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          inv_mul_cancel₀ hA_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have hwP_rel_1 : ((1 : ℤ) : WithTop ℤ) ≤ wP_rel.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤ wP_rel.orderTop :=
        orderTop_sub_ge
          (by rw [show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (orderTop_C_nonneg _) hwP_nn)
          (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)
      refine succ_le_orderTop_of_coeff_eq_zero h0 ?_
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          inv_mul_cancel₀ hC_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have huM_rel_1 : ((1 : ℤ) : WithTop ℤ) ≤ uM_rel.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (a⁻¹) * HahnSeries.single (-2 * s) 1 * uM).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) huM_s)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - -2 * s : ℤ) = 2 * s by omega, one_mul,
          inv_mul_cancel₀ ha_ne', ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have hwM_rel_1 : ((1 : ℤ) : WithTop ℤ) ≤ wM_rel.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (c⁻¹) * HahnSeries.single (-2 * s) 1 * wM).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hwM_s)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - -2 * s : ℤ) = 2 * s by omega, one_mul,
          inv_mul_cancel₀ hc_ne', ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have hδ0_prod : 1 + δ0 = (1 + uP_rel) * (1 + uM_rel) := by
      dsimp only [δ0, uP_rel, uM_rel]
      rw [M.ZL_eq_qP_sub_mul_qM_sub 0]
      change 1 + (HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * (uP * uM) - 1) = _
      have hc_id : (HahnSeries.C (κ1 ^ 2) : LaurentSeries κ) =
          HahnSeries.C (A⁻¹) * HahnSeries.C (a⁻¹) := by
        rw [← map_mul]; congr 1
        have h1 : A⁻¹ * a⁻¹ * (A * a) = (A⁻¹ * A) * (a⁻¹ * a) := by ring
        rw [inv_mul_cancel₀ hA_ne, inv_mul_cancel₀ ha_ne', one_mul] at h1
        apply mul_right_cancel₀ (mul_ne_zero (show A ≠ 0 from hA_ne) ha_ne')
        rw [h1, ha_c]
        calc κ1 ^ 2 * (A * ((κ1⁻¹) ^ 2 * A⁻¹))
            = (A * A⁻¹) * (κ1 * κ1⁻¹) ^ 2 := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hκ1_ne]; ring
      rw [hc_id]; ring
    have hδ5_prod : 1 + δ5 = (1 + wP_rel) * (1 + wM_rel) := by
      dsimp only [δ5, wP_rel, wM_rel]
      rw [M.ZL_eq_qP_sub_mul_qM_sub 5]
      change 1 + (HahnSeries.C (κ1 ^ 2) * HahnSeries.single (-2 * s) 1 * (wP * wM) - 1) = _
      have hc_id : (HahnSeries.C (κ1 ^ 2) : LaurentSeries κ) =
          HahnSeries.C (C⁻¹) * HahnSeries.C (c⁻¹) := by
        rw [← map_mul]; congr 1
        have h1 : C⁻¹ * c⁻¹ * (C * c) = (C⁻¹ * C) * (c⁻¹ * c) := by ring
        rw [inv_mul_cancel₀ hC_ne, inv_mul_cancel₀ hc_ne', one_mul] at h1
        apply mul_right_cancel₀ (mul_ne_zero (show C ≠ 0 from hC_ne) hc_ne')
        rw [h1, hc_c]
        calc κ1 ^ 2 * (C * ((κ1⁻¹) ^ 2 * C⁻¹))
            = (C * C⁻¹) * (κ1 * κ1⁻¹) ^ 2 := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hC_ne, mul_inv_cancel₀ hκ1_ne]; ring
      rw [hc_id]; ring
    have hΔ_decomp : Δ = Δ_plus + Δ_minus + (uP_rel * uM_rel - wP_rel * wM_rel) := by
      dsimp only [Δ, Δ_plus, Δ_minus]
      linear_combination hδ0_prod - hδ5_prod
    -- Plus accelerations give `1 ≤ h_z := 2 * m_t - 3 * s` and exact `-3 * s` order:
    have hr0_3 := hr_pow3 0; have hr3_3 := hr_pow3 3; have hr5_3 := hr_pow3 5
    change (((-3 * s1 : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3).orderTop) ∧
      ((M.r 0) ^ 3).coeff (-3 * s1) = κ1 ^ 3 at hr0_3
    change (((-3 * r : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
      ((M.r 3) ^ 3).coeff (-3 * r) = κ2 ^ 3 at hr3_3
    change (((-3 * s3 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop) ∧
      ((M.r 5) ^ 3).coeff (-3 * s3) = κ3 ^ 3 at hr5_3
    rw [hs1] at hr0_3
    rw [hs3, hκ3_eq] at hr5_3
    have hr5_3_c : ((M.r 5) ^ 3).coeff (-3 * s) = -κ1 ^ 3 := by rw [hr5_3.2]; ring
    have hDt_uP_ord : (((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop) ∧
        (M.Dt (M.Dt uP)).coeff (-3 * s) = -2 * κ1 ^ 3 * A := by
      have hrem : ((-r : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * vP + EuP).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hEuP)
        exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -r ≤ -3 * s2 + 2 * s2)).trans
          (orderTop_mul_ge hr3_3.1 hvP_ge)
      have hdom_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uP).orderTop := by
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ (0 + -3 * s) + 0)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huP_nn)
      have hdom_c : (-2 * (M.r 0) ^ 3 * uP).coeff (-3 * s) = -2 * κ1 ^ 3 * A := by
        have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huP_nn
        rw [add_zero, hr0_3.2] at hcm
        rw [show -2 * (M.r 0) ^ 3 * uP = HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uP) by
              rw [← hneg2]; ring,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
        ring
      refine ⟨?_, ?_⟩
      · rw [hNP_u, add_assoc]; exact orderTop_add_ge hdom_ge
          ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -r)).trans hrem)
      · rw [hNP_u, add_assoc, HahnSeries.coeff_add, hdom_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -r)).trans_le hrem), add_zero]
    have hDt_wP_ord : (((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop) ∧
        (M.Dt (M.Dt wP)).coeff (-3 * s) = 2 * κ1 ^ 3 * C := by
      have hrem : ((-r : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * vP + EwP).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hEwP)
        exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -r ≤ -3 * s2 + 2 * s2)).trans
          (orderTop_mul_ge hr3_3.1 hvP_ge)
      have hdom_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 5) ^ 3 * wP).orderTop := by
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ (0 + -3 * s) + 0)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwP_nn)
      have hdom_c : (-2 * (M.r 5) ^ 3 * wP).coeff (-3 * s) = 2 * κ1 ^ 3 * C := by
        have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwP_nn
        rw [add_zero, hr5_3_c] at hcm
        rw [show -2 * (M.r 5) ^ 3 * wP = HahnSeries.C (-2 : κ) * ((M.r 5) ^ 3 * wP) by
              rw [← hneg2]; ring,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
        ring
      refine ⟨?_, ?_⟩
      · rw [hNP_w, show (M.r 3) ^ 3 * vP - 2 * (M.r 5) ^ 3 * wP + EwP =
            -2 * (M.r 5) ^ 3 * wP + ((M.r 3) ^ 3 * vP + EwP) by ring]
        exact orderTop_add_ge hdom_ge
          ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -r)).trans hrem)
      · rw [hNP_w, show (M.r 3) ^ 3 * vP - 2 * (M.r 5) ^ 3 * wP + EwP =
            -2 * (M.r 5) ^ 3 * wP + ((M.r 3) ^ 3 * vP + EwP) by ring,
            HahnSeries.coeff_add, hdom_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -r)).trans_le hrem), add_zero]
    let hz_exp : ℤ := 2 * M.m_t - 3 * s
    have hhz_pos : 1 ≤ hz_exp := by
      have h1 := M.orderTop_Dt_sq_of_nonneg huP_nn
      have hne : (M.Dt (M.Dt uP)).coeff (-3 * s) ≠ 0 := by
        rw [hDt_uP_ord.2]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ1_ne)) hA_ne
      by_contra hle
      exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp [hz_exp] at hle; omega : -3 * s < 1 - 2 * M.m_t)).trans_le h1))
    -- Now branch on `2 * s = M.m_t` (`p = 1`) vs `2 * s ≠ M.m_t` (`p ≠ 1`):
    by_cases hp1 : 2 * s = M.m_t
    · -- Subcase 2a: `2 * s = M.m_t`, so `hz_exp = s`, `1 ≤ 2 * r < 2 * s = M.m_t`!
      have hhz_s : hz_exp = s := by dsimp [hz_exp]; omega
      have huP_rel_s : ((s : ℤ) : WithTop ℤ) ≤ uP_rel.orderTop := by
        have h1 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := hz_exp) huP_nn
          (by rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega]; exact hDt_uP_ord.1)).1
        rw [hhz_s, min_eq_left (by omega : s ≤ M.m_t)] at h1
        have hrew : uP_rel = HahnSeries.C (A⁻¹) * (uP - HahnSeries.C (uP.coeff 0)) := by
          change HahnSeries.C (A⁻¹) * uP - 1 = HahnSeries.C (A⁻¹) * (uP - HahnSeries.C A)
          symm; rw [mul_sub, ← map_mul, inv_mul_cancel₀ hA_ne, map_one]
        rw [hrew, show (s : ℤ) = 0 + s by omega]
        exact orderTop_mul_ge (orderTop_C_nonneg _) h1
      have hwP_rel_s : ((s : ℤ) : WithTop ℤ) ≤ wP_rel.orderTop := by
        have h1 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := hz_exp) hwP_nn
          (by rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega]; exact hDt_wP_ord.1)).1
        rw [hhz_s, min_eq_left (by omega : s ≤ M.m_t)] at h1
        have hrew : wP_rel = HahnSeries.C (C⁻¹) * (wP - HahnSeries.C (wP.coeff 0)) := by
          change HahnSeries.C (C⁻¹) * wP - 1 = HahnSeries.C (C⁻¹) * (wP - HahnSeries.C C)
          symm; rw [mul_sub, ← map_mul, inv_mul_cancel₀ hC_ne, map_one]
        rw [hrew, show (s : ℤ) = 0 + s by omega]
        exact orderTop_mul_ge (orderTop_C_nonneg _) h1
      -- `Dt^2 vP` has exact order `2 * r - 4 * s`:
      obtain ⟨hlhs_vP_ge, hlhs_vP_c⟩ := M.Dt_sq_orderTop_and_coeff hvP_ge
      have hvP_idx : 2 * r - 2 * M.m_t = 2 * r - 4 * s := by omega
      change _ ≤ (M.Dt (M.Dt vP)).orderTop at hlhs_vP_ge
      change (M.Dt (M.Dt vP)).coeff (2 * r - 2 * M.m_t) = _ at hlhs_vP_c
      rw [hvP_idx] at hlhs_vP_ge hlhs_vP_c
      have hlhs_vP_ne : (M.Dt (M.Dt vP)).coeff (2 * r - 4 * s) ≠ 0 := by
        rw [hlhs_vP_c]
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
            (Int.cast_ne_zero.mpr (by omega))) hb_ne'
      have hvP_mid_rem : ((-r : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 3) ^ 3 * vP + EvP).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hEvP)
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -r ≤ (0 + -3 * s2) + 2 * s2)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr3_3.1) hvP_ge)
      have hvP_out_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤
          ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP).orderTop :=
        orderTop_add_ge
          (by rw [show (-3 * s : ℤ) = -3 * s + 0 by omega]; exact orderTop_mul_ge hr0_3.1 huP_nn)
          (by rw [show (-3 * s : ℤ) = -3 * s + 0 by omega]; exact orderTop_mul_ge hr5_3.1 hwP_nn)
      have hvP_rhs_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vP)).orderTop := by
        rw [hNP_v, show (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP =
            ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP) + (-2 * (M.r 3) ^ 3 * vP + EvP) by ring]
        exact orderTop_add_ge hvP_out_ge
          ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -r)).trans hvP_mid_rem)
      have hvP_rhs_c : (M.Dt (M.Dt vP)).coeff (-3 * s) = κ1 ^ 3 * (A - C) := by
        have hc0 : ((M.r 0) ^ 3 * uP).coeff (-3 * s) = κ1 ^ 3 * A := by
          have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huP_nn
          rw [add_zero, hr0_3.2] at hcm; exact hcm
        have hc5 : ((M.r 5) ^ 3 * wP).coeff (-3 * s) = -κ1 ^ 3 * C := by
          have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwP_nn
          rw [add_zero, hr5_3_c] at hcm; exact hcm
        rw [hNP_v, show (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP =
            ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP) + (-2 * (M.r 3) ^ 3 * vP + EvP) by ring,
            HahnSeries.coeff_add, HahnSeries.coeff_add, hc0, hc5,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -r)).trans_le hvP_mid_rem), add_zero]
        ring
      -- `2 * r < s` impossible:
      have h2r_ge_s : s ≤ 2 * r := by
        by_contra hlt
        exact hlhs_vP_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : 2 * r - 4 * s < -3 * s)).trans_le hvP_rhs_ge))
      -- Compare `2 * r > s` vs `2 * r = s`:
      rcases lt_or_eq_of_le h2r_ge_s with h2r_gt | h2r_eq
      · -- `2 * r > s` (`q > 1/2`): `A = C`, `a = c`, `3 * s ≤ (uM - wM).orderTop`, `s ≤ Δ.orderTop`, contradiction!
        have hrhs0 : (M.Dt (M.Dt vP)).coeff (-3 * s) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 2 * r - 4 * s)).trans_le hlhs_vP_ge)
        rw [hvP_rhs_c] at hrhs0
        have hAC : A = C := sub_eq_zero.mp ((mul_eq_zero.mp hrhs0).resolve_left (pow_ne_zero 3 hκ1_ne))
        have hac : a = c := mul_left_cancel₀ (show A ≠ 0 from hA_ne) (by rw [hAa_Cc, hAC])
        let g : LaurentSeries κ := uM - wM
        have hg_2s1 : ((2 * s + 1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
          refine succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge huM_s hwM_s) ?_
          dsimp only [g]; rw [HahnSeries.coeff_sub]; change a - c = 0; rw [hac, sub_self]
        have hDt2_g_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt g)).orderTop := by
          have hrew : M.Dt (M.Dt g) =
              HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uM) -
                HahnSeries.C (-2 : κ) * ((M.r 5) ^ 3 * wM) + (EuM - EwM) := by
            dsimp only [g]; rw [M.Dt_sub, M.Dt_sub, hNM_u, hNM_w, ← hneg2]; ring
          rw [hrew]
          refine orderTop_add_ge (orderTop_sub_ge ?_ ?_)
            ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans (orderTop_sub_ge hEuM hEwM))
          · exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr0_3.1 huM_s))
          · exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr5_3.1 hwM_s))
        have hg_3s : ((3 * s : ℤ) : WithTop ℤ) ≤ g.orderTop := by
          have hg_nn : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop :=
            (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2 * s + 1)).trans hg_2s1
          have h2 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := 3 * s) hg_nn
            (by rw [show 3 * s - 2 * M.m_t = -s by omega]; exact hDt2_g_ge)).2
          dsimp only at h2
          have hc0 : g.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s + 1)).trans_le hg_2s1)
          have hcmt : (g - HahnSeries.C (g.coeff 0)).coeff M.m_t = 0 := by
            rw [hc0, map_zero, sub_zero, ← hp1]
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : 2 * s < 2 * s + 1)).trans_le hg_2s1)
          rw [hcmt, zero_mul, hc0, map_zero, sub_zero, zero_mul, sub_zero] at h2
          exact h2
        have hΔm_s : ((s : ℤ) : WithTop ℤ) ≤ Δ_minus.orderTop := by
          have hrew : Δ_minus = HahnSeries.C (a⁻¹) * (HahnSeries.single (-2 * s) 1 * g) := by
            dsimp only [Δ_minus, uM_rel, wM_rel, g]; rw [hac]; ring
          rw [hrew]
          refine (WithTop.coe_le_coe.mpr (by omega : s ≤ 0 + (-2 * s + 3 * s))).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge ?_ hg_3s))
          rw [HahnSeries.orderTop_single one_ne_zero]
        have hΔ_s : ((s : ℤ) : WithTop ℤ) ≤ Δ.orderTop := by
          rw [hΔ_decomp]
          refine orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge huP_rel_s hwP_rel_s) hΔm_s) ?_
          refine orderTop_sub_ge ?_ ?_
          · exact (WithTop.coe_le_coe.mpr (by omega : s ≤ s + 1)).trans
              (orderTop_mul_ge huP_rel_s huM_rel_1)
          · exact (WithTop.coe_le_coe.mpr (by omega : s ≤ s + 1)).trans
              (orderTop_mul_ge hwP_rel_s hwM_rel_1)
        have hΔ_zero := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : s - r < s)).trans_le hΔ_s)
        rw [hΔ_ord.2] at hΔ_zero
        exact hD_ne hΔ_zero
      · -- `2 * r = s` (`q = 1/2`, `s = 2 * r`, `m_t = 4 * r`, `e_z = r`):
        have hs_eq : s = 2 * r := h2r_eq
        have hmt_eq : M.m_t = 4 * r := by omega
        -- `Dt^2 vP` at `2 * r - 4 * s = -3 * s = -6 * r`:
        have hvP_bal : M.T_0 ^ 2 * (((2 * r : ℤ) : κ)) * (((2 * r - M.m_t : ℤ) : κ)) * b =
            κ1 ^ 3 * (A - C) := by
          have hidx : 2 * r - 4 * s = -3 * s := by omega
          rw [hidx, hvP_rhs_c] at hlhs_vP_c
          exact hlhs_vP_c.symm
        -- `g := C(a⁻¹) * uM - C(c⁻¹) * wM` has `4 * r + 1 ≤ g.orderTop` and
        -- `Dt^2 g = C(a⁻¹ - c⁻¹) * (r_3^3 * vM) + O(z^{-2 r})`:
        let g : LaurentSeries κ := HahnSeries.C (a⁻¹) * uM - HahnSeries.C (c⁻¹) * wM
        have hg_4r1 : ((2 * s + 1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
          have h0 : ((2 * s : ℤ) : WithTop ℤ) ≤ g.orderTop :=
            orderTop_sub_ge
              (by rw [show (2 * s : ℤ) = 0 + 2 * s by omega]; exact orderTop_mul_ge (orderTop_C_nonneg _) huM_s)
              (by rw [show (2 * s : ℤ) = 0 + 2 * s by omega]; exact orderTop_mul_ge (orderTop_C_nonneg _) hwM_s)
          refine succ_le_orderTop_of_coeff_eq_zero h0 ?_
          dsimp only [g]
          rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.C_apply,
              HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_zero_mul]
          change a⁻¹ * a - c⁻¹ * c = 0
          rw [inv_mul_cancel₀ ha_ne', inv_mul_cancel₀ hc_ne', sub_self]
        have hDt2_g : (((-3 * r : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt g)).orderTop) ∧
            (M.Dt (M.Dt g)).coeff (-3 * r) = (a⁻¹ - c⁻¹) * κ2 ^ 3 * B := by
          have hrew : M.Dt (M.Dt g) =
              HahnSeries.C (a⁻¹ - c⁻¹) * ((M.r 3) ^ 3 * vM) +
              (HahnSeries.C (-2 * a⁻¹) * ((M.r 0) ^ 3 * uM) -
                HahnSeries.C (-2 * c⁻¹) * ((M.r 5) ^ 3 * wM) +
                (HahnSeries.C (a⁻¹) * EuM - HahnSeries.C (c⁻¹) * EwM)) := by
            dsimp only [g]
            rw [M.Dt_sub, M.Dt_sub, M.Dt_C_mul, M.Dt_C_mul, M.Dt_C_mul, M.Dt_C_mul,
                hNM_u, hNM_w, map_sub, map_mul, map_mul, ← hneg2]
            ring
          have hrem_g : ((-s : ℤ) : WithTop ℤ) ≤
              (HahnSeries.C (-2 * a⁻¹) * ((M.r 0) ^ 3 * uM) -
                HahnSeries.C (-2 * c⁻¹) * ((M.r 5) ^ 3 * wM) +
                (HahnSeries.C (a⁻¹) * EuM - HahnSeries.C (c⁻¹) * EwM)).orderTop := by
            refine orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_
            · exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
                (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr0_3.1 huM_s))
            · exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
                (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr5_3.1 hwM_s))
            · refine orderTop_sub_ge
                ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + 0)).trans
                  (orderTop_mul_ge (orderTop_C_nonneg _) hEuM))
                ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + 0)).trans
                  (orderTop_mul_ge (orderTop_C_nonneg _) hEwM))
          have hdom_g_ge : ((-3 * r : ℤ) : WithTop ℤ) ≤
              (HahnSeries.C (a⁻¹ - c⁻¹) * ((M.r 3) ^ 3 * vM)).orderTop := by
            exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -3 * r ≤ 0 + (-3 * s2 + 0))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr3_3.1 hvM_nn))
          have hdom_g_c : (HahnSeries.C (a⁻¹ - c⁻¹) * ((M.r 3) ^ 3 * vM)).coeff (-3 * r) =
              (a⁻¹ - c⁻¹) * κ2 ^ 3 * B := by
            have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hvM_nn
            rw [add_zero, hr3_3.2] at hcm
            rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
            change (a⁻¹ - c⁻¹) * ((M.r 3) ^ 3 * vM).coeff (-3 * s2) = _
            rw [hcm]; ring
          refine ⟨?_, ?_⟩
          · rw [hrew]
            exact orderTop_add_ge hdom_g_ge
              ((WithTop.coe_le_coe.mpr (by omega : -3 * r ≤ -s)).trans hrem_g)
          · rw [hrew, HahnSeries.coeff_add, hdom_g_c,
                HahnSeries.coeff_eq_zero_of_lt_orderTop
                  ((WithTop.coe_lt_coe.mpr (by omega : -3 * r < -s)).trans_le hrem_g), add_zero]
        have hg_5r : ((5 * r : ℤ) : WithTop ℤ) ≤ g.orderTop := by
          have hg_nn : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop :=
            (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2 * s + 1)).trans hg_4r1
          have h2 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := 5 * r) hg_nn
            (by rw [show 5 * r - 2 * M.m_t = -3 * r by omega]; exact hDt2_g.1)).2
          dsimp only at h2
          have hc0 : g.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s + 1)).trans_le hg_4r1)
          have hcmt : (g - HahnSeries.C (g.coeff 0)).coeff M.m_t = 0 := by
            rw [hc0, map_zero, sub_zero, ← hp1]
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : 2 * s < 2 * s + 1)).trans_le hg_4r1)
          rw [hcmt, zero_mul, hc0, map_zero, sub_zero, zero_mul, sub_zero] at h2
          exact h2
        obtain ⟨_, hlhs_g_c⟩ := M.Dt_sq_orderTop_and_coeff hg_5r
        rw [show 5 * r - 2 * M.m_t = -3 * r by omega, hDt2_g.2] at hlhs_g_c
        -- `Δ_minus = single (-2 * s) 1 * g` has `r ≤ orderTop` and `.coeff r = g.coeff (5 * r)`:
        have hΔm_rew : Δ_minus = HahnSeries.single (-2 * s) 1 * g := by
          dsimp only [Δ_minus, uM_rel, wM_rel, g]; ring
        have hΔ_r_eq : Δ.coeff r = g.coeff (5 * r) := by
          have hrem_Δ : ((2 * r : ℤ) : WithTop ℤ) ≤
              (Δ_plus + (uP_rel * uM_rel - wP_rel * wM_rel)).orderTop := by
            rw [← hs_eq]
            refine orderTop_add_ge (orderTop_sub_ge huP_rel_s hwP_rel_s)
              (orderTop_sub_ge
                ((WithTop.coe_le_coe.mpr (by omega : s ≤ s + 1)).trans
                  (orderTop_mul_ge huP_rel_s huM_rel_1))
                ((WithTop.coe_le_coe.mpr (by omega : s ≤ s + 1)).trans
                  (orderTop_mul_ge hwP_rel_s hwM_rel_1)))
          rw [hΔ_decomp, show Δ_plus + Δ_minus + (uP_rel * uM_rel - wP_rel * wM_rel) =
              Δ_minus + (Δ_plus + (uP_rel * uM_rel - wP_rel * wM_rel)) by ring,
              HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : r < 2 * r)).trans_le hrem_Δ), add_zero,
              hΔm_rew, HahnSeries.coeff_single_mul,
              show (r - -2 * s : ℤ) = 5 * r by omega, one_mul]
        have hΔ_r_D : Δ.coeff r = (2 : κ) * κ1⁻¹ * κ2 := by
          have hc := hΔ_ord.2; rw [show s - r = r by omega] at hc; exact hc
        rw [hΔ_r_D] at hΔ_r_eq
        -- Now combine `hlhs_g_c`, `hvP_bal`, `ha_c`, `hc_c`, `hb_c`:
        have hainv_sub : a⁻¹ - c⁻¹ = κ1 ^ 2 * (A - C) := by
          rw [ha_c, hc_c, mul_inv, mul_inv, inv_inv, inv_inv, ← inv_pow, inv_inv]
          ring
        have hBb_κ2 : κ2 ^ 3 * B * b = κ2 := by
          rw [hb_c]
          calc κ2 ^ 3 * B * ((κ2⁻¹) ^ 2 * B⁻¹)
              = (κ2 * κ2⁻¹) ^ 2 * κ2 * (B * B⁻¹) := by ring
            _ = κ2 := by rw [mul_inv_cancel₀ hκ2_ne, mul_inv_cancel₀ hB_ne]; ring
        rw [← hΔ_r_eq, hainv_sub, hmt_eq] at hlhs_g_c
        rw [hmt_eq] at hvP_bal
        have hκ1_inv : κ1 * κ1⁻¹ = 1 := mul_inv_cancel₀ hκ1_ne
        have h14 : (14 : κ) * M.T_0 ^ 2 * ((r : ℤ) : κ) ^ 2 * κ2 = 0 := by
          push_cast at hlhs_g_c hvP_bal
          linear_combination
            -κ1 * hlhs_g_c - (κ2 ^ 3 * B) * hvP_bal -
            ((10 : κ) * M.T_0 ^ 2 * ((r : ℤ) : κ) ^ 2 * κ2) * hκ1_inv -
            ((4 : κ) * M.T_0 ^ 2 * ((r : ℤ) : κ) ^ 2) * hBb_κ2
        exact mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (by norm_num : (14 : κ) ≠ 0) (pow_ne_zero 2 M.T_0_ne_zero))
            (pow_ne_zero 2 (Int.cast_ne_zero.mpr (by omega))))
          hκ2_ne h14
    · -- Subcases 2b & 2c: `2 * s ≠ M.m_t` (`p ≠ 1`):
      -- `Dt^2 uM` and `Dt^2 wM` have order `2 * s - 2 * m_t < -s` matched by `r_3^3 * vM` at `-3 * r`:
      obtain ⟨hlhs_uM_ge, hlhs_uM_c⟩ := M.Dt_sq_orderTop_and_coeff huM_s
      obtain ⟨hlhs_wM_ge, hlhs_wM_c⟩ := M.Dt_sq_orderTop_and_coeff hwM_s
      have hlhs_uM_ne : (M.Dt (M.Dt uM)).coeff (2 * s - 2 * M.m_t) ≠ 0 := by
        rw [hlhs_uM_c]
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
            (Int.cast_ne_zero.mpr (by omega))) ha_ne'
      have h2s_lt_ms : 2 * s - 2 * M.m_t < -s := by omega
      have hrem_uM : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uM + EuM).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hEuM)
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huM_s)
      have hrem_wM : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 5) ^ 3 * wM + EwM).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hEwM)
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr5_3.1) hwM_s)
      have hmid_ge : ((-3 * r : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * vM).orderTop := by
        exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -3 * r ≤ -3 * s2 + 0)).trans
          (orderTop_mul_ge hr3_3.1 hvM_nn)
      have hmid_c : ((M.r 3) ^ 3 * vM).coeff (-3 * r) = κ2 ^ 3 * B := by
        have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hvM_nn
        rw [add_zero, hr3_3.2] at hcm; exact hcm
      have h_3r_lt_s : -3 * r < -s := by
        by_contra hge
        have hrhs_s : ((-s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
          rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM =
              (M.r 3) ^ 3 * vM + (-2 * (M.r 0) ^ 3 * uM + EuM) by ring]
          exact orderTop_add_ge
            ((WithTop.coe_le_coe.mpr (by omega : -s ≤ -3 * r)).trans hmid_ge) hrem_uM
        exact hlhs_uM_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr h2s_lt_ms).trans_le hrhs_s))
      have hrhs_uM_ge : ((-3 * r : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
        rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM =
            (M.r 3) ^ 3 * vM + (-2 * (M.r 0) ^ 3 * uM + EuM) by ring]
        exact orderTop_add_ge hmid_ge
          ((WithTop.coe_le_coe.mpr h_3r_lt_s.le).trans hrem_uM)
      have hrhs_uM_c : (M.Dt (M.Dt uM)).coeff (-3 * r) = κ2 ^ 3 * B := by
        rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * vM + EuM =
            (M.r 3) ^ 3 * vM + (-2 * (M.r 0) ^ 3 * uM + EuM) by ring,
            HahnSeries.coeff_add, hmid_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr h_3r_lt_s).trans_le hrem_uM), add_zero]
      have hrhs_wM_c : (M.Dt (M.Dt wM)).coeff (-3 * r) = κ2 ^ 3 * B := by
        rw [hNM_w, show (M.r 3) ^ 3 * vM - 2 * (M.r 5) ^ 3 * wM + EwM =
            (M.r 3) ^ 3 * vM + (-2 * (M.r 5) ^ 3 * wM + EwM) by ring,
            HahnSeries.coeff_add, hmid_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr h_3r_lt_s).trans_le hrem_wM), add_zero]
      have h2s_3r_eq : 2 * s - 2 * M.m_t = -3 * r := by
        apply le_antisymm
        · have hdom_ne : (M.Dt (M.Dt uM)).coeff (-3 * r) ≠ 0 := by
            rw [hrhs_uM_c]; exact mul_ne_zero (pow_ne_zero 3 hκ2_ne) hB_ne
          obtain ⟨_, ho⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hrhs_uM_ge, hdom_ne⟩
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.ne_zero_of_coeff_ne_zero hdom_ne),
              ho, WithTop.coe_le_coe] at hlhs_uM_ge
          exact hlhs_uM_ge
        · by_contra hgt
          exact hlhs_uM_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : 2 * s - 2 * M.m_t < -3 * r)).trans_le hrhs_uM_ge))
      rw [h2s_3r_eq, hrhs_uM_c] at hlhs_uM_c
      rw [h2s_3r_eq, hrhs_wM_c] at hlhs_wM_c
      have hΛ2s_ne : M.T_0 ^ 2 * (((2 * s : ℤ) : κ)) * (((2 * s - M.m_t : ℤ) : κ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))
      have hac : a = c := mul_left_cancel₀ hΛ2s_ne (hlhs_uM_c.symm.trans hlhs_wM_c)
      have hAC : A = C := mul_right_cancel₀ hc_ne' (by rw [← hAa_Cc, hac])
      have hhz_lt_mt : hz_exp < M.m_t := by dsimp [hz_exp]; omega
      -- Both `uP_rel` and `wP_rel` have exact order `hz_exp`:
      have huP_rel_hz : (((hz_exp : ℤ) : WithTop ℤ) ≤ uP_rel.orderTop) ∧
          M.T_0 ^ 2 * ((hz_exp : ℤ) : κ) * (((hz_exp - M.m_t : ℤ) : κ)) * uP_rel.coeff hz_exp =
            -2 * κ1 ^ 3 := by
        have h1 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := hz_exp) huP_nn
          (by rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega]; exact hDt_uP_ord.1)).1
        rw [min_eq_left hhz_lt_mt.le] at h1
        have hrew : uP_rel = HahnSeries.C (A⁻¹) * (uP - HahnSeries.C (uP.coeff 0)) := by
          change HahnSeries.C (A⁻¹) * uP - 1 = HahnSeries.C (A⁻¹) * (uP - HahnSeries.C A)
          symm; rw [mul_sub, ← map_mul, inv_mul_cancel₀ hA_ne, map_one]
        have hge : ((hz_exp : ℤ) : WithTop ℤ) ≤ uP_rel.orderTop := by
          rw [hrew, show hz_exp = 0 + hz_exp by omega]
          exact orderTop_mul_ge (orderTop_C_nonneg _) h1
        obtain ⟨_, hc⟩ := M.Dt_sq_orderTop_and_coeff hge
        have hDt_rew : M.Dt (M.Dt uP_rel) = HahnSeries.C (A⁻¹) * M.Dt (M.Dt uP) := by
          change M.Dt (M.Dt (HahnSeries.C (A⁻¹) * uP - 1)) = _
          rw [M.Dt_sub, M.Dt_one, sub_zero, M.Dt_C_mul, M.Dt_C_mul]
        rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega, hDt_rew,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hDt_uP_ord.2] at hc
        refine ⟨hge, hc.symm.trans ?_⟩
        calc A⁻¹ * (-2 * κ1 ^ 3 * A) = -2 * κ1 ^ 3 * (A⁻¹ * A) := by ring
          _ = -2 * κ1 ^ 3 := by rw [inv_mul_cancel₀ hA_ne, mul_one]
      have hwP_rel_hz : (((hz_exp : ℤ) : WithTop ℤ) ≤ wP_rel.orderTop) ∧
          M.T_0 ^ 2 * ((hz_exp : ℤ) : κ) * (((hz_exp - M.m_t : ℤ) : κ)) * wP_rel.coeff hz_exp =
            2 * κ1 ^ 3 := by
        have h1 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := hz_exp) hwP_nn
          (by rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega]; exact hDt_wP_ord.1)).1
        rw [min_eq_left hhz_lt_mt.le] at h1
        have hrew : wP_rel = HahnSeries.C (C⁻¹) * (wP - HahnSeries.C (wP.coeff 0)) := by
          change HahnSeries.C (C⁻¹) * wP - 1 = HahnSeries.C (C⁻¹) * (wP - HahnSeries.C C)
          symm; rw [mul_sub, ← map_mul, inv_mul_cancel₀ hC_ne, map_one]
        have hge : ((hz_exp : ℤ) : WithTop ℤ) ≤ wP_rel.orderTop := by
          rw [hrew, show hz_exp = 0 + hz_exp by omega]
          exact orderTop_mul_ge (orderTop_C_nonneg _) h1
        obtain ⟨_, hc⟩ := M.Dt_sq_orderTop_and_coeff hge
        have hDt_rew : M.Dt (M.Dt wP_rel) = HahnSeries.C (C⁻¹) * M.Dt (M.Dt wP) := by
          change M.Dt (M.Dt (HahnSeries.C (C⁻¹) * wP - 1)) = _
          rw [M.Dt_sub, M.Dt_one, sub_zero, M.Dt_C_mul, M.Dt_C_mul]
        rw [show hz_exp - 2 * M.m_t = -3 * s by dsimp [hz_exp]; omega, hDt_rew,
            HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hDt_wP_ord.2] at hc
        refine ⟨hge, hc.symm.trans ?_⟩
        calc C⁻¹ * (2 * κ1 ^ 3 * C) = 2 * κ1 ^ 3 * (C⁻¹ * C) := by ring
          _ = 2 * κ1 ^ 3 := by rw [inv_mul_cancel₀ hC_ne, mul_one]
      have hΔp_hz : (((hz_exp : ℤ) : WithTop ℤ) ≤ Δ_plus.orderTop) ∧
          M.T_0 ^ 2 * ((hz_exp : ℤ) : κ) * (((hz_exp - M.m_t : ℤ) : κ)) * Δ_plus.coeff hz_exp =
            -4 * κ1 ^ 3 := by
        refine ⟨orderTop_sub_ge huP_rel_hz.1 hwP_rel_hz.1, ?_⟩
        dsimp only [Δ_plus]
        rw [HahnSeries.coeff_sub]; linear_combination huP_rel_hz.2 - hwP_rel_hz.2
      -- Subtracting `Dt^2 wM` from `Dt^2 uM` (`g := uM - wM`, `2 * s + 1 ≤ g.orderTop`) cancels
      -- `r_3^3 * vM`, giving `Dt^2 g` of exact order `-s` (`= 2 * s + hz_exp - 2 * m_t`) with coeff `-4 * κ1^3 * a`:
      let g : LaurentSeries κ := uM - wM
      have hg_2s1 : ((2 * s + 1 : ℤ) : WithTop ℤ) ≤ g.orderTop := by
        refine succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge huM_s hwM_s) ?_
        dsimp only [g]; rw [HahnSeries.coeff_sub]; change a - c = 0; rw [hac, sub_self]
      have hDt2_g : (((-s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt g)).orderTop) ∧
          (M.Dt (M.Dt g)).coeff (-s) = -4 * κ1 ^ 3 * a := by
        have hrew : M.Dt (M.Dt g) =
            (HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uM) -
              HahnSeries.C (-2 : κ) * ((M.r 5) ^ 3 * wM)) + (EuM - EwM) := by
          dsimp only [g]; rw [M.Dt_sub, M.Dt_sub, hNM_u, hNM_w, ← hneg2]; ring
        have hc0 : (HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uM)).coeff (-s) = -2 * κ1 ^ 3 * a := by
          have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huM_s
          rw [show (-3 * s + 2 * s : ℤ) = -s by omega, hr0_3.2] at hcm
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]; ring
        have hc5 : (HahnSeries.C (-2 : κ) * ((M.r 5) ^ 3 * wM)).coeff (-s) = 2 * κ1 ^ 3 * a := by
          have hcm := coeff_mul_at_sum_orderTop hr5_3.1 hwM_s
          rw [show (-3 * s + 2 * s : ℤ) = -s by omega, hr5_3_c] at hcm
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
          change (-2 : κ) * (-κ1 ^ 3 * c) = 2 * κ1 ^ 3 * a
          rw [← hac]; ring
        have hdom : ((-s : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uM) -
              HahnSeries.C (-2 : κ) * ((M.r 5) ^ 3 * wM)).orderTop :=
          orderTop_sub_ge
            ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr0_3.1 huM_s)))
            ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0 + (-3 * s + 2 * s))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge hr5_3.1 hwM_s)))
        refine ⟨?_, ?_⟩
        · rw [hrew]
          exact orderTop_add_ge hdom
            ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans (orderTop_sub_ge hEuM hEwM))
        · rw [hrew, HahnSeries.coeff_add, HahnSeries.coeff_sub, hc0, hc5,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (orderTop_sub_ge hEuM hEwM)),
              add_zero]
          ring
      -- Uniformizer-invariant outer force identity (`A = C`) & quadratic `Δ` remainder bound:
      have huP_A : uP = HahnSeries.C A * (1 + uP_rel) := by
        dsimp only [uP_rel]
        rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hA_ne, map_one, one_mul]
      have hwP_A : wP = HahnSeries.C A * (1 + wP_rel) := by
        dsimp only [wP_rel]
        rw [hAC, add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hC_ne, map_one, one_mul]
      have hout_decomp : (M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP =
          HahnSeries.C A * (((M.r 0) ^ 3 + (M.r 5) ^ 3) + (M.r 0) ^ 3 * Δ_plus +
            ((M.r 0) ^ 3 + (M.r 5) ^ 3) * wP_rel) := by
        conv_lhs => rw [huP_A, hwP_A]
        dsimp only [Δ_plus]; ring
      have hr05_cube : (((-2 * s - r : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3 + (M.r 5) ^ 3).orderTop) ∧
          ((M.r 0) ^ 3 + (M.r 5) ^ 3).coeff (-2 * s - r) = -3 * κ1 ^ 2 * κ2 := by
        have hfac : (M.r 0) ^ 3 + (M.r 5) ^ 3 =
            (M.r 0 + M.r 5) * ((M.r 0) ^ 2 - M.r 0 * M.r 5 + (M.r 5) ^ 2) := by ring
        have hr05_eq : M.r 0 + M.r 5 =
            -M.r 3 + (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) - (M.r 1 + M.r 2 + M.r 4)) := by
          have hs_r := M.hr_sum; rw [Fin.sum_univ_six] at hs_r; linear_combination hs_r
        have hreg_nn : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) - (M.r 1 + M.r 2 + M.r 4)).orderTop :=
          orderTop_sub_ge (orderTop_C_nonneg _)
            (orderTop_add_ge (orderTop_add_ge (hr_nn 1 (by decide)).2 (hr_nn 2 (by decide)).2)
              (hr_nn 4 (by decide)).2)
        have hr3_ge : ((-r : ℤ) : WithTop ℤ) ≤ (M.r 3).orderTop :=
          le_of_eq (by dsimp only [r, s2]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 3),
              (M.order_r_and_coeff 3).1])
        have hr05_ge : ((-r : ℤ) : WithTop ℤ) ≤ (M.r 0 + M.r 5).orderTop := by
          rw [hr05_eq]
          exact orderTop_add_ge (by rwa [orderTop_neg_eq])
            ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hreg_nn)
        have hr05_c : (M.r 0 + M.r 5).coeff (-r) = -κ2 := by
          rw [hr05_eq, HahnSeries.coeff_add, HahnSeries.coeff_neg,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -r < 0)).trans_le hreg_nn), add_zero]
        have hr0_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop := by
          rw [← hs1, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 0),
              (M.order_r_and_coeff 0).1]
        have hr5_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 5).orderTop := by
          rw [← hs3, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 5),
              (M.order_r_and_coeff 5).1]
        have hq_ge : ((-2 * s : ℤ) : WithTop ℤ) ≤
            ((M.r 0) ^ 2 - M.r 0 * M.r 5 + (M.r 5) ^ 2).orderTop := by
          refine orderTop_add_ge (orderTop_sub_ge ?_ ?_) ?_
          · rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr0_ge hr0_ge
          · rw [show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr0_ge hr5_ge
          · rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge hr5_ge hr5_ge
        have hq_c : ((M.r 0) ^ 2 - M.r 0 * M.r 5 + (M.r 5) ^ 2).coeff (-2 * s) = 3 * κ1 ^ 2 := by
          have c0 : (M.r 0).coeff (-s) = κ1 := by dsimp [κ1]; rw [hs1]
          have c5 : (M.r 5).coeff (-s) = -κ1 := by rw [← hκ3_eq]; dsimp [κ3]; rw [hs3]
          have cm00 := coeff_mul_at_sum_orderTop hr0_ge hr0_ge
          have cm05 := coeff_mul_at_sum_orderTop hr0_ge hr5_ge
          have cm55 := coeff_mul_at_sum_orderTop hr5_ge hr5_ge
          rw [show (-s + -s : ℤ) = -2 * s by omega, ← sq, c0] at cm00
          rw [show (-s + -s : ℤ) = -2 * s by omega, c0, c5] at cm05
          rw [show (-s + -s : ℤ) = -2 * s by omega, ← sq, c5] at cm55
          rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, cm00, cm05, cm55]; ring
        refine ⟨?_, ?_⟩
        · rw [hfac, show (-2 * s - r : ℤ) = -r + -2 * s by omega]
          exact orderTop_mul_ge hr05_ge hq_ge
        · have hcm := coeff_mul_at_sum_orderTop hr05_ge hq_ge
          rw [show (-r + -2 * s : ℤ) = -2 * s - r by omega, hr05_c, hq_c] at hcm
          rw [hfac, hcm]; ring
      have hquad_ge : ((hz_exp + 1 : ℤ) : WithTop ℤ) ≤
          (uP_rel * uM_rel - wP_rel * wM_rel).orderTop :=
        orderTop_sub_ge
          (orderTop_mul_ge huP_rel_hz.1 huM_rel_1)
          (orderTop_mul_ge hwP_rel_hz.1 hwM_rel_1)
      have hvP_mid_rem : ((-r : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 3) ^ 3 * vP + EvP).orderTop := by
        refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -r ≤ 0)).trans hEvP)
        rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by dsimp [r]; omega : -r ≤ (0 + -3 * s2) + 2 * s2)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr3_3.1) hvP_ge)
      -- Now split `2 * s < M.m_t` (`p < 1`) vs `2 * s > M.m_t` (`p > 1`):
      rcases lt_or_gt_of_ne hp1 with hp_lt | hp_gt
      · -- Subcase 2c (`2 * s < M.m_t`, `p < 1`): `11 * s = 5 * m_t`, `11 * r = 4 * m_t`!
        have hhz_gt_e : s - r < hz_exp := by dsimp [hz_exp]; omega
        have hhz_gt_lin : M.m_t - 2 * s < hz_exp := by dsimp [hz_exp]; omega
        have hg_nn : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2 * s + 1)).trans hg_2s1
        have hg_lin := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := 2 * s + hz_exp) hg_nn
          (by rw [show 2 * s + hz_exp - 2 * M.m_t = -s by dsimp [hz_exp]; omega]; exact hDt2_g.1)).2
        dsimp only at hg_lin
        have hgc0 : g.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s + 1)).trans_le hg_2s1)
        rw [hgc0, map_zero, sub_zero] at hg_lin
        let α_g : κ := g.coeff M.m_t * (M.t_L.coeff M.m_t)⁻¹
        change ((2 * s + hz_exp : ℤ) : WithTop ℤ) ≤ (g - HahnSeries.C α_g * M.t_L).orderTop at hg_lin
        have hΔm_lin : ((hz_exp : ℤ) : WithTop ℤ) ≤
            (Δ_minus - HahnSeries.C (a⁻¹ * α_g) * (HahnSeries.single (-2 * s) 1 * M.t_L)).orderTop := by
          have hrew : Δ_minus - HahnSeries.C (a⁻¹ * α_g) * (HahnSeries.single (-2 * s) 1 * M.t_L) =
              HahnSeries.C (a⁻¹) * (HahnSeries.single (-2 * s) 1 * (g - HahnSeries.C α_g * M.t_L)) := by
            dsimp only [Δ_minus, uM_rel, wM_rel, g]; rw [hac, map_mul]; ring
          rw [hrew]
          refine (WithTop.coe_le_coe.mpr (by omega : hz_exp ≤ 0 + (-2 * s + (2 * s + hz_exp)))).trans
            (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge ?_ hg_lin))
          rw [HahnSeries.orderTop_single one_ne_zero]
        have huM_rel_e : ((s - r : ℤ) : WithTop ℤ) ≤ Δ_minus.orderTop := by
          have hrew : Δ_minus = Δ - Δ_plus - (uP_rel * uM_rel - wP_rel * wM_rel) := by
            linear_combination -hΔ_decomp
          rw [hrew]
          exact orderTop_sub_ge
            (orderTop_sub_ge hΔ_ord.1 ((WithTop.coe_le_coe.mpr hhz_gt_e.le).trans hΔp_hz.1))
            ((WithTop.coe_le_coe.mpr (by omega : s - r ≤ hz_exp + 1)).trans hquad_ge)
        have hΔm_ce : Δ_minus.coeff (s - r) = D_val := by
          have hrew : Δ_minus = Δ - (Δ_plus + (uP_rel * uM_rel - wP_rel * wM_rel)) := by
            linear_combination -hΔ_decomp
          have hrem_hz : ((hz_exp : ℤ) : WithTop ℤ) ≤
              (Δ_plus + (uP_rel * uM_rel - wP_rel * wM_rel)).orderTop :=
            orderTop_add_ge hΔp_hz.1
              ((WithTop.coe_le_coe.mpr (by omega : hz_exp ≤ hz_exp + 1)).trans hquad_ge)
          rw [hrew, HahnSeries.coeff_sub, hΔ_ord.2,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr hhz_gt_e).trans_le hrem_hz), sub_zero]
        obtain ⟨ht_ne, ht_ord, _⟩ := M.order_t_L
        have ht_ge : ((M.m_t : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne, ht_ord]
        have hlin_eq_e : M.m_t - 2 * s = s - r := by
          have hdiff0 : (Δ_minus - HahnSeries.C (a⁻¹ * α_g) *
              (HahnSeries.single (-2 * s) 1 * M.t_L)).coeff (s - r) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hhz_gt_e).trans_le hΔm_lin)
          rw [HahnSeries.coeff_sub, hΔm_ce, HahnSeries.C_apply,
              HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_mul,
              show (s - r - -2 * s : ℤ) = s - r + 2 * s by omega, one_mul] at hdiff0
          have htc_ne : M.t_L.coeff (s - r + 2 * s) ≠ 0 := fun h0 => by
            rw [h0, mul_zero, sub_zero] at hdiff0; exact hD_ne hdiff0
          have hge_mt : M.m_t ≤ s - r + 2 * s := by
            by_contra hlt
            exact htc_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le ht_ge))
          by_contra hne
          have hlt_e : M.m_t - 2 * s < s - r := by omega
          have hdiff_mt : (Δ_minus - HahnSeries.C (a⁻¹ * α_g) *
              (HahnSeries.single (-2 * s) 1 * M.t_L)).coeff (M.m_t - 2 * s) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hhz_gt_lin).trans_le hΔm_lin)
          have hΔm_0 : Δ_minus.coeff (M.m_t - 2 * s) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr hlt_e).trans_le huM_rel_e)
          rw [HahnSeries.coeff_sub, hΔm_0, zero_sub, HahnSeries.C_apply,
              HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single_mul,
              show (M.m_t - 2 * s - -2 * s : ℤ) = M.m_t by omega, one_mul] at hdiff_mt
          have hα_ne : a⁻¹ * α_g ≠ 0 := fun h0 => by
            rw [h0, zero_mul, sub_zero] at hdiff0; exact hD_ne hdiff0
          have ht_c_ne : M.t_L.coeff M.m_t ≠ 0 := by
            rw [← ht_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
          exact neg_ne_zero.mpr (mul_ne_zero hα_ne ht_c_ne) hdiff_mt
        let k : ℤ := s - r
        have hk_pos : 1 ≤ k := by dsimp [k]; omega
        have hs_5k : s = 5 * k := by dsimp [k]; omega
        have hr_4k : r = 4 * k := by dsimp [k]; omega
        have hmt_11k : M.m_t = 11 * k := by dsimp [k]; omega
        have hhz_7k : hz_exp = 7 * k := by dsimp [hz_exp]; omega
        -- Compare `(M.Dt (M.Dt vP)).coeff (-14 * k)` on both sides:
        obtain ⟨_, hlhs_vP_c⟩ := M.Dt_sq_orderTop_and_coeff hvP_ge
        change (M.Dt (M.Dt vP)).coeff (2 * r - 2 * M.m_t) =
          M.T_0 ^ 2 * (((2 * r : ℤ) : κ)) * (((2 * r - M.m_t : ℤ) : κ)) * b at hlhs_vP_c
        have hidx_v : 2 * r - 2 * M.m_t = -14 * k := by omega
        rw [hidx_v] at hlhs_vP_c
        have hrhs_vP_c : (M.Dt (M.Dt vP)).coeff (-14 * k) = A * (-3 * κ1 ^ 2 * κ2) := by
          have hhi : ((-8 * k : ℤ) : WithTop ℤ) ≤
              ((M.r 0) ^ 3 * Δ_plus + ((M.r 0) ^ 3 + (M.r 5) ^ 3) * wP_rel).orderTop :=
            orderTop_add_ge
              ((WithTop.coe_le_coe.mpr (by omega : -8 * k ≤ -3 * s + hz_exp)).trans
                (orderTop_mul_ge hr0_3.1 hΔp_hz.1))
              ((WithTop.coe_le_coe.mpr (by omega : -8 * k ≤ (-2 * s - r) + hz_exp)).trans
                (orderTop_mul_ge hr05_cube.1 hwP_rel_hz.1))
          rw [hNP_v, show (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP =
              ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP) + (-2 * (M.r 3) ^ 3 * vP + EvP) by ring,
              HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -14 * k < -r)).trans_le hvP_mid_rem),
              add_zero, hout_decomp, add_assoc, HahnSeries.C_apply,
              HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -14 * k < -8 * k)).trans_le hhi),
              add_zero, show (-14 * k : ℤ) = -2 * s - r by omega, hr05_cube.2]
        rw [hrhs_vP_c] at hlhs_vP_c
        have hprod_A : A * a * κ1 ^ 2 = 1 := by
          rw [ha_c]
          calc A * ((κ1⁻¹) ^ 2 * A⁻¹) * κ1 ^ 2
              = (A * A⁻¹) * (κ1 * κ1⁻¹) ^ 2 := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hκ1_ne]; ring
        have hprod_B : B * b * κ2 ^ 2 = 1 := by
          rw [hb_c]
          calc B * ((κ2⁻¹) ^ 2 * B⁻¹) * κ2 ^ 2
              = (B * B⁻¹) * (κ2 * κ2⁻¹) ^ 2 := by ring
            _ = 1 := by rw [mul_inv_cancel₀ hB_ne, mul_inv_cancel₀ hκ2_ne]; ring
        change κ2 ^ 3 * B = M.T_0 ^ 2 * (((2 * s : ℤ) : κ)) * (((2 * s - M.m_t : ℤ) : κ)) * a
          at hlhs_uM_c
        rw [hs_5k, hmt_11k] at hlhs_uM_c
        rw [hr_4k, hmt_11k] at hlhs_vP_c
        push_cast at hlhs_uM_c hlhs_vP_c
        have h54 : (54 : κ) * M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2 * a = 0 := by
          linear_combination
            (a * κ2 ^ 2 * B) * hlhs_vP_c + (3 : κ) * hlhs_uM_c +
            ((3 : κ) * κ2 ^ 3 * B) * hprod_A -
            ((24 : κ) * M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2 * a) * hprod_B
        exact mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (by norm_num : (54 : κ) ≠ 0) (pow_ne_zero 2 M.T_0_ne_zero))
            (pow_ne_zero 2 (Int.cast_ne_zero.mpr (by omega))))
          ha_ne' h54
      · -- Subcase 2b (`2 * s > M.m_t`, `p > 1`): `7 * s = 4 * m_t`, `7 * r = 2 * m_t`!
        have hg_nn : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 2 * s + 1)).trans hg_2s1
        have hg_2sh : ((2 * s + hz_exp : ℤ) : WithTop ℤ) ≤ g.orderTop := by
          have h2 := (M.orderTop_sub_const_linear_of_Dt_sq_ge (N := 2 * s + hz_exp) hg_nn
            (by rw [show 2 * s + hz_exp - 2 * M.m_t = -s by dsimp [hz_exp]; omega]; exact hDt2_g.1)).2
          dsimp only at h2
          have hc0 : g.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s + 1)).trans_le hg_2s1)
          have hcmt : (g - HahnSeries.C (g.coeff 0)).coeff M.m_t = 0 := by
            rw [hc0, map_zero, sub_zero]
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : M.m_t < 2 * s + 1)).trans_le hg_2s1)
          rw [hcmt, zero_mul, hc0, map_zero, sub_zero, zero_mul, sub_zero] at h2
          exact h2
        obtain ⟨_, hlhs_g_c⟩ := M.Dt_sq_orderTop_and_coeff hg_2sh
        rw [show 2 * s + hz_exp - 2 * M.m_t = -s by dsimp [hz_exp]; omega, hDt2_g.2] at hlhs_g_c
        have hΔm_hz : (((hz_exp : ℤ) : WithTop ℤ) ≤ Δ_minus.orderTop) ∧
            M.T_0 ^ 2 * (((2 * s + hz_exp : ℤ) : κ)) * (((2 * s + hz_exp - M.m_t : ℤ) : κ)) *
              Δ_minus.coeff hz_exp = -4 * κ1 ^ 3 := by
          have hrew : Δ_minus = HahnSeries.C (a⁻¹) * (HahnSeries.single (-2 * s) 1 * g) := by
            dsimp only [Δ_minus, uM_rel, wM_rel, g]; rw [hac]; ring
          refine ⟨?_, ?_⟩
          · rw [hrew]
            refine (WithTop.coe_le_coe.mpr (by omega : hz_exp ≤ 0 + (-2 * s + (2 * s + hz_exp)))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge ?_ hg_2sh))
            rw [HahnSeries.orderTop_single one_ne_zero]
          · rw [hrew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
                HahnSeries.coeff_single_mul,
                show (hz_exp - -2 * s : ℤ) = 2 * s + hz_exp by omega, one_mul]
            calc M.T_0 ^ 2 * (((2 * s + hz_exp : ℤ) : κ)) * (((2 * s + hz_exp - M.m_t : ℤ) : κ)) *
                    (a⁻¹ * g.coeff (2 * s + hz_exp))
                = a⁻¹ * (-4 * κ1 ^ 3 * a) := by linear_combination -a⁻¹ * hlhs_g_c
              _ = -4 * κ1 ^ 3 * (a⁻¹ * a) := by ring
              _ = -4 * κ1 ^ 3 := by rw [inv_mul_cancel₀ ha_ne', mul_one]
        have hΔ_ge_hz : ((hz_exp : ℤ) : WithTop ℤ) ≤ Δ.orderTop := by
          rw [hΔ_decomp]
          exact orderTop_add_ge (orderTop_add_ge hΔp_hz.1 hΔm_hz.1)
            ((WithTop.coe_le_coe.mpr (by omega : hz_exp ≤ hz_exp + 1)).trans hquad_ge)
        have hΔ_c_hz : Δ.coeff hz_exp = Δ_plus.coeff hz_exp + Δ_minus.coeff hz_exp := by
          rw [hΔ_decomp, HahnSeries.coeff_add, HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : hz_exp < hz_exp + 1)).trans_le hquad_ge),
              add_zero]
        have hΔ_c_hz_ne : Δ.coeff hz_exp ≠ 0 := by
          intro hc0
          rw [hΔ_c_hz] at hc0
          let lam1 : ℤ := hz_exp * (hz_exp - M.m_t)
          let lam2 : ℤ := (2 * s + hz_exp) * (2 * s + hz_exp - M.m_t)
          have hlam_pos : 0 < lam1 + lam2 := by
            have hid : 10 * (lam1 + lam2) = (10 * s - 6 * M.m_t) ^ 2 + 4 * M.m_t ^ 2 := by
              dsimp only [lam1, lam2, hz_exp]; ring
            have hsq1 : 0 ≤ (10 * s - 6 * M.m_t) ^ 2 := sq_nonneg _
            have hmt1 := M.m_t_ge_one
            have hsq2 : 1 ≤ M.m_t ^ 2 := by
              rw [sq]; exact one_le_mul_of_one_le_of_one_le hmt1 hmt1
            omega
          have h1 : M.T_0 ^ 2 * ((lam1 : ℤ) : κ) * Δ_plus.coeff hz_exp = -4 * κ1 ^ 3 := by
            dsimp only [lam1]; push_cast
            have h := hΔp_hz.2; push_cast at h; linear_combination h
          have h2 : M.T_0 ^ 2 * ((lam2 : ℤ) : κ) * Δ_minus.coeff hz_exp = -4 * κ1 ^ 3 := by
            dsimp only [lam2]; push_cast
            have h := hΔm_hz.2; push_cast at h; linear_combination h
          have hsum_lam : (-4 : κ) * κ1 ^ 3 * (((lam1 + lam2 : ℤ) : κ)) = 0 := by
            push_cast
            linear_combination
              (M.T_0 ^ 2 * ((lam1 : ℤ) : κ) * ((lam2 : ℤ) : κ)) * hc0 -
              ((lam2 : ℤ) : κ) * h1 - ((lam1 : ℤ) : κ) * h2
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ1_ne))
            (Int.cast_ne_zero.mpr (by omega)) hsum_lam
        have he_eq_hz : s - r = hz_exp := by
          obtain ⟨_, ho1⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hΔ_ord.1, by rw [hΔ_ord.2]; exact hD_ne⟩
          obtain ⟨_, ho2⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hΔ_ge_hz, hΔ_c_hz_ne⟩
          exact ho1.symm.trans ho2
        let k : ℤ := M.m_t - 3 * r
        have hk_pos : 1 ≤ k := by dsimp [k, hz_exp] at he_eq_hz ⊢; omega
        have hr_2k : r = 2 * k := by dsimp [k, hz_exp] at he_eq_hz ⊢; omega
        have hs_4k : s = 4 * k := by dsimp [k, hz_exp] at he_eq_hz ⊢; omega
        have hmt_7k : M.m_t = 7 * k := by dsimp [k, hz_exp] at he_eq_hz ⊢; omega
        have hhz_2k : hz_exp = 2 * k := by dsimp [k, hz_exp] at he_eq_hz ⊢; omega
        -- At `hz_exp = 2 * k = s - r`, `Δ_plus.coeff (2 * k) = 3 * κ1⁻¹ * κ2`:
        have hΔp_val : Δ_plus.coeff (2 * k) = 3 * κ1⁻¹ * κ2 := by
          have hsum_D : Δ_plus.coeff (2 * k) + Δ_minus.coeff (2 * k) = 2 * κ1⁻¹ * κ2 := by
            have hc1 := hΔ_c_hz; rw [hhz_2k] at hc1
            have hc2 := hΔ_ord.2; rw [show s - r = 2 * k by omega] at hc2
            exact hc1.symm.trans hc2
          have hp_eq := hΔp_hz.2
          have hm_eq := hΔm_hz.2
          rw [hhz_2k, hmt_7k] at hp_eq
          rw [hs_4k, hhz_2k, hmt_7k] at hm_eq
          push_cast at hp_eq hm_eq
          have h3rel : M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2 *
              ((10 : κ) * Δ_plus.coeff (2 * k) + (30 : κ) * Δ_minus.coeff (2 * k)) = 0 := by
            linear_combination -hp_eq + hm_eq
          have hlin0 : (10 : κ) * Δ_plus.coeff (2 * k) + (30 : κ) * Δ_minus.coeff (2 * k) = 0 :=
            (mul_eq_zero.mp h3rel).resolve_left
              (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero)
                (pow_ne_zero 2 (Int.cast_ne_zero.mpr (by omega))))
          apply mul_left_cancel₀ (by norm_num : (20 : κ) ≠ 0)
          linear_combination (30 : κ) * hsum_D - hlin0
        -- Compare `(M.Dt (M.Dt vP)).coeff (-10 * k)`: LHS `≠ 0`, RHS `= 0`!
        obtain ⟨_, hlhs_vP_c⟩ := M.Dt_sq_orderTop_and_coeff hvP_ge
        change (M.Dt (M.Dt vP)).coeff (2 * r - 2 * M.m_t) =
          M.T_0 ^ 2 * (((2 * r : ℤ) : κ)) * (((2 * r - M.m_t : ℤ) : κ)) * b at hlhs_vP_c
        have hidx_v : 2 * r - 2 * M.m_t = -10 * k := by omega
        rw [hidx_v] at hlhs_vP_c
        have hlhs_vP_ne : (M.Dt (M.Dt vP)).coeff (-10 * k) ≠ 0 := by
          rw [hlhs_vP_c]
          exact mul_ne_zero
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
              (Int.cast_ne_zero.mpr (by omega))) hb_ne'
        have hrhs_vP_0 : (M.Dt (M.Dt vP)).coeff (-10 * k) = 0 := by
          have hhi : ((-8 * k : ℤ) : WithTop ℤ) ≤
              (((M.r 0) ^ 3 + (M.r 5) ^ 3) * wP_rel).orderTop :=
            (WithTop.coe_le_coe.mpr (by omega : -8 * k ≤ (-2 * s - r) + hz_exp)).trans
              (orderTop_mul_ge hr05_cube.1 hwP_rel_hz.1)
          have hr0Δ_c : ((M.r 0) ^ 3 * Δ_plus).coeff (-10 * k) = κ1 ^ 3 * Δ_plus.coeff (2 * k) := by
            have hcm := coeff_mul_at_sum_orderTop hr0_3.1 hΔp_hz.1
            rw [hs_4k, hhz_2k, show (-3 * (4 * k) + 2 * k : ℤ) = -10 * k by omega] at hcm
            have hc3 := hr0_3.2; rw [hs_4k] at hc3
            rw [hcm, hc3]
          rw [hNP_v, show (M.r 0) ^ 3 * uP - 2 * (M.r 3) ^ 3 * vP + (M.r 5) ^ 3 * wP + EvP =
              ((M.r 0) ^ 3 * uP + (M.r 5) ^ 3 * wP) + (-2 * (M.r 3) ^ 3 * vP + EvP) by ring,
              HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -10 * k < -r)).trans_le hvP_mid_rem),
              add_zero, hout_decomp, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_add, HahnSeries.coeff_add,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -10 * k < -8 * k)).trans_le hhi),
              add_zero, hr0Δ_c, show (-10 * k : ℤ) = -2 * s - r by omega, hr05_cube.2]
          rw [hΔp_val]
          have hκ_id : κ1 ^ 3 * κ1⁻¹ = κ1 ^ 2 := by
            calc κ1 ^ 3 * κ1⁻¹ = κ1 ^ 2 * (κ1 * κ1⁻¹) := by ring
              _ = κ1 ^ 2 := by rw [mul_inv_cancel₀ hκ1_ne, mul_one]
          calc A * (-3 * κ1 ^ 2 * κ2 + κ1 ^ 3 * (3 * κ1⁻¹ * κ2))
              = A * (-3 * κ1 ^ 2 * κ2 + 3 * (κ1 ^ 3 * κ1⁻¹) * κ2) := by ring
            _ = 0 := by rw [hκ_id]; ring
        exact hlhs_vP_ne hrhs_vP_0

/-- Full canonical `3`-path exclusion (`edges 0, 3, 5` vanish, `edges 1, 2, 4` have order `0`,
`saari_equal_mass.tex:3603–3714`, `0 sorry`). -/
lemma no_canonical_three_path (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (hn1 : (M.d 1).order = 0) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order) : False := by
  obtain ⟨_, _, _, hiff⟩ := M.limiting_circular_invariants
  dsimp only at hiff
  have hz0' := (hiff 0 (by omega)).mp hz0
  have hn1' := (hiff 1 (by omega)).not.mp (by omega)
  have hn2' := (hiff 2 (by omega)).not.mp (by omega)
  have hz3' := (hiff 3 (by omega)).mp hz3
  have hn4' := (hiff 4 (by omega)).not.mp (by omega)
  have hz5' := (hiff 5 (by omega)).mp hz5
  dsimp [sqDistPair, Matrix.cons_val] at hz0' hn1' hn2' hz3' hn4' hz5'
  push Not at hn1' hn2' hn4'
  have hsub : ∀ {i j : Fin 4},
      (M.qP j - M.qP i).coeff 0 = (M.qP j).coeff 0 - (M.qP i).coeff 0 ∧
      (M.qM j - M.qM i).coeff 0 = (M.qM j).coeff 0 - (M.qM i).coeff 0 :=
    fun {_ _} => ⟨HahnSeries.coeff_sub, HahnSeries.coeff_sub⟩
  rcases hz0' with hP01 | hM01
  · -- `P0 1 = P0 0`: forces `M0 1 ≠ M0 0`, `M0 2 = M0 1` (`P0 2 ≠ P0 1`), `P0 3 = P0 2` (`M0 3 ≠ M0 2`),
    -- so `M.chiralSwap` satisfies `no_canonical_three_path_oriented`!
    have hM01_ne : (M.qM 1).coeff 0 - (M.qM 0).coeff 0 ≠ 0 := fun hM01 => by
      rcases hz3' with hP12 | hM12
      · exact hn1'.1 (by linear_combination hP01 + hP12)
      · exact hn1'.2 (by linear_combination hM01 + hM12)
    have hP12_ne : (M.qP 2).coeff 0 - (M.qP 1).coeff 0 ≠ 0 := fun hP12 =>
      hn1'.1 (by linear_combination hP01 + hP12)
    have hM12 : (M.qM 2).coeff 0 - (M.qM 1).coeff 0 = 0 := hz3'.resolve_left hP12_ne
    have hM23_ne : (M.qM 3).coeff 0 - (M.qM 2).coeff 0 ≠ 0 := fun hM23 =>
      hn4'.2 (by linear_combination hM12 + hM23)
    exact M.chiralSwap.no_canonical_three_path_oriented hz0 hn1 hn2 hz3 hn4 hz5
      (by change (M.qM 1 - M.qM 0).coeff 0 ≠ 0; rw [hsub.2]; exact hM01_ne)
      (by change (M.qP 2 - M.qP 1).coeff 0 ≠ 0; rw [hsub.1]; exact hP12_ne)
      (by change (M.qM 3 - M.qM 2).coeff 0 ≠ 0; rw [hsub.2]; exact hM23_ne)
  · -- `M0 1 = M0 0`: forces `P0 1 ≠ P0 0`, `M0 2 ≠ M0 1` (`P0 2 = P0 1`), `P0 3 ≠ P0 2`!
    have hP01_ne : (M.qP 1).coeff 0 - (M.qP 0).coeff 0 ≠ 0 := fun hP01 => by
      rcases hz3' with hP12 | hM12
      · exact hn1'.1 (by linear_combination hP01 + hP12)
      · exact hn1'.2 (by linear_combination hM01 + hM12)
    have hM12_ne : (M.qM 2).coeff 0 - (M.qM 1).coeff 0 ≠ 0 := fun hM12 =>
      hn1'.2 (by linear_combination hM01 + hM12)
    have hP12 : (M.qP 2).coeff 0 - (M.qP 1).coeff 0 = 0 := hz3'.resolve_right hM12_ne
    have hP23_ne : (M.qP 3).coeff 0 - (M.qP 2).coeff 0 ≠ 0 := fun hP23 =>
      hn4'.1 (by linear_combination hP12 + hP23)
    exact M.no_canonical_three_path_oriented hz0 hn1 hn2 hz3 hn4 hz5
      (by rw [hsub.1]; exact hP01_ne)
      (by rw [hsub.2]; exact hM12_ne)
      (by rw [hsub.1]; exact hP23_ne)

/-! ## 7. Exclusion of the `1`-True-Pair Triangle (`saari_equal_mass.tex:3431–3458`, `0 sorry`) -/

set_option maxHeartbeats 600000 in
/-- Core exclusion of a vanishing triangle `{0, 1, 3}` (`{2, 4, 5}` order `0`) with one true
coincidence `(0, 1)` (`(qP 1 - qP 0)(0) = 0`, `(qM 1 - qM 0)(0) = 0`), `(qP 2 - qP 0)(0) ≠ 0`,
`(qM 2 - qM 0)(0) = 0`, and `(d 3).order ≤ (d 1).order` (`0 sorry`). -/
lemma no_canonical_one_true_pair_triangle_ordered (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0_ne : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hord_31 : (M.d 3).order ≤ (M.d 1).order) : False := by
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let B : κ := vP.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 0)
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have huv_prod : (vP - uP) * (vM - uM) = M.ZL 3 := by
    have hp : vP - uP = M.qP 2 - M.qP 1 := by dsimp [uP, vP]; ring
    have hm : vM - uM = M.qM 2 - M.qM 1 := by dsimp [uM, vM]; ring
    rw [hp, hm]; exact (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have hvM_ne : vM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv_prod; exact M.ZL_ne_zero 1 hv_prod.symm
  have hvuM_ne : vM - uM ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at huv_prod; exact M.ZL_ne_zero 3 huv_prod.symm
  let a := uP.order; let b := uM.order; let c := vM.order
  let s0 := (M.d 0).order; let s1 := (M.d 1).order; let s3 := (M.d 3).order
  have ha_pos : 1 ≤ a := by
    have h1 := succ_le_orderTop_of_coeff_eq_zero huP_nn huP0
    dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at h1
  have hb_pos : 1 ≤ b := by
    have h1 := succ_le_orderTop_of_coeff_eq_zero huM_nn huM0
    dsimp [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at h1
  have hab_2s0 : a + b = 2 * s0 := by
    have h := congrArg HahnSeries.orderTop hu_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0),
        (M.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at h
    exact h
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0_ne⟩
  have hc_2s1 : c = 2 * s1 := by
    have h := congrArg HahnSeries.orderTop hv_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne, hvP_ord0,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 1),
        (M.order_ZL_and_coeff 1).1, ← WithTop.coe_add, zero_add, WithTop.coe_inj] at h
    exact h
  have hvuP_ord0 : (vP - uP) ≠ 0 ∧ (vP - uP).order = 0 := by
    refine order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_sub_ge hvP_nn huP_nn, ?_⟩
    rw [HahnSeries.coeff_sub, huP0, sub_zero]; exact hvP0_ne
  have hvuM_2s3 : (vM - uM).order = 2 * s3 := by
    have h := congrArg HahnSeries.orderTop huv_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hvuP_ord0.1, hvuP_ord0.2,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvuM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 3),
        (M.order_ZL_and_coeff 3).1, ← WithTop.coe_add, zero_add, WithTop.coe_inj] at h
    exact h
  -- Prove `b < c`, `2 * s3 = b`, and `s0 = s1 =: s > s3`:
  have hb_lt_c : b < c := by
    by_contra hge
    have hs1_lt_s0 : s1 < s0 := by omega
    have hs3_lt_s0 : s3 < s0 := lt_of_le_of_lt hord_31 hs1_lt_s0
    apply M.no_unique_maximal_vanishing_edge hz0 (rfl : (M.d 0).order = s0)
    intro e he
    fin_cases e
    · exact absurd rfl he
    · exact hs1_lt_s0
    · change (M.d 2).order < s0; omega
    · exact hs3_lt_s0
    · change (M.d 4).order < s0; omega
    · change (M.d 5).order < s0; omega
  have huM_ge : ((b : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
    dsimp [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
  have hvM_ge : ((c : ℤ) : WithTop ℤ) ≤ vM.orderTop := by
    dsimp [c]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne]
  have h2s3_eq_b : 2 * s3 = b := by
    have hge : ((b : ℤ) : WithTop ℤ) ≤ (vM - uM).orderTop :=
      orderTop_sub_ge ((WithTop.coe_le_coe.mpr hb_lt_c.le).trans hvM_ge) huM_ge
    have hne : (vM - uM).coeff b ≠ 0 := by
      rw [HahnSeries.coeff_sub,
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hb_lt_c).trans_le hvM_ge),
          zero_sub]
      exact neg_ne_zero.mpr (HahnSeries.coeff_order_eq_zero.not.mpr huM_ne)
    exact hvuM_2s3.symm.trans (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hne⟩).2
  have hs0_eq_s1 : s0 = s1 := by
    rcases lt_trichotomy s0 s1 with hlt | heq | hgt
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz1 (rfl : (M.d 1).order = s1)
      intro e he
      fin_cases e
      · exact hlt
      · exact absurd rfl he
      · change (M.d 2).order < s1; omega
      · change s3 < s1; omega
      · change (M.d 4).order < s1; omega
      · change (M.d 5).order < s1; omega
    · exact heq
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz0 (rfl : (M.d 0).order = s0)
      intro e he
      fin_cases e
      · exact absurd rfl he
      · exact hgt
      · change (M.d 2).order < s0; omega
      · change s3 < s0; omega
      · change (M.d 4).order < s0; omega
      · change (M.d 5).order < s0; omega
  let s := s0
  have hs3_lt_s : s3 < s := by omega
  -- Potential cancellation at `-s`: `κ0 + κ1 = 0`:
  let κ0 := (M.r 0).coeff (-s)
  let κ1 := (M.r 1).coeff (-s)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp [κ0, s, s0]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hr_nn : ∀ e ∈ ({2, 4, 5} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop ∧
      ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    intro e he
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, WithTop.coe_le_coe]
      rcases Finset.mem_insert.mp he with rfl | he
      · omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · omega
        · rcases Finset.mem_singleton.mp he with rfl; omega
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    refine ⟨?_, hr1⟩
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hpot_s : κ0 + κ1 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ e ∈ ({2, 4, 5} : Finset (Fin 6)), (M.r e).coeff (-s) = 0 := fun e he =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn e he).2)
    have hr3_0 : (M.r 3).coeff (-s) = 0 := by
      have hge : ((-s3 : ℤ) : WithTop ℤ) ≤ (M.r 3).orderTop :=
        le_of_eq (by dsimp only [s3]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero 3),
            (M.order_r_and_coeff 3).1])
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -s < -s3)).trans_le hge)
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 2 (by decide), ho 4 (by decide), ho 5 (by decide),
      hr3_0, add_zero, hrhs] at hc
    exact hc
  have hκ1_eq : κ1 = -κ0 := by linear_combination hpot_s
  -- Newton difference equations on triangle `(u = q 1 - q 0, v = q 2 - q 0)`:
  have hNewt_tri : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q k).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        M.Dt (M.Dt (q 1 - q 0)) =
          -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
            (M.r 3) ^ 3 * ((q 2 - q 0) - (q 1 - q 0)) + Eu ∧
        M.Dt (M.Dt (q 2 - q 0)) =
          -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) -
            (M.r 3) ^ 3 * ((q 2 - q 0) - (q 1 - q 0)) + Ev := by
    intro q hq hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_23] at h0 h1 h2
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 4, 5} : Finset (Fin 6)) → ∀ x y : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q x - q y)).orderTop := fun e he x y => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_nn e he).1 (orderTop_sub_ge (hq x) (hq y))
    refine ⟨(M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0),
      (M.r 5) ^ 3 * (q 3 - q 2) - (M.r 2) ^ 3 * (q 3 - q 0),
      orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (hterm 5 (by decide) 3 2) (hterm 2 (by decide) 3 0),
      by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring⟩
  obtain ⟨EuP, _, hEuP, _, hNP_u, _⟩ := hNewt_tri M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨EuM, EvM, hEuM, hEvM, hNM_u, hNM_v⟩ := hNewt_tri M.qM M.qM_orderTop_nonneg M.hNewton_minus
  change M.Dt (M.Dt uP) = -2 * (M.r 0) ^ 3 * uP - (M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * (vP - uP) + EuP at hNP_u
  change M.Dt (M.Dt uM) = -2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM at hNM_u
  change M.Dt (M.Dt vM) = -(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM at hNM_v
  have hr_pow3 : ∀ (e : Fin 6),
      (((-3 * (M.d e).order : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * (M.d e).order) = ((M.r e).coeff (-(M.d e).order)) ^ 3 := by
    intro e
    let se := (M.d e).order
    have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * se) = ((M.r e).coeff (-se)) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * se : ℤ) = -2 * se + -se by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
      rw [hcm]; ring
  have hr0_3 := hr_pow3 0; have hr1_3 := hr_pow3 1; have hr3_3 := hr_pow3 3
  change (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3).orderTop) ∧
    ((M.r 0) ^ 3).coeff (-3 * s) = κ0 ^ 3 at hr0_3
  change (((-3 * s1 : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
    ((M.r 1) ^ 3).coeff (-3 * s1) = ((M.r 1).coeff (-s1)) ^ 3 at hr1_3
  rw [← hs0_eq_s1] at hr1_3
  change (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
    ((M.r 1) ^ 3).coeff (-3 * s) = κ1 ^ 3 at hr1_3
  change (((-3 * s3 : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3).orderTop) ∧
    ((M.r 3) ^ 3).coeff (-3 * s3) = ((M.r 3).coeff (-s3)) ^ 3 at hr3_3
  have hr1_3_c : ((M.r 1) ^ 3).coeff (-3 * s) = -κ0 ^ 3 := by rw [hr1_3.2, hκ1_eq]; ring
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  let A_u := uP.coeff a; let C_u := uM.coeff b; let D_v := vM.coeff c
  have hAu_ne : A_u ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr huP_ne
  have hCu_ne : C_u ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr huM_ne
  have hDv_ne : D_v ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hvM_ne
  have hvuM_ge : ((2 * s3 : ℤ) : WithTop ℤ) ≤ (vM - uM).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvuM_ne, hvuM_2s3]
  -- Both `Dt^2 uM` and `Dt^2 vM` have exact order `-3 * s + b`:
  have hDt_uM_dom : (((-3 * s + b : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop) ∧
      (M.Dt (M.Dt uM)).coeff (-3 * s + b) = -2 * κ0 ^ 3 * C_u := by
    have hrem : ((min (-s) (-s3) : ℤ) : WithTop ℤ) ≤
        (-(M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM).orderTop := by
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ 0)).trans hEuM)
      · rw [neg_mul, orderTop_neg_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ -3 * s + c)).trans
          (orderTop_mul_ge hr1_3.1 hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge hr3_3.1 hvuM_ge)
    have hdom_ge : ((-3 * s + b : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * uM).orderTop := by
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + b ≤ (0 + -3 * s) + b)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huM_ge)
    have hdom_c : (-2 * (M.r 0) ^ 3 * uM).coeff (-3 * s + b) = -2 * κ0 ^ 3 * C_u := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
      rw [hr0_3.2] at hcm
      rw [show -2 * (M.r 0) ^ 3 * uM = HahnSeries.C (-2 : κ) * ((M.r 0) ^ 3 * uM) by
            rw [← hneg2]; ring,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
      change (-2 : κ) * ((M.r 0) ^ 3 * uM).coeff (-3 * s + b) = _
      rw [hcm]; dsimp only [C_u]; ring
    refine ⟨?_, ?_⟩
    · rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM =
          -2 * (M.r 0) ^ 3 * uM + (-(M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM) by ring]
      exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s + b ≤ min (-s) (-s3))).trans hrem)
    · rw [hNM_u, show -2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM =
          -2 * (M.r 0) ^ 3 * uM + (-(M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * (vM - uM) + EuM) by ring,
          HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s + b < min (-s) (-s3))).trans_le hrem),
          add_zero]
  have hDt_vM_dom : (((-3 * s + b : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop) ∧
      (M.Dt (M.Dt vM)).coeff (-3 * s + b) = -κ0 ^ 3 * C_u := by
    have hrem : ((min (-s) (-s3) : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ 0)).trans hEvM)
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ (0 + -3 * s) + c)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_3.1) hvM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : min (-s) (-s3) ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge hr3_3.1 hvuM_ge)
    have hdom_ge : ((-3 * s + b : ℤ) : WithTop ℤ) ≤ (-(M.r 0) ^ 3 * uM).orderTop := by
      rw [neg_mul ((M.r 0) ^ 3) uM, orderTop_neg_eq]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + b ≤ -3 * s + b)).trans
        (orderTop_mul_ge hr0_3.1 huM_ge)
    have hdom_c : (-(M.r 0) ^ 3 * uM).coeff (-3 * s + b) = -κ0 ^ 3 * C_u := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 huM_ge
      rw [hr0_3.2] at hcm
      rw [neg_mul, HahnSeries.coeff_neg]
      change -(((M.r 0) ^ 3 * uM).coeff (-3 * s + b)) = _
      rw [hcm]; dsimp only [C_u]; ring
    refine ⟨?_, ?_⟩
    · rw [hNM_v, show -(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM =
          -(M.r 0) ^ 3 * uM + (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM) by ring]
      exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s + b ≤ min (-s) (-s3))).trans hrem)
    · rw [hNM_v, show -(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM =
          -(M.r 0) ^ 3 * uM + (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (vM - uM) + EvM) by ring,
          HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s + b < min (-s) (-s3))).trans_le hrem),
          add_zero]
  -- Deduce `b = M.m_t`, `c = 2 * s ≠ M.m_t`, `5 * s = 3 * M.m_t`, `5 * a = M.m_t`:
  obtain ⟨hlhs_uM_ge, hlhs_uM_c⟩ := M.Dt_sq_orderTop_and_coeff huM_ge
  obtain ⟨hlhs_vM_ge, hlhs_vM_c⟩ := M.Dt_sq_orderTop_and_coeff hvM_ge
  have hb_eq_mt : b = M.m_t := by
    by_contra hb_ne
    have hlhs_ne : (M.Dt (M.Dt uM)).coeff (b - 2 * M.m_t) ≠ 0 := by
      rw [hlhs_uM_c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))) hCu_ne
    have hrhs_ne : (M.Dt (M.Dt uM)).coeff (-3 * s + b) ≠ 0 := by
      rw [hDt_uM_dom.2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ0_ne)) hCu_ne
    have h3s_2mt : b - 2 * M.m_t = -3 * s + b :=
      (order_eq_iff_orderTop_and_coeff.mpr ⟨hlhs_uM_ge, hlhs_ne⟩).2.symm.trans
        (order_eq_iff_orderTop_and_coeff.mpr ⟨hDt_uM_dom.1, hrhs_ne⟩).2
    -- Then `3 * s = 2 * M.m_t`, so `c = 2 * s ≠ M.m_t` (`2 * s = M.m_t → s = 0`), forcing `c - 2 * M.m_t = -3 * s + b → c = b`!
    have hc_ne_mt : c ≠ M.m_t := by omega
    have hlhs_v_ne : (M.Dt (M.Dt vM)).coeff (c - 2 * M.m_t) ≠ 0 := by
      rw [hlhs_vM_c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))) hDv_ne
    have hrhs_v_ne : (M.Dt (M.Dt vM)).coeff (-3 * s + b) ≠ 0 := by
      rw [hDt_vM_dom.2]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hκ0_ne)) hCu_ne
    have hc_eq : c - 2 * M.m_t = -3 * s + b :=
      (order_eq_iff_orderTop_and_coeff.mpr ⟨hlhs_vM_ge, hlhs_v_ne⟩).2.symm.trans
        (order_eq_iff_orderTop_and_coeff.mpr ⟨hDt_vM_dom.1, hrhs_v_ne⟩).2
    omega
  have hc_ne_mt : c ≠ M.m_t := by omega
  have hlhs_v_ne : (M.Dt (M.Dt vM)).coeff (c - 2 * M.m_t) ≠ 0 := by
    rw [hlhs_vM_c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M.T_0_ne_zero) (Int.cast_ne_zero.mpr (by omega)))
        (Int.cast_ne_zero.mpr (by omega))) hDv_ne
  have hrhs_v_ne : (M.Dt (M.Dt vM)).coeff (-3 * s + b) ≠ 0 := by
    rw [hDt_vM_dom.2]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hκ0_ne)) hCu_ne
  have hc_bal_ord : c - 2 * M.m_t = -3 * s + b :=
    (order_eq_iff_orderTop_and_coeff.mpr ⟨hlhs_vM_ge, hlhs_v_ne⟩).2.symm.trans
      (order_eq_iff_orderTop_and_coeff.mpr ⟨hDt_vM_dom.1, hrhs_v_ne⟩).2
  let k : ℤ := 2 * s - M.m_t
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hs_3k : s = 3 * k := by dsimp [k]; omega
  have hmt_5k : M.m_t = 5 * k := by dsimp [k]; omega
  have hb_5k : b = 5 * k := by omega
  have hc_6k : c = 6 * k := by omega
  have ha_k : a = k := by omega
  -- `Dt^2 uP` at `-3 * s = -9 * k = a - 2 * M.m_t`:
  have huP_ge : ((a : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
    dsimp [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
  obtain ⟨_, hlhs_uP_c⟩ := M.Dt_sq_orderTop_and_coeff huP_ge
  have ha_idx : a - 2 * M.m_t = -3 * s := by omega
  rw [ha_idx] at hlhs_uP_c
  have hrhs_uP_c : (M.Dt (M.Dt uP)).coeff (-3 * s) = κ0 ^ 3 * B := by
    have hrem : ((min (-3 * s + a) (-3 * s3) : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (vP - uP) + EuP).orderTop := by
      refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
        ((WithTop.coe_le_coe.mpr (by omega : min (-3 * s + a) (-3 * s3) ≤ 0)).trans hEuP)
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : min (-3 * s + a) (-3 * s3) ≤ (0 + -3 * s) + a)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr0_3.1) huP_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : min (-3 * s + a) (-3 * s3) ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge hr3_3.1 (orderTop_sub_ge hvP_nn huP_nn))
    have hdom_c : (-(M.r 1) ^ 3 * vP).coeff (-3 * s) = κ0 ^ 3 * B := by
      have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hvP_nn
      rw [add_zero, hr1_3_c] at hcm
      rw [neg_mul, HahnSeries.coeff_neg, hcm]; dsimp only [B]; ring
    rw [hNP_u, show -2 * (M.r 0) ^ 3 * uP - (M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * (vP - uP) + EuP =
        -(M.r 1) ^ 3 * vP + (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (vP - uP) + EuP) by ring,
        HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < min (-3 * s + a) (-3 * s3))).trans_le hrem),
        add_zero]
  rw [hrhs_uP_c] at hlhs_uP_c
  rw [hc_bal_ord, hDt_vM_dom.2] at hlhs_vM_c
  -- Leading squared-distance products `A_u * C_u * κ0^2 = 1` and `B * D_v * κ0^2 = 1`:
  have hprod_0 : A_u * C_u * κ0 ^ 2 = 1 := by
    have hcm := coeff_mul_at_sum_orderTop huP_ge huM_ge
    rw [hu_prod, hab_2s0, (M.order_ZL_and_coeff 0).2] at hcm
    change (κ0⁻¹) ^ 2 = A_u * C_u at hcm
    rw [← hcm, ← mul_pow, inv_mul_cancel₀ hκ0_ne, one_pow]
  have hprod_1 : B * D_v * κ0 ^ 2 = 1 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    change (vP * vM).coeff (0 + c) = B * D_v at hcm
    rw [hv_prod, zero_add, hc_2s1, (M.order_ZL_and_coeff 1).2] at hcm
    change (((M.r 1).coeff (-s1))⁻¹) ^ 2 = B * D_v at hcm
    rw [← hs0_eq_s1] at hcm
    change (κ1⁻¹) ^ 2 = B * D_v at hcm
    rw [hκ1_eq, ← neg_one_mul κ0, mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul] at hcm
    have hcm' : (κ0⁻¹) ^ 2 = B * D_v := by rw [← hcm]; ring
    rw [← hcm', ← mul_pow, inv_mul_cancel₀ hκ0_ne, one_pow]
  change κ0 ^ 3 * B = M.T_0 ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ)) * A_u at hlhs_uP_c
  change -κ0 ^ 3 * C_u = M.T_0 ^ 2 * ((c : ℤ) : κ) * (((c - M.m_t : ℤ) : κ)) * D_v at hlhs_vM_c
  rw [ha_k, hmt_5k] at hlhs_uP_c
  rw [hc_6k, hmt_5k] at hlhs_vM_c
  push_cast at hlhs_uP_c hlhs_vM_c
  have h2k : (2 : κ) * M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2 = 0 := by
    linear_combination
      -(C_u * κ0 ^ 2) * hlhs_uP_c - (B * κ0 ^ 2) * hlhs_vM_c +
      ((4 : κ) * M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2) * hprod_0 -
      ((6 : κ) * M.T_0 ^ 2 * ((k : ℤ) : κ) ^ 2) * hprod_1
  exact mul_ne_zero
    (mul_ne_zero (by norm_num : (2 : κ) ≠ 0) (pow_ne_zero 2 M.T_0_ne_zero))
    (pow_ne_zero 2 (Int.cast_ne_zero.mpr (by omega))) h2k

/-- Unordered canonical `1`-true-pair triangle exclusion (`edges 0, 1, 3` vanish, `edges 2, 4, 5`
have order `0`, `(0, 1)` is a true coincidence, while `(0, 2)` is nontrue, `0 sorry`). -/
lemma no_canonical_one_true_pair_triangle (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hv_nontrue : (M.qP 2 - M.qP 0).coeff 0 ≠ 0 ∨ (M.qM 2 - M.qM 0).coeff 0 ≠ 0) : False := by
  have hrun : ∀ (N : FiniteInertialLaurentModel κ),
      1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → (N.d 2).order = 0 →
      1 ≤ (N.d 3).order → (N.d 4).order = 0 → (N.d 5).order = 0 →
      (N.qP 1 - N.qP 0).coeff 0 = 0 → (N.qM 1 - N.qM 0).coeff 0 = 0 →
      (N.qP 2 - N.qP 0).coeff 0 ≠ 0 → False := by
    intro N g0 g1 g2 g3 g4 g5 guP guM gvP
    by_cases hle : (N.d 3).order ≤ (N.d 1).order
    · exact N.no_canonical_one_true_pair_triangle_ordered g0 g1 g2 g3 g4 g5 guP guM gvP hle
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      apply (N.perm σ).no_canonical_one_true_pair_triangle_ordered
      · change 1 ≤ (N.d 0).order; exact g0
      · change 1 ≤ (N.d 3).order; exact g3
      · change (N.d 4).order = 0; exact g4
      · change 1 ≤ (N.d 1).order; exact g1
      · change (N.d 2).order = 0; exact g2
      · change (N.d 5).order = 0; exact g5
      · change (N.qP 0 - N.qP 1).coeff 0 = 0
        rw [show N.qP 0 - N.qP 1 = -(N.qP 1 - N.qP 0) by ring, HahnSeries.coeff_neg, guP, neg_zero]
      · change (N.qM 0 - N.qM 1).coeff 0 = 0
        rw [show N.qM 0 - N.qM 1 = -(N.qM 1 - N.qM 0) by ring, HahnSeries.coeff_neg, guM, neg_zero]
      · change (N.qP 2 - N.qP 1).coeff 0 ≠ 0
        rw [show N.qP 2 - N.qP 1 = (N.qP 2 - N.qP 0) - (N.qP 1 - N.qP 0) by ring,
            HahnSeries.coeff_sub, guP, sub_zero]
        exact gvP
      · change (N.d 1).order ≤ (N.d 3).order; omega
  rcases hv_nontrue with hvP | hvM
  · exact hrun M hz0 hz1 hn2 hz3 hn4 hn5 huP0 huM0 hvP
  · exact hrun M.chiralSwap hz0 hz1 hn2 hz3 hn4 hn5 huM0 huP0 hvM

end FiniteInertialLaurentModel

end Saari.EqualMass
