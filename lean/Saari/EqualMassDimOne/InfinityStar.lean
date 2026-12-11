import Saari.EqualMassDimOne.InfinityZeros

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d ∈ {1, 2}`): Section 8.3 Parts 1 & 2 — Finite Binary-Zero Partial Potentials, Infinity Star Theorem, Equal Partial Potentials, & Principal-Part Cancellation (`0 sorry`)

Formalizes Parts 1 and 2 of Section 8.3 (`saari_equal_mass.tex:5135–5333`) with `0 sorry` and `0`
custom axioms:
1. **Finite-Shape Places with `< 3` Vanishing Distances (Polymorphic over `[Field κ] [CharZero κ] [Algebra ℂ κ]`):**
   - `LaurentPhaseArc.finite_shape_iff_order_d_nonneg`: `(∀ e, 0 ≤ (A.Z e).orderTop) ↔ (∀ e, 0 ≤ (A.d e).order)`.
   - `FiniteInertialLaurentModel.perm`: `S₄` body-label symmetry of `FiniteInertialLaurentModel κ`.
   - `LaurentPhaseArc.no_single_vanishing_edge` and `LaurentPhaseArc.no_adj_two_vanishing_edges`:
     at any finite-shape place, `1` vanishing distance is impossible by `∑ r_e = U₀`, and `2`
     adjacent vanishing distances are impossible in any uniformizer order by relative circular
     Newtonian balances (`2 * u₀₁ ^ 3 * A₀ * B₀ = 0`).
   - `LaurentPhaseArc.complementary_potentials_holomorphic_of_lt_three_zeros`: whenever `< 3`
     distances vanish at a finite-shape place, all three complementary partial potentials
     `A.r 0 + A.r 5`, `A.r 1 + A.r 4`, `A.r 2 + A.r 3` have `0 ≤ orderTop`.
2. **Infinity Star Theorem, Logarithmic Time, Equal Partial Potentials, & Principal-Part Cancellation (`LaurentPhaseArc ℂ`):**
   - `CovariantCircularArc.time_pole_pos_of_no_distance_zeros`: at every shape-infinity place with
     no distance zeros (`∀ i ≠ j, 0 ≤ (C.rM i j).orderTop`), `1 ≤ C.τ_inv.order`.
   - `CovariantCircularArc.exclude_two_adj_poles_with_finite_third`: rules out 2 adjacent maximal
     poles `(0, 3), (1, 3)` of order `-n` with finite 3rd star edge `(2, 3)` of order `0`.
   - Hermitian negative-definiteness of the limiting internal triangle force matrix over `ℂ`
     (`star_inner_internal_force_neg`), proving `k = 1`, `c_α = -n`, `(T_inv ^ 2).im = 0 ∧ (T_inv ^ 2).re < 0`,
     `m = n`, `C₁ = C₂ = C₃ = A.U0 / 3`, `S_n = 0`, and `0 ≤ (∑ e : Fin 6, A.d e).orderTop` via a
     composition-free `Dt`-eigenfunction `W_n` and difference-of-squares factorization.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Finite-Shape Places with `< 3` Vanishing Distances (`0 sorry`) -/

private lemma fin4_mk0' : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
private lemma fin4_mk1' : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
private lemma fin4_mk2' : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3' : (⟨3, by decide⟩ : Fin 4) = 3 := rfl

namespace LaurentPhaseArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ)

lemma order_Z_eq_two_mul_order_d (e : Fin 6) :
    (A.Z e).order = 2 * (A.d e).order := by
  have hd2 := A.d_sq e
  have hd_ne : A.d e ≠ 0 := A.d_ne_zero e
  have hZ_ne : A.Z e ≠ 0 := A.Z_ne_zero e
  have ho := congrArg HahnSeries.orderTop hd2
  rw [sq, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hd_ne,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hZ_ne, ← WithTop.coe_add] at ho
  have hz : (A.d e).order + (A.d e).order = (A.Z e).order := WithTop.coe_injective ho
  omega

lemma order_r_and_coeff (e : Fin 6) :
    (A.r e).order = -(A.d e).order ∧
      (A.r e).coeff (-(A.d e).order) = ((A.d e).coeff (A.d e).order)⁻¹ := by
  have hinv : A.r e = (A.d e)⁻¹ := eq_inv_of_mul_eq_one_right (A.d_mul_r e)
  rw [hinv]
  exact order_inv_laurent (A.d_ne_zero e)

lemma finite_shape_iff_order_d_nonneg :
    (∀ e : Fin 6, 0 ≤ (A.Z e).orderTop) ↔ (∀ e : Fin 6, 0 ≤ (A.d e).order) := by
  constructor
  · intro h e
    have hZ := h e
    change ((0 : ℤ) : WithTop ℤ) ≤ (A.Z e).orderTop at hZ
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.Z_ne_zero e), WithTop.coe_le_coe,
        A.order_Z_eq_two_mul_order_d e] at hZ
    omega
  · intro h e
    change ((0 : ℤ) : WithTop ℤ) ≤ (A.Z e).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.Z_ne_zero e), WithTop.coe_le_coe,
        A.order_Z_eq_two_mul_order_d e]
    have he := h e
    omega

lemma r_orderTop_nonneg_of_d_order_nonpos {e : Fin 6} (hd : (A.d e).order ≤ 0) :
    ((0 : ℤ) : WithTop ℤ) ≤ (A.r e).orderTop := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.r_ne_zero e),
      (A.order_r_and_coeff e).1, WithTop.coe_le_coe]
  omega

/-- At a finite-shape place (`∀ e, 0 ≤ (A.d e).order`), a single vanishing distance is impossible
by `A.hr_sum` (`0 sorry`). -/
lemma no_single_vanishing_edge (hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order)
    (h1 : maskCount (fun e : Fin 6 => decide (1 ≤ (A.d e).order)) = 1) : False := by
  let zmask : Fin 6 → Bool := fun e => decide (1 ≤ (A.d e).order)
  change (Finset.univ.filter (fun e : Fin 6 => zmask e = true)).card = 1 at h1
  obtain ⟨e0, he0_set⟩ := Finset.card_eq_one.mp h1
  have he0_mem : e0 ∈ Finset.univ.filter (fun e : Fin 6 => zmask e = true) :=
    he0_set ▸ Finset.mem_singleton_self e0
  simp only [zmask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff] at he0_mem
  let s : ℤ := (A.d e0).order
  have hs : 1 ≤ s := he0_mem
  have hother : ∀ e : Fin 6, e ≠ e0 → (A.r e).coeff (-s) = 0 := by
    intro e he_ne
    have hnot : e ∉ Finset.univ.filter (fun e' : Fin 6 => zmask e' = true) := by
      rw [he0_set, Finset.mem_singleton]; exact he_ne
    simp only [zmask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff] at hnot
    have hd0 : (A.d e).order ≤ 0 := by have := hfin e; omega
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (A.r_orderTop_nonneg_of_d_order_nonpos hd0))
  have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) A.hr_sum
  have hrhs0 : (HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  have hlhs : (∑ e : Fin 6, A.r e).coeff (-s) = (A.r e0).coeff (-s) := by
    have hrest : (∑ e ∈ Finset.univ.erase e0, A.r e).coeff (-s) = 0 := by
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le
          (orderTop_sum_ge _ _ 0 fun e he => ?_))
      have he_ne : e ≠ e0 := Finset.ne_of_mem_erase he
      have hnot : e ∉ Finset.univ.filter (fun e' : Fin 6 => zmask e' = true) := by
        rw [he0_set, Finset.mem_singleton]; exact he_ne
      simp only [zmask, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff] at hnot
      exact A.r_orderTop_nonneg_of_d_order_nonpos (by have := hfin e; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0),
        HahnSeries.coeff_add, hrest, add_zero]
  rw [hlhs, hrhs0] at hc
  obtain ⟨_, hrc⟩ := A.order_r_and_coeff e0
  change (A.r e0).coeff (-s) = ((A.d e0).coeff s)⁻¹ at hrc
  rw [hrc] at hc
  have hd_c_ne : (A.d e0).coeff s ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr (A.d_ne_zero e0)
  exact inv_ne_zero hd_c_ne hc

end LaurentPhaseArc

/-- `S₄` body-label permutation of a `FiniteInertialLaurentModel κ` (`0 sorry`). -/
noncomputable def FiniteInertialLaurentModel.perm
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (M : FiniteInertialLaurentModel κ) (σ : Equiv.Perm (Fin 4)) :
    FiniteInertialLaurentModel κ := by
  let π : Fin 6 → Fin 6 := fun e => edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)
  have hπ_bij : Function.Bijective π := by
    refine ⟨fun e1 e2 h12 => ?_, fun e' => ?_⟩
    · have h1 := permEdgeMask_left_inv σ e1
      have h2 := permEdgeMask_left_inv σ e2
      dsimp only [π] at h12
      rw [h12] at h1
      exact h1.symm.trans h2
    · refine ⟨edgeOfPair (σ.symm (sqDistPair e').1) (σ.symm (sqDistPair e').2), ?_⟩
      simpa [π] using permEdgeMask_left_inv σ.symm e'
  let eπ : Equiv.Perm (Fin 6) := Equiv.ofBijective π hπ_bij
  have hZ_eq : ∀ e : Fin 6,
      (M.qPlusPS (σ (sqDistPair e).2) - M.qPlusPS (σ (sqDistPair e).1)) *
        (M.qMinusPS (σ (sqDistPair e).2) - M.qMinusPS (σ (sqDistPair e).1)) =
      M.Z_PS (eπ e) := by
    have hpair : ∀ a b : Fin 4, a ≠ b →
        sqDistPair (edgeOfPair a b) = (a, b) ∨ sqDistPair (edgeOfPair a b) = (b, a) := by
      decide
    intro e
    change _ = M.Z_PS (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))
    rw [M.hZ_PS_eq]
    have hne : σ (sqDistPair e).1 ≠ σ (sqDistPair e).2 :=
      σ.injective.ne (sqDistPair_fst_ne_snd e)
    rcases hpair (σ (sqDistPair e).1) (σ (sqDistPair e).2) hne with hp | hp
    · rw [hp]
    · rw [hp]; dsimp only; ring
  have hedge_σ : ∀ {i j : Fin 4}, i ≠ j →
      eπ (edgeOfPair i j) = edgeOfPair (σ i) (σ j) := by
    intro i j hij
    change edgeOfPair (σ (sqDistPair (edgeOfPair i j)).1) (σ (sqDistPair (edgeOfPair i j)).2) =
      edgeOfPair (σ i) (σ j)
    have hsym : ∀ u v : Fin 4, edgeOfPair u v = edgeOfPair v u := by
      intro u v; fin_cases u <;> fin_cases v <;> rfl
    revert hij
    fin_cases i <;> fin_cases j <;>
      first | (intro h; exact absurd rfl h) |
        (intro _; dsimp [edgeOfPair, sqDistPair, Matrix.cons_val]; first | rfl | exact hsym _ _)
  exact
    { U0 := M.U0
      L0 := M.L0
      hU0_sq := M.hU0_sq
      hUL_pos := M.hUL_pos
      dt_dz := M.dt_dz
      hdt_ne := M.hdt_ne
      qPlusPS := fun i => M.qPlusPS (σ i)
      qMinusPS := fun i => M.qMinusPS (σ i)
      Z_PS := fun e => M.Z_PS (eπ e)
      r := fun e => M.r (eπ e)
      d := fun e => M.d (eπ e)
      hsum_qPlus := (Equiv.sum_comp σ M.qPlusPS).trans M.hsum_qPlus
      hsum_qMinus := (Equiv.sum_comp σ M.qMinusPS).trans M.hsum_qMinus
      hZ_PS_eq := fun e => (hZ_eq e).symm
      hZ_sum := (Equiv.sum_comp eπ M.Z_PS).trans M.hZ_sum
      hZ_gram := by
        have h_map_gram : MvPolynomial.aeval (fun e => M.Z_PS (eπ e))
            (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) = 0 := by
          unfold planarGramClearedMvPoly6
          simp only [map_add, map_sub, map_mul, map_ofNat, MvPolynomial.map_X,
            MvPolynomial.aeval_X, ← hZ_eq, sqDistPair, Matrix.cons_val]
          ring
        exact h_map_gram
      hinertia := (Equiv.sum_comp σ (fun i => M.qPlusPS i * M.qMinusPS i)).trans M.hinertia
      hZr_inv := fun e => M.hZr_inv (eπ e)
      hd_def := fun e => M.hd_def (eπ e)
      hr_sum := (Equiv.sum_comp eπ M.r).trans M.hr_sum
      hNewton_plus := fun i => by
        dsimp only
        rw [M.hNewton_plus (σ i)]
        symm
        refine Finset.sum_bij (fun j _ => σ j)
          (fun j hj => Finset.mem_erase.mpr
            ⟨σ.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩)
          (fun j1 _ j2 _ h => σ.injective h)
          (fun j' hj' => ⟨σ.symm j', Finset.mem_erase.mpr
            ⟨fun h => (Finset.ne_of_mem_erase hj') (by rw [← h, σ.apply_symm_apply]),
             Finset.mem_univ _⟩, σ.apply_symm_apply j'⟩)
          fun j hj => by
            rw [hedge_σ (Finset.ne_of_mem_erase hj).symm]
      hNewton_minus := fun i => by
        dsimp only
        rw [M.hNewton_minus (σ i)]
        symm
        refine Finset.sum_bij (fun j _ => σ j)
          (fun j hj => Finset.mem_erase.mpr
            ⟨σ.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩)
          (fun j1 _ j2 _ h => σ.injective h)
          (fun j' hj' => ⟨σ.symm j', Finset.mem_erase.mpr
            ⟨fun h => (Finset.ne_of_mem_erase hj') (by rw [← h, σ.apply_symm_apply]),
             Finset.mem_univ _⟩, σ.apply_symm_apply j'⟩)
          fun j hj => by
            rw [hedge_σ (Finset.ne_of_mem_erase hj).symm]
      hVirial := by
        dsimp only
        exact (Equiv.sum_comp σ _).trans M.hVirial
      hAngMom := by
        dsimp only
        exact (Equiv.sum_comp σ _).trans M.hAngMom }

/-- Core contradiction on a canonical `FiniteInertialLaurentModel κ` where edges `0 = (0, 1)` and
`1 = (0, 2)` vanish (`1 ≤ (d 0).order`, `1 ≤ (d 1).order`) while edges `2, 3, 4, 5` have order `0`
(`saari_equal_mass.tex:3410–3426`, `0 sorry`). -/
lemma FiniteInertialLaurentModel.no_canonical_adj_two_zeros
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (_hz1 : 1 ≤ (M.d 1).order)
    (hn2 : (M.d 2).order = 0) (hn3 : (M.d 3).order = 0)
    (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0) : False := by
  have hd_ne : ∀ e : Fin 6, M.d e ≠ 0 := fun e h0 => by
    have h1 := M.hZr_inv e
    have hd_sq : (M.d e) ^ 2 = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) := by
      calc (M.d e) ^ 2
          = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) *
              (HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) * (M.r e) ^ 2) := by
            rw [M.hd_def e]; ring
        _ = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) := by rw [h1, mul_one]
    rw [h0, zero_pow (by norm_num)] at hd_sq
    rw [← hd_sq, zero_mul] at h1
    exact zero_ne_one h1
  have hr_ne : ∀ e : Fin 6, M.r e ≠ 0 := fun e h0 => by
    have h1 := M.hZr_inv e; rw [h0, zero_pow (by norm_num), mul_zero] at h1; exact zero_ne_one h1
  have hZ_eq_d2 : ∀ e : Fin 6, HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) = (M.d e) ^ 2 := fun e => by
    have h1 := M.hZr_inv e
    symm
    calc (M.d e) ^ 2
        = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) *
            (HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) * (M.r e) ^ 2) := by
          rw [M.hd_def e]; ring
      _ = HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) := by rw [h1, mul_one]
  have hdr_inv : ∀ e : Fin 6, M.d e * M.r e = 1 := fun e => by
    rw [M.hd_def e, mul_assoc, ← sq, M.hZr_inv e]
  have hr_ord : ∀ e : Fin 6,
      (M.r e).order = -(M.d e).order ∧
      (M.r e).coeff (-(M.d e).order) = ((M.d e).coeff (M.d e).order)⁻¹ := fun e => by
    have hi : M.r e = (M.d e)⁻¹ := eq_inv_of_mul_eq_one_right (hdr_inv e)
    rw [hi]; exact order_inv_laurent (hd_ne e)
  have hr_nn : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    intro e he
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hr_ne e), (hr_ord e).1, WithTop.coe_le_coe]
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · rcases Finset.mem_insert.mp he with rfl | he
      · omega
      · rcases Finset.mem_insert.mp he with rfl | he
        · omega
        · rcases Finset.mem_singleton.mp he with rfl
          omega
  -- Step 1: Potential pole cancellation forces `(M.d 0).order = (M.d 1).order = s ≥ 1`
  -- and `u01 + u02 = 0`:
  let s : ℤ := max (M.d 0).order (M.d 1).order
  have hs : 1 ≤ s := le_trans hz0 (le_max_left _ _)
  have h_r01_sum : (M.r 0).coeff (-s) + (M.r 1).coeff (-s) = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have h2 : (M.r 2).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn 2 (by decide)))
    have h3 : (M.r 3).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn 3 (by decide)))
    have h4 : (M.r 4).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn 4 (by decide)))
    have h5 : (M.r 5).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < 0)).trans_le (hr_nn 5 (by decide)))
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, h2, h3, h4, h5, add_zero, hrhs] at hc
    exact hc
  have hd0_ord : (M.d 0).order = s := by
    by_contra hne
    have hlt : (M.d 0).order < s := lt_of_le_of_ne (le_max_left _ _) hne
    have hs1 : (M.d 1).order = s := by dsimp [s] at hlt ⊢; omega
    have hr0_ge : ((-(M.d 0).order : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hr_ne 0), (hr_ord 0).1]
    have hr0_0 : (M.r 0).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < -(M.d 0).order)).trans_le hr0_ge)
    rw [hr0_0, zero_add] at h_r01_sum
    have hr1_ne : (M.r 1).coeff (-s) ≠ 0 := by
      rw [← hs1, ← (hr_ord 1).1]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (hr_ne 1)
    exact hr1_ne h_r01_sum
  have hd1_ord : (M.d 1).order = s := by
    by_contra hne
    have hlt : (M.d 1).order < s := lt_of_le_of_ne (le_max_right _ _) hne
    have hr1_ge : ((-(M.d 1).order : ℤ) : WithTop ℤ) ≤ (M.r 1).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hr_ne 1), (hr_ord 1).1]
    have hr1_0 : (M.r 1).coeff (-s) = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : -s < -(M.d 1).order)).trans_le hr1_ge)
    rw [hr1_0, add_zero] at h_r01_sum
    have hr0_ne : (M.r 0).coeff (-s) ≠ 0 := by
      rw [← hd0_ord, ← (hr_ord 0).1]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (hr_ne 0)
    exact hr0_ne h_r01_sum
  let u01 : κ := (M.r 0).coeff (-s)
  let u02 : κ := (M.r 1).coeff (-s)
  have hu01_ne : u01 ≠ 0 := by
    dsimp [u01]; rw [← hd0_ord, ← (hr_ord 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (hr_ne 0)
  have hu02_eq : u02 = -u01 := by dsimp [u01, u02] at h_r01_sum ⊢; linear_combination h_r01_sum
  -- Leading squared distances at order `2 * s` are BOTH equal to `(u01⁻¹) ^ 2`:
  let ZL (e : Fin 6) : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e)
  have hZL0_c : (ZL 0).coeff (2 * s) = (u01⁻¹) ^ 2 := by
    have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (M.d 0).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hd_ne 0), hd0_ord]
    have hrc := (hr_ord 0).2
    rw [hd0_ord] at hrc
    have hdc : (M.d 0).coeff s = u01⁻¹ := by dsimp [u01]; rw [hrc, inv_inv]
    dsimp [ZL]
    rw [hZ_eq_d2 0, sq, show (2 * s : ℤ) = s + s by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge,
        hdc, sq]
  have hZL1_c : (ZL 1).coeff (2 * s) = (u01⁻¹) ^ 2 := by
    have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (M.d 1).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hd_ne 1), hd1_ord]
    have hrc := (hr_ord 1).2
    rw [hd1_ord] at hrc
    have hdc : (M.d 1).coeff s = u02⁻¹ := by dsimp [u02]; rw [hrc, inv_inv]
    dsimp [ZL]
    rw [hZ_eq_d2 1, sq, show (2 * s : ℤ) = s + s by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge,
        hdc, hu02_eq]
    have hinv_neg : (-u01)⁻¹ = -u01⁻¹ := by
      rw [← neg_one_mul u01, mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul]
    rw [hinv_neg]; ring
  have hZL0_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ (ZL 0).orderTop := by
    have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (M.d 0).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hd_ne 0), hd0_ord]
    dsimp only [ZL]; rw [hZ_eq_d2 0, sq]
    exact (WithTop.coe_le_coe.mpr (by omega : 2 * s ≤ s + s)).trans (orderTop_mul_ge hd_ge hd_ge)
  have hZL1_ge : ((2 * s : ℤ) : WithTop ℤ) ≤ (ZL 1).orderTop := by
    have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (M.d 1).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hd_ne 1), hd1_ord]
    dsimp only [ZL]; rw [hZ_eq_d2 1, sq]
    exact (WithTop.coe_le_coe.mpr (by omega : 2 * s ≤ s + s)).trans (orderTop_mul_ge hd_ge hd_ge)
  have hZL3_c0_ne : (ZL 3).coeff 0 ≠ 0 := by
    have hd_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.d 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hd_ne 3), hn3]
    have hdc : (M.d 3).coeff 0 ≠ 0 := by
      rw [← hn3]; exact HahnSeries.coeff_order_eq_zero.not.mpr (hd_ne 3)
    dsimp [ZL]; rw [hZ_eq_d2 3, sq, show (0 : ℤ) = 0 + 0 by omega,
        coeff_mul_at_sum_orderTop hd_ge hd_ge]
    exact mul_ne_zero hdc hdc
  -- Step 2: Opposite circular components of `u = q 1 - q 0` and `v = q 2 - q 0` vanish:
  let qP (k : Fin 4) : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS k)
  let qM (k : Fin 4) : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS k)
  have hqP_nn : ∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (qP k).orderTop := fun k =>
    (zero_le_orderTop_iff_exists_powerSeries (qP k)).mpr ⟨M.qPlusPS k, rfl⟩
  have hqM_nn : ∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (qM k).orderTop := fun k =>
    (zero_le_orderTop_iff_exists_powerSeries (qM k)).mpr ⟨M.qMinusPS k, rfl⟩
  let uP : LaurentSeries κ := qP 1 - qP 0
  let uM : LaurentSeries κ := qM 1 - qM 0
  let vP : LaurentSeries κ := qP 2 - qP 0
  let vM : LaurentSeries κ := qM 2 - qM 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop := orderTop_sub_ge (hqP_nn 1) (hqP_nn 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop := orderTop_sub_ge (hqM_nn 1) (hqM_nn 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop := orderTop_sub_ge (hqP_nn 2) (hqP_nn 0)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop := orderTop_sub_ge (hqM_nn 2) (hqM_nn 0)
  have hu_prod : uP * uM = ZL 0 := by
    dsimp [uP, uM, ZL, qP, qM]; rw [M.hZ_PS_eq 0]; dsimp [sqDistPair, Matrix.cons_val]
    simp only [map_mul, map_sub]
  have hv_prod : vP * vM = ZL 1 := by
    dsimp [vP, vM, ZL, qP, qM]; rw [M.hZ_PS_eq 1]; dsimp [sqDistPair, Matrix.cons_val]
    simp only [map_mul, map_sub]
  have huv_prod : (vP - uP) * (vM - uM) = ZL 3 := by
    have hp : vP - uP = qP 2 - qP 1 := by dsimp [uP, vP]; ring
    have hm : vM - uM = qM 2 - qM 1 := by dsimp [uM, vM]; ring
    rw [hp, hm]; dsimp [ZL, qP, qM]; rw [M.hZ_PS_eq 3]; dsimp [sqDistPair, Matrix.cons_val]
    simp only [map_mul, map_sub]
  have hu_c0 : uP.coeff 0 * uM.coeff 0 = 0 := by
    have hc := coeff_mul_at_sum_orderTop huP_nn huM_nn
    rw [add_zero, hu_prod] at hc
    rw [← hc]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s)).trans_le hZL0_ge)
  have hv_c0 : vP.coeff 0 * vM.coeff 0 = 0 := by
    have hc := coeff_mul_at_sum_orderTop hvP_nn hvM_nn
    rw [add_zero, hv_prod] at hc
    rw [← hc]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 2 * s)).trans_le hZL1_ge)
  have huv_c0_ne : (vP.coeff 0 - uP.coeff 0) * (vM.coeff 0 - uM.coeff 0) ≠ 0 := by
    have hc := coeff_mul_at_sum_orderTop (orderTop_sub_ge hvP_nn huP_nn)
      (orderTop_sub_ge hvM_nn huM_nn)
    have hvp : (vP - uP).coeff 0 = vP.coeff 0 - uP.coeff 0 := HahnSeries.coeff_sub
    have hvm : (vM - uM).coeff 0 = vM.coeff 0 - uM.coeff 0 := HahnSeries.coeff_sub
    rw [add_zero, huv_prod, hvp, hvm] at hc
    rw [← hc]; exact hZL3_c0_ne
  have hbranch : (uP.coeff 0 ≠ 0 ∧ vM.coeff 0 ≠ 0) ∨ (uM.coeff 0 ≠ 0 ∧ vP.coeff 0 ≠ 0) := by
    rcases mul_eq_zero.mp hu_c0 with huP0 | huM0
    · rcases mul_eq_zero.mp hv_c0 with hvP0 | hvM0
      · exfalso; apply huv_c0_ne; rw [huP0, hvP0, sub_self, zero_mul]
      · refine Or.inr ⟨fun h0 => ?_, fun h0 => ?_⟩
        · apply huv_c0_ne; rw [h0, hvM0, sub_self, mul_zero]
        · apply huv_c0_ne; rw [huP0, h0, sub_self, zero_mul]
    · rcases mul_eq_zero.mp hv_c0 with hvP0 | hvM0
      · refine Or.inl ⟨fun h0 => ?_, fun h0 => ?_⟩
        · apply huv_c0_ne; rw [h0, hvP0, sub_self, zero_mul]
        · apply huv_c0_ne; rw [huM0, h0, sub_self, mul_zero]
      · exfalso; apply huv_c0_ne; rw [huM0, hvM0, sub_self, mul_zero]
  -- Step 3: Relative second-derivative balance kills either branch symmetrically!
  let τ_inv : LaurentSeries κ := (HahnSeries.ofPowerSeries ℤ κ M.dt_dz)⁻¹
  have hdt_ne_L : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
    M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  have hτ_ne : τ_inv ≠ 0 := inv_ne_zero hdt_ne_L
  let k_t : ℤ := τ_inv.order
  let T_0 : κ := τ_inv.coeff k_t
  have hT0_ne : T_0 ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hτ_ne
  have hr0_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 0).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hr_ne 0), (hr_ord 0).1, hd0_ord]
  have hr1_ge : ((-s : ℤ) : WithTop ℤ) ≤ (M.r 1).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (hr_ne 1), (hr_ord 1).1, hd1_ord]
  have hr0_3 : (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3).orderTop) ∧
      ((M.r 0) ^ 3).coeff (-3 * s) = u01 ^ 3 := by
    have h2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 2).orderTop := by
      have hm := orderTop_mul_ge hr0_ge hr0_ge
      rwa [← sq, show (-s + -s : ℤ) = -2 * s by omega] at hm
    have h2c : ((M.r 0) ^ 2).coeff (-2 * s) = u01 ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hr0_ge hr0_ge
      rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · have hm := orderTop_mul_ge h2 hr0_ge
      rwa [show (M.r 0) ^ 2 * M.r 0 = (M.r 0) ^ 3 by ring,
           show (-2 * s + -s : ℤ) = -3 * s by omega] at hm
    · have hcm := coeff_mul_at_sum_orderTop h2 hr0_ge
      rw [show (M.r 0) ^ 2 * M.r 0 = (M.r 0) ^ 3 by ring,
          show (-2 * s + -s : ℤ) = -3 * s by omega, h2c] at hcm
      rw [hcm]; ring
  have hr1_3 : (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop) ∧
      ((M.r 1) ^ 3).coeff (-3 * s) = -u01 ^ 3 := by
    have h2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 2).orderTop := by
      have hm := orderTop_mul_ge hr1_ge hr1_ge
      rwa [← sq, show (-s + -s : ℤ) = -2 * s by omega] at hm
    have h2c : ((M.r 1) ^ 2).coeff (-2 * s) = u02 ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hr1_ge hr1_ge
      rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · have hm := orderTop_mul_ge h2 hr1_ge
      rwa [show (M.r 1) ^ 2 * M.r 1 = (M.r 1) ^ 3 by ring,
           show (-2 * s + -s : ℤ) = -3 * s by omega] at hm
    · have hcm := coeff_mul_at_sum_orderTop h2 hr1_ge
      rw [show (M.r 1) ^ 2 * M.r 1 = (M.r 1) ^ 3 by ring,
          show (-2 * s + -s : ℤ) = -3 * s by omega, h2c] at hcm
      rw [hcm]; dsimp [u02] at hu02_eq ⊢; rw [hu02_eq]; ring
  -- Helper proving `False` whenever `(w1_nz, w1_z)` (`w1_nz * w1_z = ZL 0`) and `(w2_z, w2_nz)`
  -- (`w2_z * w2_nz = ZL 1`) satisfy `Dt^2 w1_z = -2 r0^3 w1_z - r1^3 w2_nz + O(1)` and
  -- `Dt^2 w2_z = -2 r1^3 w2_z - r0^3 w1_nz + O(1)`:
  have hkill : ∀ (w1_nz w1_z w2_z w2_nz B1 B2 : LaurentSeries κ),
      ((0 : ℤ) : WithTop ℤ) ≤ w1_nz.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ w2_nz.orderTop →
      w1_nz.coeff 0 ≠ 0 →
      w2_nz.coeff 0 ≠ 0 →
      w1_nz * w1_z = ZL 0 →
      w2_nz * w2_z = ZL 1 →
      ((0 : ℤ) : WithTop ℤ) ≤ B1.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ B2.orderTop →
      τ_inv * derivLaurent (τ_inv * derivLaurent w1_z) =
        -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 →
      τ_inv * derivLaurent (τ_inv * derivLaurent w2_z) =
        -2 * (M.r 1) ^ 3 * w2_z - (M.r 0) ^ 3 * w1_nz + B2 →
      False := by
    intro w1_nz w1_z w2_z w2_nz B1 B2 hw1_nn hw2_nn hA0 hB0 hp1 hp2 hB1 hB2 heq1 heq2
    obtain ⟨hw1_ne, hw1_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hw1_nn, hA0⟩
    obtain ⟨hw2_ne, hw2_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hw2_nn, hB0⟩
    obtain ⟨hw1z_ge, hw1z_c⟩ := orderTop_and_coeff_of_mul_eq hw1_ne hw1_ord0 hZL0_ge hp1
    obtain ⟨hw2z_ge, hw2z_c⟩ := orderTop_and_coeff_of_mul_eq hw2_ne hw2_ord0 hZL1_ge hp2
    rw [sub_zero] at hw1z_ge hw1z_c hw2z_ge hw2z_c
    have hZ0_ne : (ZL 0).coeff (2 * s) ≠ 0 := by
      rw [hZL0_c]; exact pow_ne_zero 2 (inv_ne_zero hu01_ne)
    have hcu_ne : w1_z.coeff (2 * s) ≠ 0 := by
      rw [hw1z_c]; exact mul_ne_zero hZ0_ne (inv_ne_zero hA0)
    -- RHS of `heq1` has exact order `-3 * s` with `.coeff (-3 * s) = u01 ^ 3 * w2_nz.coeff 0`:
    have hrem1_ge : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * w1_z + B1).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hB1)
      have h2c : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
            map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      rw [h2c]
      exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg (-2 : κ)) hr0_3.1) hw1z_ge)
    have hdom1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * w2_nz).orderTop := by
      rw [neg_mul ((M.r 1) ^ 3) w2_nz, orderTop_neg_eq]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -3 * s + 0)).trans
        (orderTop_mul_ge hr1_3.1 hw2_nn)
    have hdom1_c : (-(M.r 1) ^ 3 * w2_nz).coeff (-3 * s) = u01 ^ 3 * w2_nz.coeff 0 := by
      have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hw2_nn
      rw [add_zero, hr1_3.2] at hcm
      rw [neg_mul, HahnSeries.coeff_neg, hcm]; ring
    have hrhs1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤
        (τ_inv * derivLaurent (τ_inv * derivLaurent w1_z)).orderTop := by
      rw [heq1, show -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 =
          -(M.r 1) ^ 3 * w2_nz + (-2 * (M.r 0) ^ 3 * w1_z + B1) by ring]
      exact orderTop_add_ge hdom1_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ -s)).trans hrem1_ge)
    have hrhs1_c : (τ_inv * derivLaurent (τ_inv * derivLaurent w1_z)).coeff (-3 * s) =
        u01 ^ 3 * w2_nz.coeff 0 := by
      rw [heq1, show -2 * (M.r 0) ^ 3 * w1_z - (M.r 1) ^ 3 * w2_nz + B1 =
          -(M.r 1) ^ 3 * w2_nz + (-2 * (M.r 0) ^ 3 * w1_z + B1) by ring,
          HahnSeries.coeff_add, hdom1_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -s)).trans_le hrem1_ge), add_zero]
    -- Symmetrically, RHS of `heq2` has `.coeff (-3 * s) = -u01 ^ 3 * w1_nz.coeff 0`:
    have hrem2_ge : ((-s : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 1) ^ 3 * w2_z + B2).orderTop := by
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -s ≤ 0)).trans hB2)
      have h2c : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
            map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      rw [h2c]
      exact (WithTop.coe_le_coe.mpr (by omega : -s ≤ (0 + -3 * s) + 2 * s)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg (-2 : κ)) hr1_3.1) hw2z_ge)
    have hdom2_c : (-(M.r 0) ^ 3 * w1_nz).coeff (-3 * s) = -u01 ^ 3 * w1_nz.coeff 0 := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 hw1_nn
      rw [add_zero, hr0_3.2] at hcm
      rw [neg_mul, HahnSeries.coeff_neg, hcm]; ring
    have hrhs2_c : (τ_inv * derivLaurent (τ_inv * derivLaurent w2_z)).coeff (-3 * s) =
        -u01 ^ 3 * w1_nz.coeff 0 := by
      rw [heq2, show -2 * (M.r 1) ^ 3 * w2_z - (M.r 0) ^ 3 * w1_nz + B2 =
          -(M.r 0) ^ 3 * w1_nz + (-2 * (M.r 1) ^ 3 * w2_z + B2) by ring,
          HahnSeries.coeff_add, hdom2_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < -s)).trans_le hrem2_ge), add_zero]
    -- Apply `coeff_covDeriv_sq_of_ge_neg_one` with `i_ω = 0`:
    have hcov0 : ∀ f : LaurentSeries κ,
        τ_inv * derivLaurent (τ_inv * derivLaurent f) =
          covDeriv τ_inv 0 (covDeriv τ_inv 0 f) := by
      intro f; dsimp [covDeriv]; simp
    have hα0 : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : LaurentSeries κ) * τ_inv⁻¹).orderTop := by simp
    have hcα0 : ((0 : LaurentSeries κ) * τ_inv⁻¹).coeff (-1) = 0 := by simp
    obtain ⟨hlhs1_ge, hlhs1_c⟩ := coeff_covDeriv_sq_of_ge_neg_one hτ_ne hα0 hw1z_ge
    obtain ⟨_, hlhs2_c⟩ := coeff_covDeriv_sq_of_ge_neg_one hτ_ne hα0 hw2z_ge
    rw [← hcov0 w1_z] at hlhs1_ge
    rw [← hcov0 w1_z, hcα0, add_zero, add_zero] at hlhs1_c
    rw [← hcov0 w2_z, hcα0, add_zero, add_zero] at hlhs2_c
    -- `2 * s + 2 * k_t - 2 = -3 * s`:
    have hk_le : 2 * s + 2 * k_t - 2 ≤ -3 * s := by
      have hdom_ne : (τ_inv * derivLaurent (τ_inv * derivLaurent w1_z)).coeff (-3 * s) ≠ 0 := by
        rw [hrhs1_c]; exact mul_ne_zero (pow_ne_zero 3 hu01_ne) hB0
      obtain ⟨_, hord_eq⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hrhs1_ge, hdom_ne⟩
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero
            (HahnSeries.ne_zero_of_coeff_ne_zero hdom_ne), hord_eq, WithTop.coe_le_coe] at hlhs1_ge
      exact hlhs1_ge
    have hk_eq : 2 * s + 2 * k_t - 2 = -3 * s := by
      by_contra hne
      have hlt : 2 * s + 2 * k_t - 2 < -3 * s := lt_of_le_of_ne hk_le hne
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlt).trans_le hrhs1_ge)
      rw [hlhs1_c] at hc0
      have h2s_ne : (((2 * s : ℤ) : κ)) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hfac : (((2 * s + k_t - 1 : ℤ) : κ)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hcu_ne)).resolve_left
          (mul_ne_zero (pow_ne_zero 2 hT0_ne) h2s_ne)
      have hz0 : 2 * s + k_t - 1 = 0 := Int.cast_eq_zero.mp hfac
      omega
    change 2 * s + 2 * k_t - 2 = -3 * s at hk_eq
    rw [hk_eq, hrhs1_c] at hlhs1_c
    rw [hk_eq, hrhs2_c] at hlhs2_c
    have hprod1 : w1_nz.coeff 0 * w1_z.coeff (2 * s) = (u01⁻¹) ^ 2 := by
      rw [hw1z_c, hZL0_c, mul_comm, mul_assoc, inv_mul_cancel₀ hA0, mul_one]
    have hprod2 : w2_nz.coeff 0 * w2_z.coeff (2 * s) = (u01⁻¹) ^ 2 := by
      rw [hw2z_c, hZL1_c, mul_comm, mul_assoc, inv_mul_cancel₀ hB0, mul_one]
    let M0 : κ := T_0 ^ 2 * (((2 * s : ℤ) : κ)) * (((2 * s + k_t - 1 : ℤ) : κ))
    change u01 ^ 3 * w2_nz.coeff 0 = M0 * w1_z.coeff (2 * s) at hlhs1_c
    change -u01 ^ 3 * w1_nz.coeff 0 = M0 * w2_z.coeff (2 * s) at hlhs2_c
    have h2zero : (2 : κ) * u01 ^ 3 * w1_nz.coeff 0 * w2_nz.coeff 0 = 0 := by
      linear_combination
        w1_nz.coeff 0 * hlhs1_c - w2_nz.coeff 0 * hlhs2_c + M0 * hprod1 - M0 * hprod2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : κ) ≠ 0)
      (pow_ne_zero 3 hu01_ne)) hA0) hB0 h2zero
  -- Check Newton difference equations for `uM, vP` and `uP, vM`:
  have hB_bound : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ k : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q k).orderTop) →
      ((0 : ℤ) : WithTop ℤ) ≤
        ((M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
          (M.r 2) ^ 3 * (q 3 - q 0)).orderTop ∧
      ((0 : ℤ) : WithTop ℤ) ≤
        ((M.r 3) ^ 3 * (q 1 - q 2) + (M.r 5) ^ 3 * (q 3 - q 2) -
          (M.r 2) ^ 3 * (q 3 - q 0)).orderTop := by
    intro q hq
    have hr3_nn : ∀ e ∈ ({2, 3, 4, 5} : Finset (Fin 6)),
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := fun e he => by
      have h1 := hr_nn e he
      have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
        rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
      rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge h2 h1
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 3, 4, 5} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr3_nn e he) (orderTop_sub_ge (hq a) (hq b))
    exact ⟨orderTop_sub_ge
        (orderTop_add_ge (hterm 3 (by decide) 2 1) (hterm 4 (by decide) 3 1))
        (hterm 2 (by decide) 3 0),
      orderTop_sub_ge
        (orderTop_add_ge (hterm 3 (by decide) 1 2) (hterm 5 (by decide) 3 2))
        (hterm 2 (by decide) 3 0)⟩
  have hNewt_diff : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, τ_inv * derivLaurent (τ_inv * derivLaurent (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      (τ_inv * derivLaurent (τ_inv * derivLaurent (q 1 - q 0)) =
        -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
          ((M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
            (M.r 2) ^ 3 * (q 3 - q 0))) ∧
      (τ_inv * derivLaurent (τ_inv * derivLaurent (q 2 - q 0)) =
        -2 * (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 0) ^ 3 * (q 1 - q 0) +
          ((M.r 3) ^ 3 * (q 1 - q 2) + (M.r 5) ^ 3 * (q 3 - q 2) -
            (M.r 2) ^ 3 * (q 3 - q 0))) := by
    intro q hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2
    have he01 : edgeOfPair 0 1 = 0 := rfl
    have he02 : edgeOfPair 0 2 = 1 := rfl
    have he03 : edgeOfPair 0 3 = 2 := rfl
    have he10 : edgeOfPair 1 0 = 0 := rfl
    have he12 : edgeOfPair 1 2 = 3 := rfl
    have he13 : edgeOfPair 1 3 = 4 := rfl
    have he20 : edgeOfPair 2 0 = 1 := rfl
    have he21 : edgeOfPair 2 1 = 3 := rfl
    have he23 : edgeOfPair 2 3 = 5 := rfl
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, he01, he02, he03, he10, he12, he13, he20, he21, he23] at h0 h1 h2
    constructor
    · rw [map_sub, mul_sub, map_sub, mul_sub, h1, h0]; ring
    · rw [map_sub, mul_sub, map_sub, mul_sub, h2, h0]; ring
  rcases hbranch with ⟨huP_ne0, hvM_ne0⟩ | ⟨huM_ne0, hvP_ne0⟩
  · exact hkill uP uM vP vM _ _ huP_nn hvM_nn huP_ne0 hvM_ne0 hu_prod
      (by rw [mul_comm]; exact hv_prod)
      (hB_bound qM hqM_nn).1 (hB_bound qP hqP_nn).2
      (hNewt_diff qM M.hNewton_minus).1 (hNewt_diff qP M.hNewton_plus).2
  · exact hkill uM uP vM vP _ _ huM_nn hvP_nn huM_ne0 hvP_ne0
      (by rw [mul_comm]; exact hu_prod) hv_prod
      (hB_bound qP hqP_nn).1 (hB_bound qM hqM_nn).2
      (hNewt_diff qP M.hNewton_plus).1 (hNewt_diff qM M.hNewton_minus).2

namespace LaurentPhaseArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ)

/-- At any finite-shape place (`∀ e, 0 ≤ (A.d e).order`) where `< 3` distances vanish, either `0`
distances vanish or exactly `2` complementary distances (`{0, 5}`, `{1, 4}`, or `{2, 3}`) vanish;
in all cases, all three complementary partial potentials `A.r 0 + A.r 5`, `A.r 1 + A.r 4`,
`A.r 2 + A.r 3` have `0 ≤ orderTop` (`saari_equal_mass.tex:5148–5156`, `0 sorry`). -/
theorem complementary_potentials_holomorphic_of_lt_three_zeros
    (hfin : ∀ e : Fin 6, 0 ≤ (A.d e).order)
    (hlt3 : maskCount (fun e : Fin 6 => decide (1 ≤ (A.d e).order)) < 3) :
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 0 + A.r 5).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 1 + A.r 4).orderTop) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (A.r 2 + A.r 3).orderTop) := by
  let zmask : Fin 6 → Bool := fun e => decide (1 ≤ (A.d e).order)
  have hcases : maskCount zmask = 0 ∨ maskCount zmask = 1 ∨ maskCount zmask = 2 := by
    change maskCount zmask < 3 at hlt3; omega
  rcases hcases with h0 | h1 | h2
  · -- `0` vanishing edges: every `A.r e` has `0 ≤ orderTop`!
    have hall : ∀ e : Fin 6, ((0 : ℤ) : WithTop ℤ) ≤ (A.r e).orderTop := by
      intro e
      have hnot : zmask e = false := by
        cases hze : zmask e
        · rfl
        · exfalso
          have hpos : 1 ≤ maskCount zmask :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hze⟩⟩
          omega
      have hd0 : (A.d e).order ≤ 0 := by
        dsimp [zmask] at hnot
        have := of_decide_eq_false hnot
        omega
      exact A.r_orderTop_nonneg_of_d_order_nonpos hd0
    exact ⟨orderTop_add_ge (hall 0) (hall 5),
           orderTop_add_ge (hall 1) (hall 4),
           orderTop_add_ge (hall 2) (hall 3)⟩
  · exact False.elim (A.no_single_vanishing_edge hfin h1)
  · -- `2` vanishing edges: rule out adjacent pairs using `FiniteInertialLaurentModel`!
    obtain ⟨σ, hσ_adj | hσ_compl⟩ := exists_perm_of_maskCount_eq_two h2
    · exfalso
      have hfinZ : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop :=
        A.finite_shape_iff_order_d_nonneg.mpr hfin
      let M0 := A.finiteInertialModel hfinZ
      obtain ⟨_, _, _, _, _, hM0_d⟩ := A.finiteInertialModel_spec hfinZ
      let M := M0.perm σ
      have hMd : ∀ e : Fin 6, M.d e = A.d (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)) :=
        fun e => congrFun hM0_d _
      have he_iff : ∀ e : Fin 6, (1 ≤ (M.d e).order) ↔ (e = 0 ∨ e = 1) := by
        intro e
        have h := hσ_adj e
        dsimp [permEdgeMask, zmask] at h
        rw [hMd e]
        simpa only [decide_eq_decide] using h
      have hz0 : 1 ≤ (M.d 0).order := (he_iff 0).mpr (Or.inl rfl)
      have hz1 : 1 ≤ (M.d 1).order := (he_iff 1).mpr (Or.inr rfl)
      have hn : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → (M.d e).order = 0 := by
        intro e hne0 hne1
        have hge : 0 ≤ (M.d e).order := by rw [hMd e]; exact hfin _
        have hnot : ¬(1 ≤ (M.d e).order) := by rw [he_iff e]; tauto
        omega
      exact M.no_canonical_adj_two_zeros hz0 hz1
        (hn 2 (by decide) (by decide)) (hn 3 (by decide) (by decide))
        (hn 4 (by decide) (by decide)) (hn 5 (by decide) (by decide))
    · -- `permEdgeMask σ zmask = {0, 5}`, so `zmask` itself is `{0, 5}`, `{1, 4}`, or `{2, 3}`!
      have hz_compl :
          (∀ e : Fin 6, zmask e = decide (e = 0 ∨ e = 5)) ∨
          (∀ e : Fin 6, zmask e = decide (e = 1 ∨ e = 4)) ∨
          (∀ e : Fin 6, zmask e = decide (e = 2 ∨ e = 3)) := by
        have hdisj :
            ∀ i0 i1 i2 i3 : Fin 4,
              i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
              (∀ e : Fin 6, decide (e = edgeOfPair i0 i1 ∨ e = edgeOfPair i2 i3) =
                decide (e = 0 ∨ e = 5)) ∨
              (∀ e : Fin 6, decide (e = edgeOfPair i0 i1 ∨ e = edgeOfPair i2 i3) =
                decide (e = 1 ∨ e = 4)) ∨
              (∀ e : Fin 6, decide (e = edgeOfPair i0 i1 ∨ e = edgeOfPair i2 i3) =
                decide (e = 2 ∨ e = 3)) := by
          decide
        have he0 := hσ_compl 0
        have he5 := hσ_compl 5
        dsimp [permEdgeMask, sqDistPair, Matrix.cons_val] at he0 he5
        have hcount := h2
        have hsub : ∀ e : Fin 6,
            decide (e = edgeOfPair (σ 0) (σ 1) ∨ e = edgeOfPair (σ 2) (σ 3)) = true →
            zmask e = true := by
          intro e htr
          rcases of_decide_eq_true htr with rfl | rfl
          · exact he0
          · exact he5
        have h_eq_mask : ∀ c : Fin 64, ∀ e1 e2 : Fin 6,
            e1 ≠ e2 →
            maskCount (maskOfCode c) = 2 →
            maskOfCode c e1 = true →
            maskOfCode c e2 = true →
            ∀ e : Fin 6, maskOfCode c e = decide (e = e1 ∨ e = e2) := by
          decide
        have hne_05 : edgeOfPair (σ 0) (σ 1) ≠ edgeOfPair (σ 2) (σ 3) := by
          have hne_fn : ∀ i0 i1 i2 i3 : Fin 4,
              i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
              edgeOfPair i0 i1 ≠ edgeOfPair i2 i3 := by
            decide
          exact hne_fn (σ 0) (σ 1) (σ 2) (σ 3)
            (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
            (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        have hmc : maskOfCode (codeOfMask zmask) = zmask := funext (maskOfCode_codeOfMask zmask)
        have hm_eq := h_eq_mask (codeOfMask zmask)
          (edgeOfPair (σ 0) (σ 1)) (edgeOfPair (σ 2) (σ 3)) hne_05
          (by rwa [hmc]) (by rwa [hmc]) (by rwa [hmc])
        simp_rw [hmc] at hm_eq
        rcases hdisj (σ 0) (σ 1) (σ 2) (σ 3)
          (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
          (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
          with h05 | h14 | h23
        · exact Or.inl fun e => (hm_eq e).trans (h05 e)
        · exact Or.inr (Or.inl fun e => (hm_eq e).trans (h14 e))
        · exact Or.inr (Or.inr fun e => (hm_eq e).trans (h23 e))
      -- Whenever `zmask` is one of the 3 complementary pairs, the other 2 pairs have `0 ≤ orderTop`
      -- directly, and the vanishing pair equals `C(U0)` minus the other 2 pairs!
      have hpair_holo : ∀ (a1 a2 b1 b2 c1 c2 : Fin 6),
          A.r a1 + A.r a2 + (A.r b1 + A.r b2) + (A.r c1 + A.r c2) =
            HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) →
          zmask b1 = false → zmask b2 = false → zmask c1 = false → zmask c2 = false →
          (((0 : ℤ) : WithTop ℤ) ≤ (A.r a1 + A.r a2).orderTop) ∧
          (((0 : ℤ) : WithTop ℤ) ≤ (A.r b1 + A.r b2).orderTop) ∧
          (((0 : ℤ) : WithTop ℤ) ≤ (A.r c1 + A.r c2).orderTop) := by
        intro a1 a2 b1 b2 c1 c2 hsum hb1 hb2 hc1 hc2
        have hnn : ∀ e : Fin 6, zmask e = false → ((0 : ℤ) : WithTop ℤ) ≤ (A.r e).orderTop := by
          intro e hf
          have hnot := of_decide_eq_false hf
          exact A.r_orderTop_nonneg_of_d_order_nonpos (by omega)
        have hB : ((0 : ℤ) : WithTop ℤ) ≤ (A.r b1 + A.r b2).orderTop :=
          orderTop_add_ge (hnn b1 hb1) (hnn b2 hb2)
        have hC : ((0 : ℤ) : WithTop ℤ) ≤ (A.r c1 + A.r c2).orderTop :=
          orderTop_add_ge (hnn c1 hc1) (hnn c2 hc2)
        have hA_eq : A.r a1 + A.r a2 =
            HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) - (A.r b1 + A.r b2) - (A.r c1 + A.r c2) := by
          linear_combination hsum
        rw [hA_eq]
        exact ⟨orderTop_sub_ge (orderTop_sub_ge
          (orderTop_C_nonneg (algebraMap ℂ κ (A.U0 : ℂ))) hB) hC, hB, hC⟩
      have htot : (∑ e : Fin 6, A.r e) = HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) := A.hr_sum
      rw [Fin.sum_univ_six] at htot
      rcases hz_compl with h05 | h14 | h23
      · obtain ⟨hA, hB, hC⟩ := hpair_holo 0 5 1 4 2 3 (by linear_combination htot)
          (by rw [h05 1]; decide) (by rw [h05 4]; decide)
          (by rw [h05 2]; decide) (by rw [h05 3]; decide)
        exact ⟨hA, hB, hC⟩
      · obtain ⟨hA, hB, hC⟩ := hpair_holo 1 4 0 5 2 3 (by linear_combination htot)
          (by rw [h14 0]; decide) (by rw [h14 5]; decide)
          (by rw [h14 2]; decide) (by rw [h14 3]; decide)
        exact ⟨hB, hA, hC⟩
      · obtain ⟨hA, hB, hC⟩ := hpair_holo 2 3 0 5 1 4 (by linear_combination htot)
          (by rw [h23 0]; decide) (by rw [h23 5]; decide)
          (by rw [h23 1]; decide) (by rw [h23 4]; decide)
        exact ⟨hB, hC, hA⟩

end LaurentPhaseArc

/-! ## 2. Infinity Star Theorem, Hermitian Force Negative-Definiteness, & `1 ≤ k` (`0 sorry`) -/

/-- Pure `ℂ` Hermitian negative-definiteness of the internal triangle force matrix with positive
inverse-distance weights `C_a, C_b, C_c > 0` on the centered plane `P 0 + P 1 + P 2 = 0` (`0 sorry`). -/
lemma star_inner_internal_force_neg {C_a C_b C_c : ℝ}
    (ha : 0 < C_a) (hb : 0 < C_b) (hc : 0 < C_c)
    {p0 p1 p2 : ℂ} (hsum : p0 + p1 + p2 = 0) (hne : p0 ≠ 0 ∨ p1 ≠ 0 ∨ p2 ≠ 0) :
    let F0 : ℂ := ((C_a ^ 3 : ℝ) : ℂ) * (p1 - p0) + ((C_b ^ 3 : ℝ) : ℂ) * (p2 - p0)
    let F1 : ℂ := ((C_a ^ 3 : ℝ) : ℂ) * (p0 - p1) + ((C_c ^ 3 : ℝ) : ℂ) * (p2 - p1)
    let F2 : ℂ := ((C_b ^ 3 : ℝ) : ℂ) * (p0 - p2) + ((C_c ^ 3 : ℝ) : ℂ) * (p1 - p2)
    (∃ neg_e : ℝ, neg_e < 0 ∧
      star p0 * F0 + star p1 * F1 + star p2 * F2 = (neg_e : ℂ)) ∧
    (0 < Complex.normSq p0 + Complex.normSq p1 + Complex.normSq p2) ∧
    (F0 ≠ 0 ∨ F1 ≠ 0 ∨ F2 ≠ 0) := by
  intro F0 F1 F2
  let E : ℝ := C_a ^ 3 * Complex.normSq (p1 - p0) +
    C_b ^ 3 * Complex.normSq (p2 - p0) + C_c ^ 3 * Complex.normSq (p2 - p1)
  have hpair : ∀ a b : ℂ, star a * (b - a) + star b * (a - b) =
      -((Complex.normSq (b - a) : ℝ) : ℂ) := by
    intro a b
    simp only [Complex.star_def]
    have h1 : (starRingEnd ℂ) a * (b - a) + (starRingEnd ℂ) b * (a - b) =
        -((b - a) * (starRingEnd ℂ) (b - a)) := by
      rw [map_sub]; ring
    rw [h1, Complex.mul_conj]
  have hid : star p0 * F0 + star p1 * F1 + star p2 * F2 = ((-E : ℝ) : ℂ) := by
    dsimp [F0, F1, F2, E]
    push_cast
    calc star p0 * (↑C_a ^ 3 * (p1 - p0) + ↑C_b ^ 3 * (p2 - p0)) +
            star p1 * (↑C_a ^ 3 * (p0 - p1) + ↑C_c ^ 3 * (p2 - p1)) +
            star p2 * (↑C_b ^ 3 * (p0 - p2) + ↑C_c ^ 3 * (p1 - p2))
        = ↑C_a ^ 3 * (star p0 * (p1 - p0) + star p1 * (p0 - p1)) +
            ↑C_b ^ 3 * (star p0 * (p2 - p0) + star p2 * (p0 - p2)) +
            ↑C_c ^ 3 * (star p1 * (p2 - p1) + star p2 * (p1 - p2)) := by ring
      _ = -(↑C_a ^ 3 * ↑(Complex.normSq (p1 - p0)) + ↑C_b ^ 3 * ↑(Complex.normSq (p2 - p0)) +
            ↑C_c ^ 3 * ↑(Complex.normSq (p2 - p1))) := by
          rw [hpair p0 p1, hpair p0 p2, hpair p1 p2]; ring
  have hnorm_pos : 0 < Complex.normSq p0 + Complex.normSq p1 + Complex.normSq p2 := by
    have h0_nn := Complex.normSq_nonneg p0
    have h1_nn := Complex.normSq_nonneg p1
    have h2_nn := Complex.normSq_nonneg p2
    rcases hne with h0 | h1 | h2
    · have := Complex.normSq_pos.mpr h0; linarith
    · have := Complex.normSq_pos.mpr h1; linarith
    · have := Complex.normSq_pos.mpr h2; linarith
  have hdiff_ne : p1 - p0 ≠ 0 ∨ p2 - p0 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hp1 : p1 = p0 := sub_eq_zero.mp hboth.1
    have hp2 : p2 = p0 := sub_eq_zero.mp hboth.2
    rw [hp1, hp2] at hsum hne
    have hp0_0 : p0 = 0 := by
      have h3 : (3 : ℂ) * p0 = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    rcases hne with h | h | h <;> exact h hp0_0
  have hE_pos : 0 < E := by
    dsimp [E]
    have ha3 : 0 < C_a ^ 3 := pow_pos ha 3
    have hb3 : 0 < C_b ^ 3 := pow_pos hb 3
    have hc3 : 0 < C_c ^ 3 := pow_pos hc 3
    have hn1 := Complex.normSq_nonneg (p1 - p0)
    have hn2 := Complex.normSq_nonneg (p2 - p0)
    have hn3 := Complex.normSq_nonneg (p2 - p1)
    rcases hdiff_ne with hd1 | hd2
    · have hp := Complex.normSq_pos.mpr hd1
      nlinarith
    · have hp := Complex.normSq_pos.mpr hd2
      nlinarith
  refine ⟨⟨-E, by linarith, hid⟩, hnorm_pos, ?_⟩
  by_contra hall0
  push Not at hall0
  rcases hall0 with ⟨hz0, hz1, hz2⟩
  rw [hz0, hz1, hz2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hid
  have hE0 : -E = 0 := Complex.ofReal_eq_zero.mp hid.symm
  linarith

/-- Pure `ℝ` collinear central-configuration exclusion (`saari_equal_mass.tex:5288–5303`, `0 sorry`):
no real ratio `ρ ∉ {0, 1, -1, 1/2, 2}` and `μ_r > 0` can satisfy the collinear eigenvalue equations
with positive inverse-cube weights `1, |ρ|⁻³, |ρ - 1|⁻³`. -/
private lemma collinear_star_limit_impossible {ρ μ_r : ℝ} (hμ : 0 < μ_r)
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρ_m1 : ρ ≠ -1) (hρ_half : 2 * ρ - 1 ≠ 0) (hρ_2 : ρ ≠ 2)
    (heq0 : μ_r * (1 + ρ) = 1 + ρ * |ρ|⁻¹ ^ 3)
    (heq1 : μ_r * (2 - ρ) = 1 - (ρ - 1) * |ρ - 1|⁻¹ ^ 3)
    (heq2 : μ_r * (2 * ρ - 1) = ρ * |ρ|⁻¹ ^ 3 + (ρ - 1) * |ρ - 1|⁻¹ ^ 3) : False := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · -- `ρ < 0`: body `0` is the middle body; `heq0` gives `μ_r * (1 + ρ) = 1 - ρ⁻² = (1 + ρ) * (1 - ρ) / ρ^2`?
    -- Check sign: `ρ = -t` (`t > 0`, `t ≠ 1`): `1 + (-t) * t⁻³ = 1 - t⁻² = (t^2 - 1) / t^2 = -(1 - t)*(1 + t)/t^2`!
    let t : ℝ := -ρ
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_ne1 : 1 - t ≠ 0 := by dsimp [t]; intro h; apply hρ_m1; linarith
    have habs : |ρ| = t := by dsimp [t]; exact abs_of_neg hneg
    rw [habs] at heq0
    have hmul := congrArg (fun x => x * t ^ 3) heq0
    have hrhs : (1 + ρ * t⁻¹ ^ 3) * t ^ 3 = t * (t ^ 2 - 1) := by
      have hi : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_pos.ne'
      dsimp [t]
      calc (1 + ρ * (-ρ)⁻¹ ^ 3) * (-ρ) ^ 3
          = (-ρ) ^ 3 + ρ * ((-ρ)⁻¹ * (-ρ)) ^ 3 := by ring
        _ = (-ρ) ^ 3 + ρ * 1 ^ 3 := by rw [hi]
        _ = (-ρ) * ((-ρ) ^ 2 - 1) := by ring
    have hlhs : μ_r * (1 + ρ) * t ^ 3 = μ_r * (1 - t) * t ^ 3 := by dsimp [t]; ring
    rw [hlhs, hrhs] at hmul
    have hfac : (1 - t) * (μ_r * t ^ 3 + t * (1 + t)) = 0 := by linear_combination hmul
    have hpos_sum : 0 < μ_r * t ^ 3 + t * (1 + t) := by positivity
    exact hpos_sum.ne' ((mul_eq_zero.mp hfac).resolve_left ht_ne1)
  · exact hρ0 rfl
  · rcases lt_trichotomy ρ 1 with hlt1 | rfl | hgt1
    · -- `0 < ρ < 1`: body `2` is the middle body (`heq2`)!
      have hs_pos : 0 < 1 - ρ := by linarith
      have habs0 : |ρ| = ρ := abs_of_pos hpos
      have habs1 : |ρ - 1| = 1 - ρ := by
        rw [abs_of_neg (by linarith : ρ - 1 < 0)]; ring
      rw [habs0, habs1] at heq2
      have hmul := congrArg (fun x => x * (ρ ^ 3 * (1 - ρ) ^ 3)) heq2
      have hi0 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hpos.ne'
      have hi1 : (1 - ρ)⁻¹ * (1 - ρ) = 1 := inv_mul_cancel₀ hs_pos.ne'
      have hrhs : (ρ * ρ⁻¹ ^ 3 + (ρ - 1) * (1 - ρ)⁻¹ ^ 3) * (ρ ^ 3 * (1 - ρ) ^ 3) =
          -(2 * ρ - 1) * ρ * (1 - ρ) := by
        calc (ρ * ρ⁻¹ ^ 3 + (ρ - 1) * (1 - ρ)⁻¹ ^ 3) * (ρ ^ 3 * (1 - ρ) ^ 3)
            = ρ * (ρ⁻¹ * ρ) ^ 3 * (1 - ρ) ^ 3 +
                (ρ - 1) * ρ ^ 3 * ((1 - ρ)⁻¹ * (1 - ρ)) ^ 3 := by ring
          _ = ρ * 1 ^ 3 * (1 - ρ) ^ 3 + (ρ - 1) * ρ ^ 3 * 1 ^ 3 := by rw [hi0, hi1]
          _ = -(2 * ρ - 1) * ρ * (1 - ρ) := by ring
      rw [hrhs] at hmul
      have hfac : (2 * ρ - 1) * (μ_r * ρ ^ 3 * (1 - ρ) ^ 3 + ρ * (1 - ρ)) = 0 := by
        linear_combination hmul
      have hpos_sum : 0 < μ_r * ρ ^ 3 * (1 - ρ) ^ 3 + ρ * (1 - ρ) := by positivity
      exact hpos_sum.ne' ((mul_eq_zero.mp hfac).resolve_left hρ_half)
    · exact hρ1 rfl
    · -- `1 < ρ`: body `1` is the middle body (`heq1`)!
      let s : ℝ := ρ - 1
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_ne1 : 1 - s ≠ 0 := by dsimp [s]; intro h; apply hρ_2; linarith
      have habs1 : |ρ - 1| = s := abs_of_pos hs_pos
      rw [habs1] at heq1
      have hmul := congrArg (fun x => x * s ^ 3) heq1
      have hi1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
      have hrhs : (1 - (ρ - 1) * s⁻¹ ^ 3) * s ^ 3 = s * (s ^ 2 - 1) := by
        change (1 - s * s⁻¹ ^ 3) * s ^ 3 = s * (s ^ 2 - 1)
        calc (1 - s * s⁻¹ ^ 3) * s ^ 3 = s ^ 3 - s * (s⁻¹ * s) ^ 3 := by ring
          _ = s ^ 3 - s * 1 ^ 3 := by rw [hi1]
          _ = s * (s ^ 2 - 1) := by ring
      have hlhs : μ_r * (2 - ρ) * s ^ 3 = μ_r * (1 - s) * s ^ 3 := by dsimp [s]; ring
      rw [hlhs, hrhs] at hmul
      have hfac : (1 - s) * (μ_r * s ^ 3 + s * (1 + s)) = 0 := by linear_combination hmul
      have hpos_sum : 0 < μ_r * s ^ 3 + s * (1 + s) := by positivity
      exact hpos_sum.ne' ((mul_eq_zero.mp hfac).resolve_left hs_ne1)

namespace CovariantCircularArc

/-- **Shape-Infinity Time-Pole Positivity (`1 ≤ C.τ_inv.order`, `0 sorry`):**
In any leading-`(-n)` frame (`n ≥ 1`, `∀ k, -n ≤ (qP k).orderTop`, `∀ k, -n ≤ (qM k).orderTop`)
with `∃ i, (qP i).coeff (-n) ≠ 0`, `∃ j, (qM j).coeff (-n) ≠ 0`, and no distance zeros
(`∀ a b, a ≠ b → 0 ≤ (C.rM a b).orderTop`), the time derivative `τ_inv` has positive order
`1 ≤ C.τ_inv.order`. -/
theorem time_pole_pos_of_no_distance_zeros
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (C : CovariantCircularArc κ) {n : ℤ} (hn : 1 ≤ n)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop)
    (hP_nz : ∃ i : Fin 4, (C.qP i).coeff (-n) ≠ 0)
    (hM_nz : ∃ j : Fin 4, (C.qM j).coeff (-n) ≠ 0)
    (hr_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ (C.rM a b).orderTop) :
    1 ≤ C.τ_inv.order := by
  obtain ⟨i0, hi0⟩ := hP_nz
  obtain ⟨j0, hj0⟩ := hM_nz
  have hr3_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ ((C.rM a b) ^ 3).orderTop := by
    intro a b hab
    have h1 := hr_nn a b hab
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((C.rM a b) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
    rw [show (C.rM a b) ^ 3 = (C.rM a b) ^ 2 * C.rM a b by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge h2 h1
  have haccP_ge : ((-n : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i0))).orderTop := by
    rw [C.Dp_sq_qP i0]
    refine orderTop_sum_ge _ _ (-n) fun l hl => ?_
    rw [show (-n : ℤ) = 0 + (-n) by omega]
    exact orderTop_mul_ge (hr3_nn i0 l (Finset.ne_of_mem_erase hl).symm)
      (orderTop_sub_ge (hP l) (hP i0))
  have haccM_ge : ((-n : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM j0))).orderTop := by
    rw [C.Dm_sq_qM j0]
    refine orderTop_sum_ge _ _ (-n) fun l hl => ?_
    rw [show (-n : ℤ) = 0 + (-n) by omega]
    exact orderTop_mul_ge (hr3_nn j0 l (Finset.ne_of_mem_erase hl).symm)
      (orderTop_sub_ge (hM l) (hM j0))
  by_cases hreg1 : C.i_ω ≠ 0 ∧ C.i_ω.order < C.τ_inv.order - 1
  · obtain ⟨hP_ne, hP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hP i0, hi0⟩
    obtain ⟨hg_ne, hg_ord, _⟩ := order_covDeriv_sq_of_lt C.hτ_ne hreg1.1 hP_ne hreg1.2
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, hg_ord, hP_ord, WithTop.coe_le_coe]
      at haccP_ge
    have hlt := hreg1.2
    omega
  · -- Regime 2: `-1 ≤ (C.i_ω * C.τ_inv⁻¹).orderTop`!
    have hα : ((-1 : ℤ) : WithTop ℤ) ≤ (C.i_ω * C.τ_inv⁻¹).orderTop := by
      by_cases hω0 : C.i_ω = 0
      · rw [hω0, zero_mul]; simp
      · have hge : C.τ_inv.order - 1 ≤ C.i_ω.order := by
          by_contra hlt; push Not at hlt; exact hreg1 ⟨hω0, hlt⟩
        obtain ⟨hinv_ord, _⟩ := order_inv_laurent C.hτ_ne
        have hp_ne : C.i_ω * C.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero C.hτ_ne)
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp_ne,
            HahnSeries.order_mul hω0 (inv_ne_zero C.hτ_ne), hinv_ord, WithTop.coe_le_coe]
        omega
    have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ (-C.i_ω * C.τ_inv⁻¹).orderTop := by
      rw [neg_mul, orderTop_neg_eq]; exact hα
    by_contra hk_le0
    let k : ℤ := C.τ_inv.order
    have hk0 : k ≤ 0 := by dsimp [k]; omega
    let c_α : κ := (C.i_ω * C.τ_inv⁻¹).coeff (-1)
    have hc_neg : (-C.i_ω * C.τ_inv⁻¹).coeff (-1) = -c_α := by
      rw [neg_mul, HahnSeries.coeff_neg]
    have hT_ne : C.τ_inv.coeff k ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr C.hτ_ne
    obtain ⟨_, hcP⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα (hP i0)
    obtain ⟨_, hcM⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα_neg (hM j0)
    have hP0 : (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i0))).coeff
        (-n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -n + 2 * k - 2 < -n)).trans_le haccP_ge)
    have hM0 : (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM j0))).coeff
        (-n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -n + 2 * k - 2 < -n)).trans_le haccM_ge)
    change _ = (C.τ_inv.coeff k) ^ 2 * (((-n : ℤ) : κ) + c_α) *
      (((-n + k - 1 : ℤ) : κ) + c_α) * (C.qP i0).coeff (-n) at hcP
    rw [hP0] at hcP
    rw [hM0, hc_neg] at hcM
    change (0 : κ) = (C.τ_inv.coeff k) ^ 2 * (((-n : ℤ) : κ) + -c_α) *
      (((-n + k - 1 : ℤ) : κ) + -c_α) * (C.qM j0).coeff (-n) at hcM
    have hfP : (((-n : ℤ) : κ) + c_α) * (((-n + k - 1 : ℤ) : κ) + c_α) = 0 := by
      have h1 := ((mul_eq_zero.mp hcP.symm).resolve_right hi0)
      have h2 : (C.τ_inv.coeff k) ^ 2 *
          ((((-n : ℤ) : κ) + c_α) * (((-n + k - 1 : ℤ) : κ) + c_α)) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hT_ne)
    have hfM : (((-n : ℤ) : κ) + -c_α) * (((-n + k - 1 : ℤ) : κ) + -c_α) = 0 := by
      have h1 := ((mul_eq_zero.mp hcM.symm).resolve_right hj0)
      have h2 : (C.τ_inv.coeff k) ^ 2 *
          ((((-n : ℤ) : κ) + -c_α) * (((-n + k - 1 : ℤ) : κ) + -c_α)) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hT_ne)
    have hpos_int : ∃ a : ℤ, 1 ≤ a ∧ c_α = (a : κ) := by
      rcases mul_eq_zero.mp hfP with h1 | h2
      · refine ⟨n, hn, ?_⟩
        have : c_α = -((-n : ℤ) : κ) := by linear_combination h1
        rw [this, ← Int.cast_neg, neg_neg]
      · refine ⟨n - k + 1, by omega, ?_⟩
        have : c_α = -(((-n + k - 1 : ℤ) : κ)) := by linear_combination h2
        rw [this, ← Int.cast_neg, show -(-n + k - 1) = n - k + 1 by omega]
    have hneg_int : ∃ b : ℤ, b ≤ -1 ∧ c_α = (b : κ) := by
      rcases mul_eq_zero.mp hfM with h1 | h2
      · refine ⟨-n, by omega, ?_⟩
        linear_combination -h1
      · refine ⟨-n + k - 1, by omega, ?_⟩
        linear_combination -h2
    obtain ⟨a, ha, hca⟩ := hpos_int
    obtain ⟨b, hb, hcb⟩ := hneg_int
    have hab : a = b := Int.cast_injective (hca.symm.trans hcb)
    omega

/-- **Exclusion of 2 Adjacent Maximal Poles with Finite 3rd Star Edge (`saari_equal_mass.tex:5169–5188`, `0 sorry`):**
If `(0, 3)` and `(1, 3)` have maximal pole order `-n` (`n ≥ 1`), all other edges have order `> -n`
and `≤ 0`, and `(2, 3)` has order `0`, contradiction! -/
theorem exclude_two_adj_poles_with_finite_third
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (C : CovariantCircularArc κ) {n : ℤ} (hn : 1 ≤ n)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax0 : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ 0)
    (hp03 : (C.dM 0 3).order = -n) (hp13 : (C.dM 1 3).order = -n)
    (hnon01 : -n < (C.dM 0 1).order) (hnon02 : -n < (C.dM 0 2).order)
    (hnon12 : -n < (C.dM 1 2).order) (hfin23 : (C.dM 2 3).order = 0) : False := by
  have hne03 : (0 : Fin 4) ≠ 3 := by decide
  let R0 := C.reorient hne03
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne03 hn hmin hp03
  obtain ⟨hsumP0, hsumM0, hIn00, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hsumP0 hsumM0 hIn00 hPM0
  have hZ0 : ∀ {a b : Fin 4} (hab : a ≠ b), -n < (C.dM a b).order →
      ((R0.dM a b) ^ 2).coeff (-2 * n) = 0 := by
    intro a b hab hgt
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM a b).orderTop + (C.dM a b).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hab), ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  -- Internal triangle `{0, 1, 2}` has `Z_lead = 0`, so either all `M` or all `P` agree on `{0, 1, 2}`:
  have htri_eq :
      ((R0.qM 1).coeff (-n) = (R0.qM 0).coeff (-n) ∧ (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n)) ∨
      ((R0.qP 1).coeff (-n) = (R0.qP 0).coeff (-n) ∧ (R0.qP 2).coeff (-n) = (R0.qP 0).coeff (-n)) := by
    have hz01 := (hPM0 0 1).trans (hZ0 (by decide) hnon01)
    have hz02 := (hPM0 0 2).trans (hZ0 (by decide) hnon02)
    have hz12 := (hPM0 1 2).trans (hZ0 (by decide) hnon12)
    rcases mul_eq_zero.mp hz01 with hP01 | hM01
    · rcases mul_eq_zero.mp hz02 with hP02 | hM02
      · exact Or.inr ⟨sub_eq_zero.mp hP01, sub_eq_zero.mp hP02⟩
      · rcases mul_eq_zero.mp hz12 with hP12 | hM12
        · exact Or.inr ⟨sub_eq_zero.mp hP01, (sub_eq_zero.mp hP12).trans (sub_eq_zero.mp hP01)⟩
        · exact Or.inl ⟨(sub_eq_zero.mp hM12).symm.trans (sub_eq_zero.mp hM02),
            sub_eq_zero.mp hM02⟩
    · rcases mul_eq_zero.mp hz02 with hP02 | hM02
      · rcases mul_eq_zero.mp hz12 with hP12 | hM12
        · exact Or.inr ⟨(sub_eq_zero.mp hP12).symm.trans (sub_eq_zero.mp hP02),
            sub_eq_zero.mp hP02⟩
        · exact Or.inl ⟨sub_eq_zero.mp hM01, (sub_eq_zero.mp hM12).trans (sub_eq_zero.mp hM01)⟩
      · exact Or.inl ⟨sub_eq_zero.mp hM01, sub_eq_zero.mp hM02⟩
  let R : CovariantCircularArc κ :=
    @ite _ ((R0.qM 1).coeff (-n) = (R0.qM 0).coeff (-n) ∧
       (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n))
      (Classical.propDecidable _) R0 R0.conjSwap
  have hR_dM : R.dM = C.dM := by
    dsimp only [R]; split_ifs
    · rfl
    · rfl
  have hR_rM : R.rM = C.rM := by
    dsimp only [R]; split_ifs
    · rfl
    · rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k; dsimp only [R]; split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k; dsimp only [R]; split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  have hM_tri : (R.qM 1).coeff (-n) = (R.qM 0).coeff (-n) ∧
      (R.qM 2).coeff (-n) = (R.qM 0).coeff (-n) := by
    dsimp only [R]; split_ifs with h
    · exact h
    · exact htri_eq.resolve_left h
  obtain ⟨hsumP, hsumM, hIn0, hPM, _, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hIn0 hPM
  let w : κ := (R.qM 0).coeff (-n)
  have hM3_eq : (R.qM 3).coeff (-n) = -3 * w := by
    rw [Fin.sum_univ_four, hM_tri.1, hM_tri.2] at hsumM
    dsimp [w]; linear_combination hsumM
  have hZ03_ne : ((R.dM 0 3) ^ 2).coeff (-2 * n) ≠ 0 := by
    rw [hR_dM]
    have hd_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM 0 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hne03), hp03]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
    have hc : (C.dM 0 3).coeff (-n) ≠ 0 := by
      rw [← hp03]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne03)
    exact mul_ne_zero hc hc
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h03 := hPM 0 3
    rw [hM3_eq, show (R.qM 0).coeff (-n) = w from rfl, hw0] at h03
    have h03' : ((R.dM 0 3) ^ 2).coeff (-2 * n) = 0 := by linear_combination -h03
    exact hZ03_ne h03'
  have hP03_ne : (R.qP 3).coeff (-n) - (R.qP 0).coeff (-n) ≠ 0 := fun h0 => by
    have h03 := hPM 0 3; rw [h0, zero_mul] at h03; exact hZ03_ne h03.symm
  have hP_nz : ∃ i : Fin 4, (R.qP i).coeff (-n) ≠ 0 := by
    by_cases h0 : (R.qP 0).coeff (-n) = 0
    · refine ⟨3, fun h3 => hP03_ne (by rw [h0, h3, sub_self])⟩
    · exact ⟨0, h0⟩
  have hr_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ (R.rM a b).orderTop := by
    intro a b hab
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hab),
        (R.order_rM hab).1, hR_dM, WithTop.coe_le_coe]
    have := hmax0 a b hab; omega
  have hr3_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 3).orderTop := by
    intro a b hab
    have h1 := hr_nn a b hab
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
    rw [show (R.rM a b) ^ 3 = (R.rM a b) ^ 2 * R.rM a b by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge h2 h1
  have hk_ge1 : 1 ≤ R.τ_inv.order :=
    R.time_pole_pos_of_no_distance_zeros hn hPR hMR hP_nz ⟨0, hw_ne⟩ hr_nn
  -- Now compare `Dm^2 (R.qM 0)` (`orderTop ≥ -n + 1`) and `Dm^2 (R.qM 3)` (`exact order -n`):
  have hr03_3 : ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM 0 3) ^ 3).orderTop := by
    have h1 : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 0 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hne03),
          (R.order_rM hne03).1, hR_dM, hp03, neg_neg]
    have h2 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM 0 3) ^ 2).orderTop := by
      rw [sq, show (2 * n : ℤ) = n + n by omega]; exact orderTop_mul_ge h1 h1
    rw [show (R.rM 0 3) ^ 3 = (R.rM 0 3) ^ 2 * R.rM 0 3 by ring,
        show (3 * n : ℤ) = 2 * n + n by omega]
    exact orderTop_mul_ge h2 h1
  have hr13_3 : ((3 * n : ℤ) : WithTop ℤ) ≤ ((R.rM 1 3) ^ 3).orderTop := by
    have h1 : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 1 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero (by decide)),
          (R.order_rM (by decide)).1, hR_dM, hp13, neg_neg]
    have h2 : ((2 * n : ℤ) : WithTop ℤ) ≤ ((R.rM 1 3) ^ 2).orderTop := by
      rw [sq, show (2 * n : ℤ) = n + n by omega]; exact orderTop_mul_ge h1 h1
    rw [show (R.rM 1 3) ^ 3 = (R.rM 1 3) ^ 2 * R.rM 1 3 by ring,
        show (3 * n : ℤ) = 2 * n + n by omega]
    exact orderTop_mul_ge h2 h1
  have hDm0_ge : ((-n + 1 : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 0))).orderTop := by
    rw [R.Dm_sq_qM 0]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, zero_add]
    have h10 : ((-n + 1 : ℤ) : WithTop ℤ) ≤ (R.qM 1 - R.qM 0).orderTop :=
      succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge (hMR 1) (hMR 0))
        (by rw [HahnSeries.coeff_sub, hM_tri.1, sub_self])
    have h20 : ((-n + 1 : ℤ) : WithTop ℤ) ≤ (R.qM 2 - R.qM 0).orderTop :=
      succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge (hMR 2) (hMR 0))
        (by rw [HahnSeries.coeff_sub, hM_tri.2, sub_self])
    refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
    · rw [show (-n + 1 : ℤ) = 0 + (-n + 1) by omega]
      exact orderTop_mul_ge (hr3_nn 0 1 (by decide)) h10
    · rw [show (-n + 1 : ℤ) = 0 + (-n + 1) by omega]
      exact orderTop_mul_ge (hr3_nn 0 2 (by decide)) h20
    · exact (WithTop.coe_le_coe.mpr (by omega : -n + 1 ≤ 3 * n + -n)).trans
        (orderTop_mul_ge hr03_3 (orderTop_sub_ge (hMR 3) (hMR 0)))
  have hDm3_ord :
      (((-n : ℤ) : WithTop ℤ) ≤
        (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).orderTop) ∧
      (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff (-n) ≠ 0 := by
    have hrem : ((2 * n : ℤ) : WithTop ℤ) ≤
        ((R.rM 3 0) ^ 3 * (R.qM 0 - R.qM 3) + (R.rM 3 1) ^ 3 * (R.qM 1 - R.qM 3)).orderTop := by
      rw [R.hr_comm 3 0, R.hr_comm 3 1]
      refine orderTop_add_ge ?_ ?_
      · rw [show (2 * n : ℤ) = 3 * n + -n by omega]
        exact orderTop_mul_ge hr03_3 (orderTop_sub_ge (hMR 0) (hMR 3))
      · rw [show (2 * n : ℤ) = 3 * n + -n by omega]
        exact orderTop_mul_ge hr13_3 (orderTop_sub_ge (hMR 1) (hMR 3))
    have hr32_c0 : ((R.rM 3 2) ^ 3).coeff 0 ≠ 0 := by
      rw [R.hr_comm 3 2]
      have h1 := hr_nn 2 3 (by decide)
      have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((R.rM 2 3) ^ 2).orderTop := by
        rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
      have hc0_ne : (R.rM 2 3).coeff 0 ≠ 0 := by
        have ho := (R.order_rM (by decide : (2 : Fin 4) ≠ 3)).1
        rw [hR_dM, hfin23, neg_zero] at ho
        rw [← ho]; exact HahnSeries.coeff_order_eq_zero.not.mpr (R.rM_ne_zero (by decide))
      have hcm2 := coeff_mul_at_sum_orderTop h1 h1
      rw [add_zero, ← sq] at hcm2
      have hcm3 := coeff_mul_at_sum_orderTop h2 h1
      rw [add_zero, show (R.rM 2 3) ^ 2 * R.rM 2 3 = (R.rM 2 3) ^ 3 by ring, hcm2] at hcm3
      rw [hcm3]; exact mul_ne_zero (mul_ne_zero hc0_ne hc0_ne) hc0_ne
    have hdom_ge : ((-n : ℤ) : WithTop ℤ) ≤ ((R.rM 3 2) ^ 3 * (R.qM 2 - R.qM 3)).orderTop := by
      rw [show (-n : ℤ) = 0 + (-n) by omega]
      exact orderTop_mul_ge (hr3_nn 3 2 (by decide)) (orderTop_sub_ge (hMR 2) (hMR 3))
    have hdom_c : ((R.rM 3 2) ^ 3 * (R.qM 2 - R.qM 3)).coeff (-n) ≠ 0 := by
      have hcm := coeff_mul_at_sum_orderTop (hr3_nn 3 2 (by decide))
        (orderTop_sub_ge (hMR 2) (hMR 3))
      rw [zero_add, HahnSeries.coeff_sub, hM_tri.2, hM3_eq] at hcm
      rw [hcm, show w - -3 * w = (4 : κ) * w by ring]
      exact mul_ne_zero hr32_c0 (mul_ne_zero (by norm_num) hw_ne)
    have hrew : covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3)) =
        ((R.rM 3 0) ^ 3 * (R.qM 0 - R.qM 3) + (R.rM 3 1) ^ 3 * (R.qM 1 - R.qM 3)) +
          (R.rM 3 2) ^ 3 * (R.qM 2 - R.qM 3) := by
      rw [R.Dm_sq_qM 3]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
        sub_zero]
      ring
    rw [hrew]
    refine ⟨orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (by omega : -n ≤ 2 * n)).trans hrem) hdom_ge, ?_⟩
    rw [HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -n < 2 * n)).trans_le hrem), zero_add]
    exact hdom_c
  -- Rule out Regime 1 and Regime 2:
  by_cases hreg1 : -R.i_ω ≠ 0 ∧ (-R.i_ω).order < R.τ_inv.order - 1
  · obtain ⟨hq0_ne, hq0_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hMR 0, hw_ne⟩
    have hM3_ne : (R.qM 3).coeff (-n) ≠ 0 := by
      rw [hM3_eq]; exact mul_ne_zero (by norm_num) hw_ne
    obtain ⟨hq3_ne, hq3_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hMR 3, hM3_ne⟩
    obtain ⟨hg0_ne, hg0_ord, _⟩ := order_covDeriv_sq_of_lt R.hτ_ne hreg1.1 hq0_ne hreg1.2
    obtain ⟨_, hg3_ord, _⟩ := order_covDeriv_sq_of_lt R.hτ_ne hreg1.1 hq3_ne hreg1.2
    obtain ⟨_, hDm3_eq⟩ := order_eq_iff_orderTop_and_coeff.mpr hDm3_ord
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg0_ne, hg0_ord, hq0_ord, WithTop.coe_le_coe]
      at hDm0_ge
    rw [hDm3_eq, hq3_ord] at hg3_ord
    omega
  · have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ (-R.i_ω * R.τ_inv⁻¹).orderTop := by
      by_cases hω0 : -R.i_ω = 0
      · rw [hω0, zero_mul]; simp
      · have hge : R.τ_inv.order - 1 ≤ (-R.i_ω).order := by
          by_contra hlt; push Not at hlt; exact hreg1 ⟨hω0, hlt⟩
        obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
        have hp_ne : -R.i_ω * R.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero R.hτ_ne)
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp_ne,
            HahnSeries.order_mul hω0 (inv_ne_zero R.hτ_ne), hinv_ord, WithTop.coe_le_coe]
        omega
    obtain ⟨hDm3_ge, hDm3_ne⟩ := hDm3_ord
    obtain ⟨hDm3_nz, hDm3_eq⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hDm3_ge, hDm3_ne⟩
    obtain ⟨hlhs3_ge, hlhs3_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg (hMR 3)
    obtain ⟨_, hlhs0_c⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg (hMR 0)
    have hk_le1 : R.τ_inv.order ≤ 1 := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hDm3_nz, hDm3_eq, WithTop.coe_le_coe]
        at hlhs3_ge
      change -n + 2 * R.τ_inv.order - 2 ≤ -n at hlhs3_ge
      omega
    have hk1 : R.τ_inv.order = 1 := le_antisymm hk_le1 hk_ge1
    have hidx : -n + 2 * R.τ_inv.order - 2 = -n := by omega
    have hDm0_c0 :
        (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 0))).coeff (-n) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -n < -n + 1)).trans_le hDm0_ge)
    change (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 0))).coeff
        (-n + 2 * R.τ_inv.order - 2) =
      (R.τ_inv.coeff R.τ_inv.order) ^ 2 * (((-n : ℤ) : κ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
        (((-n + R.τ_inv.order - 1 : ℤ) : κ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) * w at hlhs0_c
    change (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff
        (-n + 2 * R.τ_inv.order - 2) =
      (R.τ_inv.coeff R.τ_inv.order) ^ 2 * (((-n : ℤ) : κ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
        (((-n + R.τ_inv.order - 1 : ℤ) : κ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
          (R.qM 3).coeff (-n) at hlhs3_c
    rw [hidx, hDm0_c0] at hlhs0_c
    rw [hidx, hM3_eq] at hlhs3_c
    have hzero3 : (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff (-n) = 0 := by
      linear_combination hlhs3_c + 3 * hlhs0_c
    exact hDm3_ne hzero3

set_option maxHeartbeats 800000 in
/-- **Canonical Star Equal-Potential & Principal-Part Cancellation Theorem (`saari_equal_mass.tex:5196–5333`, `0 sorry`):**
On a `CovariantCircularArc ℂ` whose polar edges are the star `{(0, 3), (1, 3), (2, 3)}` of orders
`(-n, -n, -m)` (`1 ≤ m ≤ n`), with internal edges `{(0, 1), (0, 2), (1, 2)}` of order `0` and
constant positive real complementary partial potentials `C_a, C_b, C_c > 0`:
`m = n`, `C_a = C.U0 / 3 ∧ C_b = C.U0 / 3 ∧ C_c = C.U0 / 3`, and
`0 ≤ (∑ e : Fin 6, C.dM (sqDistPair e).1 (sqDistPair e).2).orderTop`. -/
theorem canonical_star_equal_potentials_and_principal_sum
    (C : CovariantCircularArc ℂ) {n m : ℤ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {C_a C_b C_c : ℝ} (ha : 0 < C_a) (hb : 0 < C_b) (hc : 0 < C_c)
    (hpot_a : C.rM 0 1 + C.rM 2 3 = HahnSeries.C (C_a : ℂ))
    (hpot_b : C.rM 0 2 + C.rM 1 3 = HahnSeries.C (C_b : ℂ))
    (hpot_c : C.rM 1 2 + C.rM 0 3 = HahnSeries.C (C_c : ℂ))
    (hp03 : (C.dM 0 3).order = -n) (hp13 : (C.dM 1 3).order = -n)
    (hp23 : (C.dM 2 3).order = -m)
    (hf01 : (C.dM 0 1).order = 0) (hf02 : (C.dM 0 2).order = 0)
    (hf12 : (C.dM 1 2).order = 0) :
    m = n ∧
    (C_a = C.U0 / 3 ∧ C_b = C.U0 / 3 ∧ C_c = C.U0 / 3) ∧
    (((0 : ℤ) : WithTop ℤ) ≤
      (∑ e : Fin 6, C.dM (sqDistPair e).1 (sqDistPair e).2).orderTop) := by
  have hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order := by
    intro a b hab
    revert hab
    fin_cases a <;> fin_cases b <;>
      first | (intro h; exact absurd rfl h) |
        (intro _; dsimp only [fin4_mk0', fin4_mk1', fin4_mk2', fin4_mk3'];
         (try rw [C.hd_comm 1 0]); (try rw [C.hd_comm 2 0]); (try rw [C.hd_comm 3 0]);
         (try rw [C.hd_comm 2 1]); (try rw [C.hd_comm 3 1]); (try rw [C.hd_comm 3 2]); omega)
  have hmax0 : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ 0 := by
    intro a b hab
    revert hab
    fin_cases a <;> fin_cases b <;>
      first | (intro h; exact absurd rfl h) |
        (intro _; dsimp only [fin4_mk0', fin4_mk1', fin4_mk2', fin4_mk3'];
         (try rw [C.hd_comm 1 0]); (try rw [C.hd_comm 2 0]); (try rw [C.hd_comm 3 0]);
         (try rw [C.hd_comm 2 1]); (try rw [C.hd_comm 3 1]); (try rw [C.hd_comm 3 2]); omega)
  -- Step 1: Reorient along `(0, 3)` and normalize `M 0 = M 1 = M 2 = w ≠ 0`, `M 3 = -3 * w`, `P 3 = 0`:
  have hne03 : (0 : Fin 4) ≠ 3 := by decide
  let R0 := C.reorient hne03
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne03 hn hmin hp03
  obtain ⟨_, _, _, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hPM0
  have hZ0 : ∀ {a b : Fin 4} (hab : a ≠ b), (C.dM a b).order = 0 →
      ((R0.dM a b) ^ 2).coeff (-2 * n) = 0 := by
    intro a b hab ho
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM a b).orderTop + (C.dM a b).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hab), ho, ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  have htri_eq :
      ((R0.qM 1).coeff (-n) = (R0.qM 0).coeff (-n) ∧ (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n)) ∨
      ((R0.qP 1).coeff (-n) = (R0.qP 0).coeff (-n) ∧ (R0.qP 2).coeff (-n) = (R0.qP 0).coeff (-n)) := by
    have hz01 := (hPM0 0 1).trans (hZ0 (by decide) hf01)
    have hz02 := (hPM0 0 2).trans (hZ0 (by decide) hf02)
    have hz12 := (hPM0 1 2).trans (hZ0 (by decide) hf12)
    rcases mul_eq_zero.mp hz01 with hP01 | hM01
    · rcases mul_eq_zero.mp hz02 with hP02 | hM02
      · exact Or.inr ⟨sub_eq_zero.mp hP01, sub_eq_zero.mp hP02⟩
      · rcases mul_eq_zero.mp hz12 with hP12 | hM12
        · exact Or.inr ⟨sub_eq_zero.mp hP01, (sub_eq_zero.mp hP12).trans (sub_eq_zero.mp hP01)⟩
        · exact Or.inl ⟨(sub_eq_zero.mp hM12).symm.trans (sub_eq_zero.mp hM02),
            sub_eq_zero.mp hM02⟩
    · rcases mul_eq_zero.mp hz02 with hP02 | hM02
      · rcases mul_eq_zero.mp hz12 with hP12 | hM12
        · exact Or.inr ⟨(sub_eq_zero.mp hP12).symm.trans (sub_eq_zero.mp hP02),
            sub_eq_zero.mp hP02⟩
        · exact Or.inl ⟨sub_eq_zero.mp hM01, (sub_eq_zero.mp hM12).trans (sub_eq_zero.mp hM01)⟩
      · exact Or.inl ⟨sub_eq_zero.mp hM01, sub_eq_zero.mp hM02⟩
  let R : CovariantCircularArc ℂ :=
    if (R0.qM 1).coeff (-n) = (R0.qM 0).coeff (-n) ∧
       (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n)
    then R0 else R0.conjSwap
  have hR_dM : R.dM = C.dM := by dsimp only [R]; split_ifs <;> rfl
  have hR_rM : R.rM = C.rM := by dsimp only [R]; split_ifs <;> rfl
  have hR_U0 : R.U0 = C.U0 := by dsimp only [R]; split_ifs <;> rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k; dsimp only [R]; split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k; dsimp only [R]; split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  have hM_tri : (R.qM 1).coeff (-n) = (R.qM 0).coeff (-n) ∧
      (R.qM 2).coeff (-n) = (R.qM 0).coeff (-n) := by
    dsimp only [R]; split_ifs with h
    · exact h
    · exact htri_eq.resolve_left h
  obtain ⟨hsumP, hsumM, hIn0, hPM, _, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hIn0 hPM
  let P (k : Fin 4) : ℂ := (R.qP k).coeff (-n)
  let w : ℂ := (R.qM 0).coeff (-n)
  have hM3_eq : (R.qM 3).coeff (-n) = -3 * w := by
    rw [Fin.sum_univ_four, hM_tri.1, hM_tri.2] at hsumM
    dsimp [w]; linear_combination hsumM
  have hZ03_ne : ((R.dM 0 3) ^ 2).coeff (-2 * n) ≠ 0 := by
    rw [hR_dM]
    have hd_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM 0 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hne03), hp03]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
    have hc03 : (C.dM 0 3).coeff (-n) ≠ 0 := by
      rw [← hp03]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne03)
    exact mul_ne_zero hc03 hc03
  have hw_ne : w ≠ 0 := by
    intro hw0
    have h03 := hPM 0 3
    rw [hM3_eq, show (R.qM 0).coeff (-n) = w from rfl, hw0] at h03
    have h03' : ((R.dM 0 3) ^ 2).coeff (-2 * n) = 0 := by linear_combination -h03
    exact hZ03_ne h03'
  have hP3_zero : P 3 = 0 := by
    rw [Fin.sum_univ_four] at hsumP hIn0
    rw [hM_tri.1, hM_tri.2, hM3_eq] at hIn0
    have h4w : (-4 : ℂ) * w * P 3 = 0 := by
      dsimp [P, w] at hsumP hIn0 ⊢
      linear_combination hIn0 - w * hsumP
    exact (mul_eq_zero.mp h4w).resolve_left (mul_ne_zero (by norm_num) hw_ne)
  have hP_tri_sum : P 0 + P 1 + P 2 = 0 := by
    rw [Fin.sum_univ_four] at hsumP
    dsimp [P] at hP3_zero ⊢
    linear_combination hsumP - hP3_zero
  have hP0_ne : P 0 ≠ 0 := by
    intro hp0
    have h03 := hPM 0 3
    dsimp [P] at hP3_zero hp0
    rw [hP3_zero, hp0, sub_self, zero_mul] at h03
    exact hZ03_ne h03.symm
  -- Step 2: Reciprocal orders and limiting positive real partial potentials:
  have hr_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ (R.rM a b).orderTop := by
    intro a b hab
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hab),
        (R.order_rM hab).1, hR_dM, WithTop.coe_le_coe]
    have := hmax0 a b hab; omega
  have hr3_nn : ∀ a b : Fin 4, a ≠ b → ((0 : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 3).orderTop := by
    intro a b hab
    have h1 := hr_nn a b hab
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ ((R.rM a b) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge h1 h1
    rw [show (R.rM a b) ^ 3 = (R.rM a b) ^ 2 * R.rM a b by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge h2 h1
  have hr03_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 0 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero hne03),
        (R.order_rM hne03).1, hR_dM, hp03, neg_neg]
  have hr13_ge : ((n : ℤ) : WithTop ℤ) ≤ (R.rM 1 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero (by decide)),
        (R.order_rM (by decide)).1, hR_dM, hp13, neg_neg]
  have hr23_ge : ((m : ℤ) : WithTop ℤ) ≤ (R.rM 2 3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.rM_ne_zero (by decide)),
        (R.order_rM (by decide)).1, hR_dM, hp23, neg_neg]
  have hr_pow3_ge : ∀ {f : LaurentSeries ℂ} {l : ℤ},
      ((l : ℤ) : WithTop ℤ) ≤ f.orderTop → ((3 * l : ℤ) : WithTop ℤ) ≤ (f ^ 3).orderTop := by
    intro f l hf
    have h2 : ((2 * l : ℤ) : WithTop ℤ) ≤ (f ^ 2).orderTop := by
      rw [sq, show (2 * l : ℤ) = l + l by omega]; exact orderTop_mul_ge hf hf
    rw [show f ^ 3 = f ^ 2 * f by ring, show (3 * l : ℤ) = 2 * l + l by omega]
    exact orderTop_mul_ge h2 hf
  have hr01_c0 : (R.rM 0 1).coeff 0 = (C_a : ℂ) := by
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot_a
    rw [← hR_rM, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < m)).trans_le hr23_ge),
        add_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc0
    exact hc0
  have hr02_c0 : (R.rM 0 2).coeff 0 = (C_b : ℂ) := by
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot_b
    rw [← hR_rM, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hr13_ge),
        add_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc0
    exact hc0
  have hr12_c0 : (R.rM 1 2).coeff 0 = (C_c : ℂ) := by
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot_c
    rw [← hR_rM, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hr03_ge),
        add_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc0
    exact hc0
  have hpow3_c0 : ∀ {f : LaurentSeries ℂ}, ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop →
      (f ^ 3).coeff 0 = (f.coeff 0) ^ 3 := by
    intro f hf
    have h2 : ((0 : ℤ) : WithTop ℤ) ≤ (f ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hf hf
    have hc2 := coeff_mul_at_sum_orderTop hf hf
    rw [add_zero, ← sq, ← sq] at hc2
    have hc3 := coeff_mul_at_sum_orderTop h2 hf
    rw [add_zero, show f ^ 2 * f = f ^ 3 by ring, hc2] at hc3
    rw [hc3]; ring
  -- Step 3: Prove `k = 1`, `-1 ≤ (R.i_ω * R.τ_inv⁻¹).orderTop`, `c_α = -n`, and `T_inv ^ 2 < 0`:
  have hk_ge1 : 1 ≤ R.τ_inv.order :=
    R.time_pole_pos_of_no_distance_zeros hn hPR hMR ⟨0, hP0_ne⟩ ⟨0, hw_ne⟩ hr_nn
  have hDm3_ge : ((3 * m - n : ℤ) : WithTop ℤ) ≤
      (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).orderTop := by
    rw [R.Dm_sq_qM 3]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, add_zero]
    rw [R.hr_comm 3 0, R.hr_comm 3 1, R.hr_comm 3 2]
    refine orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_
    · exact (WithTop.coe_le_coe.mpr (by omega : 3 * m - n ≤ 3 * n + -n)).trans
        (orderTop_mul_ge (hr_pow3_ge hr03_ge) (orderTop_sub_ge (hMR 0) (hMR 3)))
    · exact (WithTop.coe_le_coe.mpr (by omega : 3 * m - n ≤ 3 * n + -n)).trans
        (orderTop_mul_ge (hr_pow3_ge hr13_ge) (orderTop_sub_ge (hMR 1) (hMR 3)))
    · rw [show (3 * m - n : ℤ) = 3 * m + -n by omega]
      exact orderTop_mul_ge (hr_pow3_ge hr23_ge) (orderTop_sub_ge (hMR 2) (hMR 3))
  let F0 : ℂ := ((C_a ^ 3 : ℝ) : ℂ) * (P 1 - P 0) + ((C_b ^ 3 : ℝ) : ℂ) * (P 2 - P 0)
  let F1 : ℂ := ((C_a ^ 3 : ℝ) : ℂ) * (P 0 - P 1) + ((C_c ^ 3 : ℝ) : ℂ) * (P 2 - P 1)
  let F2 : ℂ := ((C_b ^ 3 : ℝ) : ℂ) * (P 0 - P 2) + ((C_c ^ 3 : ℝ) : ℂ) * (P 1 - P 2)
  obtain ⟨⟨neg_e, hneg_e, hinner_eq⟩, hnormP_pos, hF_nz⟩ :=
    star_inner_internal_force_neg ha hb hc hP_tri_sum (Or.inl hP0_ne)
  change star (P 0) * F0 + star (P 1) * F1 + star (P 2) * F2 = (neg_e : ℂ) at hinner_eq
  have hDp_tri :
      ((((-n : ℤ) : WithTop ℤ) ≤
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 0))).orderTop) ∧
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 0))).coeff (-n) = F0) ∧
      ((((-n : ℤ) : WithTop ℤ) ≤
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 1))).orderTop) ∧
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 1))).coeff (-n) = F1) ∧
      ((((-n : ℤ) : WithTop ℤ) ≤
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 2))).orderTop) ∧
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP 2))).coeff (-n) = F2) := by
    have hpol0 : ((3 * m - n : ℤ) : WithTop ℤ) ≤ ((R.rM 0 3) ^ 3 * (R.qP 3 - R.qP 0)).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : 3 * m - n ≤ 3 * n + -n)).trans
        (orderTop_mul_ge (hr_pow3_ge hr03_ge) (orderTop_sub_ge (hPR 3) (hPR 0)))
    have hpol1 : ((3 * m - n : ℤ) : WithTop ℤ) ≤ ((R.rM 1 3) ^ 3 * (R.qP 3 - R.qP 1)).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : 3 * m - n ≤ 3 * n + -n)).trans
        (orderTop_mul_ge (hr_pow3_ge hr13_ge) (orderTop_sub_ge (hPR 3) (hPR 1)))
    have hpol2 : ((3 * m - n : ℤ) : WithTop ℤ) ≤ ((R.rM 2 3) ^ 3 * (R.qP 3 - R.qP 2)).orderTop := by
      rw [show (3 * m - n : ℤ) = 3 * m + -n by omega]
      exact orderTop_mul_ge (hr_pow3_ge hr23_ge) (orderTop_sub_ge (hPR 3) (hPR 2))
    have hint_c : ∀ {a b : Fin 4} (hab : a ≠ b),
        ((R.rM a b) ^ 3 * (R.qP b - R.qP a)).coeff (-n) =
          (R.rM a b).coeff 0 ^ 3 * (P b - P a) := by
      intro a b hab
      have hcm := coeff_mul_at_sum_orderTop (hr3_nn a b hab) (orderTop_sub_ge (hPR b) (hPR a))
      rw [zero_add, hpow3_c0 (hr_nn a b hab), HahnSeries.coeff_sub] at hcm
      exact hcm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [R.Dp_sq_qP 0]
      refine orderTop_sum_ge _ _ (-n) fun j hj => ?_
      rw [show (-n : ℤ) = 0 + (-n) by omega]
      exact orderTop_mul_ge (hr3_nn 0 j (Finset.ne_of_mem_erase hj).symm)
        (orderTop_sub_ge (hPR j) (hPR 0))
    · rw [R.Dp_sq_qP 0]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
        sub_zero, zero_add, HahnSeries.coeff_add]
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -n < 3 * m - n)).trans_le hpol0),
          add_zero, hint_c (by decide), hint_c (by decide), hr01_c0, hr02_c0]
      dsimp [F0]; push_cast; ring
    · rw [R.Dp_sq_qP 1]
      refine orderTop_sum_ge _ _ (-n) fun j hj => ?_
      rw [show (-n : ℤ) = 0 + (-n) by omega]
      exact orderTop_mul_ge (hr3_nn 1 j (Finset.ne_of_mem_erase hj).symm)
        (orderTop_sub_ge (hPR j) (hPR 1))
    · rw [R.Dp_sq_qP 1]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
        sub_zero, HahnSeries.coeff_add]
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -n < 3 * m - n)).trans_le hpol1),
          add_zero, hint_c (by decide), hint_c (by decide), R.hr_comm 1 0, hr01_c0, hr12_c0]
      dsimp [F1]; push_cast; ring
    · rw [R.Dp_sq_qP 2]
      refine orderTop_sum_ge _ _ (-n) fun j hj => ?_
      rw [show (-n : ℤ) = 0 + (-n) by omega]
      exact orderTop_mul_ge (hr3_nn 2 j (Finset.ne_of_mem_erase hj).symm)
        (orderTop_sub_ge (hPR j) (hPR 2))
    · rw [R.Dp_sq_qP 2]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
        sub_zero, HahnSeries.coeff_add]
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -n < 3 * m - n)).trans_le hpol2),
          add_zero, hint_c (by decide), hint_c (by decide),
          R.hr_comm 2 0, hr02_c0, R.hr_comm 2 1, hr12_c0]
      dsimp [F2]; push_cast; ring
  -- Rule out Regime 1 (`R.i_ω ≠ 0 ∧ R.i_ω.order < R.τ_inv.order - 1`):
  have hα : ((-1 : ℤ) : WithTop ℤ) ≤ (R.i_ω * R.τ_inv⁻¹).orderTop := by
    by_cases hreg1 : R.i_ω ≠ 0 ∧ R.i_ω.order < R.τ_inv.order - 1
    · exfalso
      have hω_neg : -R.i_ω ≠ 0 := neg_ne_zero.mpr hreg1.1
      have hlt_neg : (-R.i_ω).order < R.τ_inv.order - 1 := by
        rw [HahnSeries.order_neg]; exact hreg1.2
      have hM3_ne : (R.qM 3).coeff (-n) ≠ 0 := by
        rw [hM3_eq]; exact mul_ne_zero (by norm_num) hw_ne
      obtain ⟨hq3_ne, hq3_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hMR 3, hM3_ne⟩
      obtain ⟨hg3_ne, hg3_ord, _⟩ := order_covDeriv_sq_of_lt R.hτ_ne hω_neg hq3_ne hlt_neg
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg3_ne, hg3_ord, hq3_ord,
          HahnSeries.order_neg, WithTop.coe_le_coe] at hDm3_ge
      -- `2 * R.i_ω.order ≥ 3 * m ≥ 3`, so `1 ≤ R.i_ω.order`, forcing `Dp^2 (qP i)` to have
      -- `orderTop ≥ -n + 2 * R.i_ω.order > -n`, contradicting `F0 ≠ 0 ∨ F1 ≠ 0 ∨ F2 ≠ 0`!
      have hDp_gt : ∀ i : Fin 4,
          ((-n + 2 * R.i_ω.order : ℤ) : WithTop ℤ) ≤
            (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP i))).orderTop :=
        fun i => orderTop_covDeriv_sq_of_lt R.hτ_ne hreg1.1 hreg1.2 (hPR i)
      have hF0_0 : F0 = 0 := by
        rw [← hDp_tri.1.2]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -n < -n + 2 * R.i_ω.order)).trans_le (hDp_gt 0))
      have hF1_0 : F1 = 0 := by
        rw [← hDp_tri.2.1.2]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -n < -n + 2 * R.i_ω.order)).trans_le (hDp_gt 1))
      have hF2_0 : F2 = 0 := by
        rw [← hDp_tri.2.2.2]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -n < -n + 2 * R.i_ω.order)).trans_le (hDp_gt 2))
      rcases hF_nz with h | h | h
      · exact h hF0_0
      · exact h hF1_0
      · exact h hF2_0
    · by_cases hω0 : R.i_ω = 0
      · rw [hω0, zero_mul]; simp
      · have hge : R.τ_inv.order - 1 ≤ R.i_ω.order := by
          by_contra hlt; push Not at hlt; exact hreg1 ⟨hω0, hlt⟩
        obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
        have hp_ne : R.i_ω * R.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero R.hτ_ne)
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hp_ne,
            HahnSeries.order_mul hω0 (inv_ne_zero R.hτ_ne), hinv_ord, WithTop.coe_le_coe]
        omega
  -- Now in Regime 2 (`-1 ≤ (R.i_ω * R.τ_inv⁻¹).orderTop`): deduce `k = 1` and `c_α = (-n : ℂ)`!
  have hk1 : R.τ_inv.order = 1 := by
    have hk_le1 : R.τ_inv.order ≤ 1 := by
      rcases hF_nz with h0 | h1 | h2
      · obtain ⟨hge, _⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα (hPR 0)
        obtain ⟨hnz, heq⟩ := order_eq_iff_orderTop_and_coeff.mpr
          ⟨hDp_tri.1.1, by rwa [hDp_tri.1.2]⟩
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hnz, heq, WithTop.coe_le_coe] at hge
        change -n + 2 * R.τ_inv.order - 2 ≤ -n at hge; omega
      · obtain ⟨hge, _⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα (hPR 1)
        obtain ⟨hnz, heq⟩ := order_eq_iff_orderTop_and_coeff.mpr
          ⟨hDp_tri.2.1.1, by rwa [hDp_tri.2.1.2]⟩
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hnz, heq, WithTop.coe_le_coe] at hge
        change -n + 2 * R.τ_inv.order - 2 ≤ -n at hge; omega
      · obtain ⟨hge, _⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα (hPR 2)
        obtain ⟨hnz, heq⟩ := order_eq_iff_orderTop_and_coeff.mpr
          ⟨hDp_tri.2.2.1, by rwa [hDp_tri.2.2.2]⟩
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hnz, heq, WithTop.coe_le_coe] at hge
        change -n + 2 * R.τ_inv.order - 2 ≤ -n at hge; omega
    exact le_antisymm hk_le1 hk_ge1
  let T_inv : ℂ := R.τ_inv.coeff 1
  have hT_ne : T_inv ≠ 0 := by
    dsimp [T_inv]; rw [← hk1]; exact HahnSeries.coeff_order_eq_zero.not.mpr R.hτ_ne
  let c_α : ℂ := (R.i_ω * R.τ_inv⁻¹).coeff (-1)
  have hc_α_eq : c_α = ((-n : ℤ) : ℂ) := by
    have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ (-R.i_ω * R.τ_inv⁻¹).orderTop := by
      rw [neg_mul, orderTop_neg_eq]; exact hα
    obtain ⟨_, hc3⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα_neg (hMR 3)
    have hDm3_0 : (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff (-n) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -n < 3 * m - n)).trans_le hDm3_ge)
    change (covDeriv R.τ_inv (-R.i_ω) (covDeriv R.τ_inv (-R.i_ω) (R.qM 3))).coeff
        (-n + 2 * R.τ_inv.order - 2) =
      (R.τ_inv.coeff R.τ_inv.order) ^ 2 * (((-n : ℤ) : ℂ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
        (((-n + R.τ_inv.order - 1 : ℤ) : ℂ) + (-R.i_ω * R.τ_inv⁻¹).coeff (-1)) *
          (R.qM 3).coeff (-n) at hc3
    have hc_neg : (-R.i_ω * R.τ_inv⁻¹).coeff (-1) = -c_α := by
      dsimp [c_α]; rw [neg_mul, HahnSeries.coeff_neg]
    rw [hk1, show (-n + 2 * (1 : ℤ) - 2 : ℤ) = -n by omega,
        show (-n + (1 : ℤ) - 1 : ℤ) = -n by omega, hDm3_0, hc_neg, hM3_eq] at hc3
    change (0 : ℂ) = T_inv ^ 2 * (((-n : ℤ) : ℂ) + -c_α) * (((-n : ℤ) : ℂ) + -c_α) * (-3 * w)
      at hc3
    have h3w : (-3 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    have hsq : (((-n : ℤ) : ℂ) + -c_α) ^ 2 = 0 := by
      have hp : T_inv ^ 2 * (((-n : ℤ) : ℂ) + -c_α) ^ 2 = 0 := by
        have hr : T_inv ^ 2 * (((-n : ℤ) : ℂ) + -c_α) ^ 2 * (-3 * w) = 0 := by
          linear_combination -hc3
        exact (mul_eq_zero.mp hr).resolve_right h3w
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hT_ne)
    have hlin := sq_eq_zero_iff.mp hsq
    linear_combination -hlin
  -- Eigenvalue equation `(4 * n^2 * T_inv^2) * P i = F_i` and `T_inv^2 = (neg_t : ℂ)` (`neg_t < 0`):
  let lam_F : ℂ := 4 * (n : ℂ) ^ 2 * T_inv ^ 2
  have hP_eig : lam_F * P 0 = F0 ∧ lam_F * P 1 = F1 ∧ lam_F * P 2 = F2 := by
    have heig_i : ∀ (i : Fin 4) (Fi : ℂ),
        (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP i))).coeff (-n) = Fi →
        lam_F * P i = Fi := by
      intro i Fi hFi
      obtain ⟨_, hci⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα (hPR i)
      change (covDeriv R.τ_inv R.i_ω (covDeriv R.τ_inv R.i_ω (R.qP i))).coeff
          (-n + 2 * R.τ_inv.order - 2) =
        (R.τ_inv.coeff R.τ_inv.order) ^ 2 * (((-n : ℤ) : ℂ) + c_α) *
          (((-n + R.τ_inv.order - 1 : ℤ) : ℂ) + c_α) * P i at hci
      rw [hk1, show (-n + 2 * (1 : ℤ) - 2 : ℤ) = -n by omega,
          show (-n + (1 : ℤ) - 1 : ℤ) = -n by omega, hFi, hc_α_eq] at hci
      change Fi = T_inv ^ 2 * (((-n : ℤ) : ℂ) + ((-n : ℤ) : ℂ)) *
        (((-n : ℤ) : ℂ) + ((-n : ℤ) : ℂ)) * P i at hci
      rw [hci]; dsimp [lam_F]; push_cast; ring
    exact ⟨heig_i 0 F0 hDp_tri.1.2, heig_i 1 F1 hDp_tri.2.1.2, heig_i 2 F2 hDp_tri.2.2.2⟩
  have hlamF_neg : ∃ neg_f : ℝ, neg_f < 0 ∧ lam_F = (neg_f : ℂ) := by
    let N_P : ℝ := Complex.normSq (P 0) + Complex.normSq (P 1) + Complex.normSq (P 2)
    have hNP_eq : ((N_P : ℝ) : ℂ) = star (P 0) * P 0 + star (P 1) * P 1 + star (P 2) * P 2 := by
      dsimp [N_P]; push_cast
      rw [← Complex.mul_conj (P 0), ← Complex.mul_conj (P 1), ← Complex.mul_conj (P 2)]; ring
    have hmul : lam_F * ((N_P : ℝ) : ℂ) = (neg_e : ℂ) := by
      rw [hNP_eq, ← hinner_eq, ← hP_eig.1, ← hP_eig.2.1, ← hP_eig.2.2]; ring
    have hNP_ne : ((N_P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnormP_pos.ne'
    refine ⟨neg_e / N_P, div_neg_of_neg_of_pos hneg_e hnormP_pos, ?_⟩
    push_cast
    exact eq_div_of_mul_eq hNP_ne hmul
  obtain ⟨neg_f, hneg_f, hlamF_eq⟩ := hlamF_neg
  have hT2_neg : ∃ neg_t : ℝ, neg_t < 0 ∧ T_inv ^ 2 = (neg_t : ℂ) := by
    have hn_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      positivity
    refine ⟨neg_f / (4 * (n : ℝ) ^ 2), div_neg_of_neg_of_pos hneg_f hn_pos, ?_⟩
    have hn_ne : (4 : ℂ) * (n : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn_pos.ne'
    push_cast
    apply eq_div_of_mul_eq hn_ne
    dsimp [lam_F] at hlamF_eq
    linear_combination hlamF_eq
  obtain ⟨neg_t, hneg_t, hT2_eq⟩ := hT2_neg
  -- Step 4: Switch to inertial gauge `exists_inertial_gauge_of_int_residue` (`r = -n`)
  -- and derive the master order-`m` Jacobi-inertia / partial-potential equation!
  obtain ⟨E_P, E_M, hE_prod, hEP_ne, hEM_ne, hEP_ord, hEM_ord, hEP_c, hEM_c, hEP_cov, hEM_cov⟩ :=
    exists_inertial_gauge_of_int_residue R.hτ_ne hα (-n) hc_α_eq
  rw [neg_neg] at hEM_ord hEM_c
  let Dt (f : LaurentSeries ℂ) : LaurentSeries ℂ := R.τ_inv * derivLaurent f
  have hDt_coeff : ∀ (f : LaurentSeries ℂ) (l : ℤ),
      ((l : ℤ) : WithTop ℤ) ≤ f.orderTop →
      (((l : ℤ) : WithTop ℤ) ≤ (Dt (Dt f)).orderTop) ∧
      (Dt (Dt f)).coeff l = T_inv ^ 2 * (l : ℂ) ^ 2 * f.coeff l := by
    intro f l hfl
    have hcov0 : Dt (Dt f) = covDeriv R.τ_inv 0 (covDeriv R.τ_inv 0 f) := by
      dsimp [Dt, covDeriv]; simp
    have hα0 : ((-1 : ℤ) : WithTop ℤ) ≤ ((0 : LaurentSeries ℂ) * R.τ_inv⁻¹).orderTop := by simp
    have hcα0 : ((0 : LaurentSeries ℂ) * R.τ_inv⁻¹).coeff (-1) = 0 := by simp
    obtain ⟨hge, hcf⟩ := coeff_covDeriv_sq_of_ge_neg_one R.hτ_ne hα0 hfl
    change (((l + 2 * R.τ_inv.order - 2 : ℤ) : WithTop ℤ) ≤ _) at hge
    change (covDeriv R.τ_inv 0 (covDeriv R.τ_inv 0 f)).coeff (l + 2 * R.τ_inv.order - 2) =
      (R.τ_inv.coeff R.τ_inv.order) ^ 2 * ((l : ℂ) + ((0 : LaurentSeries ℂ) * R.τ_inv⁻¹).coeff (-1)) *
        (((l + R.τ_inv.order - 1 : ℤ) : ℂ) + ((0 : LaurentSeries ℂ) * R.τ_inv⁻¹).coeff (-1)) *
          f.coeff l at hcf
    rw [← hcov0, hk1, show (l + 2 * (1 : ℤ) - 2 : ℤ) = l by omega] at hge hcf
    rw [show (l + (1 : ℤ) - 1 : ℤ) = l by omega, hcα0, add_zero] at hcf
    exact ⟨hge, by dsimp [T_inv]; rw [hcf]; ring⟩
  let Q_P (i : Fin 4) : LaurentSeries ℂ := E_P * R.qP i
  let Q_M (i : Fin 4) : LaurentSeries ℂ := E_M * R.qM i
  have hEP_ge : ((-n : ℤ) : WithTop ℤ) ≤ E_P.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hEP_ne, hEP_ord]
  have hEM_ge : ((n : ℤ) : WithTop ℤ) ≤ E_M.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hEM_ne, hEM_ord]
  have hQP_ge : ∀ i : Fin 4, ((-2 * n : ℤ) : WithTop ℤ) ≤ (Q_P i).orderTop ∧
      (Q_P i).coeff (-2 * n) = P i := by
    intro i
    dsimp only [Q_P, P]
    refine ⟨?_, ?_⟩
    · rw [show (-2 * n : ℤ) = -n + -n by omega]; exact orderTop_mul_ge hEP_ge (hPR i)
    · have hcm := coeff_mul_at_sum_orderTop hEP_ge (hPR i)
      rw [show (-n + -n : ℤ) = -2 * n by omega, hEP_c, one_mul] at hcm; exact hcm
  have hQM_ge : ∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (Q_M i).orderTop ∧
      (Q_M i).coeff 0 = (R.qM i).coeff (-n) := by
    intro i
    dsimp only [Q_M]
    refine ⟨?_, ?_⟩
    · rw [show (0 : ℤ) = n + -n by omega]; exact orderTop_mul_ge hEM_ge (hMR i)
    · have hcm := coeff_mul_at_sum_orderTop hEM_ge (hMR i)
      rw [add_neg_cancel, hEM_c, one_mul] at hcm; exact hcm
  have hQP_QM_d2 : ∀ i j : Fin 4, (Q_P j - Q_P i) * (Q_M j - Q_M i) = (R.dM i j) ^ 2 := by
    intro i j
    dsimp [Q_P, Q_M]
    calc (E_P * R.qP j - E_P * R.qP i) * (E_M * R.qM j - E_M * R.qM i)
        = (E_P * E_M) * ((R.qP j - R.qP i) * (R.qM j - R.qM i)) := by ring
      _ = (R.dM i j) ^ 2 := by rw [hE_prod, one_mul, R.hd_sq i j]
  have hDt_sq_QP : ∀ i : Fin 4,
      Dt (Dt (Q_P i)) = ∑ j ∈ Finset.univ.erase i, (R.rM i j) ^ 3 * (Q_P j - Q_P i) := by
    intro i
    dsimp [Dt, Q_P]
    rw [hEP_cov (R.qP i), hEP_cov (covDeriv R.τ_inv R.i_ω (R.qP i)), R.Dp_sq_qP i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hDt_sq_QM : ∀ i : Fin 4,
      Dt (Dt (Q_M i)) = ∑ j ∈ Finset.univ.erase i, (R.rM i j) ^ 3 * (Q_M j - Q_M i) := by
    intro i
    dsimp [Dt, Q_M]
    rw [hEM_cov (R.qM i), hEM_cov (covDeriv R.τ_inv (-R.i_ω) (R.qM i)), R.Dm_sq_qM i,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- Exterior plus identity: `(R.rM 3 i)^3 * (Q_P i - Q_P 3) * (Q_M i - Q_M 3) = R.rM i 3`!
  have hext_P3_term : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      (((m : ℤ) : WithTop ℤ) ≤ ((R.rM 3 i) ^ 3 * (Q_P i - Q_P 3)).orderTop) ∧
      ((R.rM 3 i) ^ 3 * (Q_P i - Q_P 3)).coeff m = (4 * w)⁻¹ * (R.rM i 3).coeff m := by
    intro i hi
    have hi3 : i ≠ 3 := by fin_cases i <;> simp at hi <;> decide
    have hQM_i3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_M i - Q_M 3).orderTop :=
      orderTop_sub_ge (hQM_ge i).1 (hQM_ge 3).1
    have hQM_i3_c0 : (Q_M i - Q_M 3).coeff 0 = 4 * w := by
      rw [HahnSeries.coeff_sub, (hQM_ge i).2, (hQM_ge 3).2, hM3_eq]
      have hMi : (R.qM i).coeff (-n) = w := by
        fin_cases i <;> simp at hi
        · rfl
        · exact hM_tri.1
        · exact hM_tri.2
      rw [hMi]; ring
    have h4w_ne : (4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    obtain ⟨hQM_i3_ne, hQM_i3_ord⟩ :=
      order_eq_iff_orderTop_and_coeff.mpr ⟨hQM_i3_nn, by rw [hQM_i3_c0]; exact h4w_ne⟩
    have hprod_r : (Q_M i - Q_M 3) * ((R.rM 3 i) ^ 3 * (Q_P i - Q_P 3)) = R.rM i 3 := by
      have hd2 := hQP_QM_d2 3 i
      have hdr := R.hdr_inv hi3
      rw [R.hd_comm 3 i] at hd2
      rw [R.hr_comm 3 i]
      calc (Q_M i - Q_M 3) * ((R.rM i 3) ^ 3 * (Q_P i - Q_P 3))
          = (R.rM i 3) ^ 3 * ((Q_P i - Q_P 3) * (Q_M i - Q_M 3)) := by ring
        _ = (R.rM i 3) ^ 3 * (R.dM i 3) ^ 2 := by rw [hd2]
        _ = R.rM i 3 * (R.dM i 3 * R.rM i 3) ^ 2 := by ring
        _ = R.rM i 3 := by rw [hdr]; ring
    have hr_i3_ge : ((m : ℤ) : WithTop ℤ) ≤ (R.rM i 3).orderTop := by
      fin_cases i <;> simp at hi
      · exact (WithTop.coe_le_coe.mpr hmn).trans hr03_ge
      · exact (WithTop.coe_le_coe.mpr hmn).trans hr13_ge
      · exact hr23_ge
    obtain ⟨hge, hcf⟩ := orderTop_and_coeff_of_mul_eq hQM_i3_ne hQM_i3_ord hr_i3_ge hprod_r
    rw [sub_zero] at hge hcf
    rw [hQM_i3_c0] at hcf
    exact ⟨hge, by rw [hcf, mul_comm]⟩
  let S_m : ℂ := (R.rM 0 3).coeff m + (R.rM 1 3).coeff m + (R.rM 2 3).coeff m
  have hddQP3 : (((m : ℤ) : WithTop ℤ) ≤ (Dt (Dt (Q_P 3))).orderTop) ∧
      (Dt (Dt (Q_P 3))).coeff m = (4 * w)⁻¹ * S_m := by
    rw [hDt_sq_QP 3]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, add_zero]
    obtain ⟨hg0, hc0⟩ := hext_P3_term 0 (by decide)
    obtain ⟨hg1, hc1⟩ := hext_P3_term 1 (by decide)
    obtain ⟨hg2, hc2⟩ := hext_P3_term 2 (by decide)
    refine ⟨orderTop_add_ge (orderTop_add_ge hg0 hg1) hg2, ?_⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hc0, hc1, hc2]
    dsimp [S_m]; ring
  -- Deduce `0 ≤ (Q_P 3).orderTop`, `m ≤ (Q_P 3 - C((Q_P 3).coeff 0)).orderTop`,
  -- `T_inv^2 * m^2 * (Q_P 3).coeff m = (4 * w)⁻¹ * S_m`, and `3 * m ≤ (Q_M 3 - C(-3*w)).orderTop`:
  have hvanish_of_Dt_sq : ∀ (g : LaurentSeries ℂ) (a b : ℤ),
      ((a : ℤ) : WithTop ℤ) ≤ g.orderTop →
      ((b : ℤ) : WithTop ℤ) ≤ (Dt (Dt g)).orderTop →
      (∀ l : ℤ, a ≤ l → l < b → l ≠ 0 → g.coeff l = 0) := by
    intro g a b hga hgb l _ hlb hl0
    by_contra hgl_ne
    have hne : g ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hgl_ne
    have ho_le : g.order ≤ l := HahnSeries.order_le_of_coeff_ne_zero hgl_ne
    have ho_ge_a : a ≤ g.order := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, WithTop.coe_le_coe] at hga; exact hga
    have ho_ne0 : g.order ≠ 0 := by
      intro ho0
      -- If `g.order = 0 < l < b`, consider `g - C(g.coeff 0)`!
      let g1 := g - HahnSeries.C (g.coeff 0)
      have hg1_c : g1.coeff l = g.coeff l := by
        dsimp only [g1]; rw [HahnSeries.coeff_sub, HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne hl0, sub_zero]
      have hg1_ne : g1 ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (hg1_c ▸ hgl_ne)
      have hg1_ord_pos : 1 ≤ g1.order := by
        have hnn : ((1 : ℤ) : WithTop ℤ) ≤ g1.orderTop :=
          succ_le_orderTop_of_coeff_eq_zero
            (orderTop_sub_ge (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, ho0])
              (orderTop_C_nonneg (g.coeff 0)))
            (by rw [HahnSeries.coeff_sub, HahnSeries.C_apply,
                HahnSeries.coeff_single_same, sub_self])
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg1_ne, WithTop.coe_le_coe] at hnn
        exact hnn
      have hg1_le_l : g1.order ≤ l := HahnSeries.order_le_of_coeff_ne_zero (hg1_c ▸ hgl_ne)
      have hDt_g1 : Dt (Dt g1) = Dt (Dt g) := by
        dsimp [Dt, g1]; rw [map_sub, derivLaurent_C, sub_zero]
      have hg1_ge : ((g1.order : ℤ) : WithTop ℤ) ≤ g1.orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg1_ne]
      obtain ⟨_, hcg1⟩ := hDt_coeff g1 g1.order hg1_ge
      rw [hDt_g1, HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : g1.order < b)).trans_le hgb)] at hcg1
      have hord_ne : (g1.order : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hg1_ne)
        ((mul_eq_zero.mp hcg1.symm).resolve_left
          (mul_ne_zero (pow_ne_zero 2 hT_ne) (pow_ne_zero 2 hord_ne)))
    have hg_ord_ge : ((g.order : ℤ) : WithTop ℤ) ≤ g.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne]
    obtain ⟨_, hcg⟩ := hDt_coeff g g.order hg_ord_ge
    rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : g.order < b)).trans_le hgb)] at hcg
    have hord_ne : (g.order : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ho_ne0
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hne)
      ((mul_eq_zero.mp hcg.symm).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hT_ne) (pow_ne_zero 2 hord_ne)))
  have hQP3_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Q_P 3).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro l hl
    by_cases hge : -2 * n ≤ l
    · exact hvanish_of_Dt_sq (Q_P 3) (-2 * n) m (hQP_ge 3).1 hddQP3.1 l hge (by omega) (by omega)
    · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : l < -2 * n)).trans_le (hQP_ge 3).1)
  have hQP3_rem : ((m : ℤ) : WithTop ℤ) ≤ (Q_P 3 - HahnSeries.C ((Q_P 3).coeff 0)).orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro l hl
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hl0 : l < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hl0).trans_le hQP3_nn),
          HahnSeries.coeff_single_of_ne (by omega), sub_self]
    · by_cases heq0 : l = 0
      · subst heq0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [HahnSeries.coeff_single_of_ne heq0, sub_zero]
        exact hvanish_of_Dt_sq (Q_P 3) (-2 * n) m (hQP_ge 3).1 hddQP3.1 l (by omega) hl heq0
  have hQP3_cm : T_inv ^ 2 * (m : ℂ) ^ 2 * (Q_P 3).coeff m = (4 * w)⁻¹ * S_m := by
    let g1 := Q_P 3 - HahnSeries.C ((Q_P 3).coeff 0)
    have hDt_g1 : Dt (Dt g1) = Dt (Dt (Q_P 3)) := by
      dsimp [Dt, g1]; rw [map_sub, derivLaurent_C, sub_zero]
    have hg1_cm : g1.coeff m = (Q_P 3).coeff m := by
      dsimp only [g1]; rw [HahnSeries.coeff_sub, HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    obtain ⟨_, hcg1⟩ := hDt_coeff g1 m hQP3_rem
    rw [hDt_g1, hddQP3.2, hg1_cm] at hcg1
    exact hcg1.symm
  have hddQM3_ge : ((3 * m : ℤ) : WithTop ℤ) ≤ (Dt (Dt (Q_M 3))).orderTop := by
    dsimp only [Dt, Q_M]
    rw [hEM_cov (R.qM 3), hEM_cov (covDeriv R.τ_inv (-R.i_ω) (R.qM 3)),
        show (3 * m : ℤ) = n + (3 * m - n) by omega]
    exact orderTop_mul_ge hEM_ge hDm3_ge
  have hQM3_rem : ((3 * m : ℤ) : WithTop ℤ) ≤ (Q_M 3 - HahnSeries.C (-3 * w)).orderTop := by
    have h0_eq : (Q_M 3).coeff 0 = -3 * w := (hQM_ge 3).2.trans hM3_eq
    rw [← h0_eq, le_orderTop_iff_coeff_eq_zero]
    intro l hl
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
    by_cases hl0 : l < 0
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr hl0).trans_le (hQM_ge 3).1),
          HahnSeries.coeff_single_of_ne (by omega), sub_self]
    · by_cases heq0 : l = 0
      · subst heq0; rw [HahnSeries.coeff_single_same, sub_self]
      · rw [HahnSeries.coeff_single_of_ne heq0, sub_zero]
        exact hvanish_of_Dt_sq (Q_M 3) 0 (3 * m) (hQM_ge 3).1 hddQM3_ge l (by omega) hl heq0
  -- Master Jacobi inertia relation `(dM 0 1)^2 + (dM 0 2)^2 + (dM 1 2)^2 + 4 * Q_P 3 * Q_M 3 = 3`:
  have hJac_d2 : (R.dM 0 1) ^ 2 + (R.dM 0 2) ^ 2 + (R.dM 1 2) ^ 2 +
      HahnSeries.C (4 : ℂ) * (Q_P 3 * Q_M 3) = HahnSeries.C (3 : ℂ) := by
    have hsP : Q_P 0 + Q_P 1 + Q_P 2 + Q_P 3 = 0 := by
      dsimp [Q_P]; have h := R.hsum_qP; rw [Fin.sum_univ_four] at h
      linear_combination E_P * h
    have hsM : Q_M 0 + Q_M 1 + Q_M 2 + Q_M 3 = 0 := by
      dsimp [Q_M]; have h := R.hsum_qM; rw [Fin.sum_univ_four] at h
      linear_combination E_M * h
    have hIn : Q_P 0 * Q_M 0 + Q_P 1 * Q_M 1 + Q_P 2 * Q_M 2 + Q_P 3 * Q_M 3 = 1 := by
      have h := R.hinertia; rw [Fin.sum_univ_four] at h
      rw [← h]; dsimp [Q_P, Q_M]
      calc (E_P * R.qP 0) * (E_M * R.qM 0) + (E_P * R.qP 1) * (E_M * R.qM 1) +
              (E_P * R.qP 2) * (E_M * R.qM 2) + (E_P * R.qP 3) * (E_M * R.qM 3)
          = (E_P * E_M) * (R.qP 0 * R.qM 0 + R.qP 1 * R.qM 1 + R.qP 2 * R.qM 2 +
              R.qP 3 * R.qM 3) := by ring
        _ = _ := by rw [hE_prod, one_mul]
    rw [← hQP_QM_d2 0 1, ← hQP_QM_d2 0 2, ← hQP_QM_d2 1 2,
        map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 4,
        map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3]
    linear_combination 3 * hIn - (Q_P 0 + Q_P 1 + Q_P 2) * hsM + Q_M 3 * hsP
  -- Coefficient `m` of `(R.dM e)^2` from `R.rM e + R.rM b = C(C_j)` (`m ≤ (R.rM b).orderTop`):
  have hd2_coeff_m : ∀ (a1 a2 b1 b2 : Fin 4) (Cj : ℝ),
      a1 ≠ a2 → (0 : ℝ) < Cj →
      R.rM a1 a2 + R.rM b1 b2 = HahnSeries.C (Cj : ℂ) →
      (R.rM a1 a2).coeff 0 = (Cj : ℂ) →
      ((m : ℤ) : WithTop ℤ) ≤ (R.rM b1 b2).orderTop →
      ((R.dM a1 a2) ^ 2).coeff m = 2 * ((Cj : ℂ)⁻¹) ^ 3 * (R.rM b1 b2).coeff m := by
    intro a1 a2 b1 b2 Cj ha_ne hCj hpot hrc0 hrb_ge
    have hCj_ne : (Cj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCj.ne'
    have hd_nn : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM a1 a2).orderTop := by
      have ho := (R.order_rM ha_ne).1
      have hr_ord0 : (R.rM a1 a2).order = 0 :=
        (order_eq_iff_orderTop_and_coeff.mpr ⟨hr_nn a1 a2 ha_ne, by rw [hrc0]; exact hCj_ne⟩).2
      rw [hr_ord0] at ho
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero ha_ne)]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hd2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((R.dM a1 a2) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hd_nn hd_nn
    have hd_c0 : (R.dM a1 a2).coeff 0 = (Cj : ℂ)⁻¹ := by
      have hcm := coeff_mul_at_sum_orderTop hd_nn (hr_nn a1 a2 ha_ne)
      rw [add_zero, R.hdr_inv ha_ne, hrc0] at hcm
      have h1 : (1 : LaurentSeries ℂ).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
      rw [h1] at hcm
      exact eq_inv_of_mul_eq_one_left hcm.symm
    have hd2_c0 : ((R.dM a1 a2) ^ 2).coeff 0 = ((Cj : ℂ)⁻¹) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop hd_nn hd_nn
      rw [add_zero, ← sq, hd_c0, ← sq] at hcm; exact hcm
    -- Identity: `C(Cj^2) * (dM)^2 - 1 = R.rM b * (R.rM a + C(Cj)) * (dM)^2`!
    have hid : HahnSeries.C ((Cj : ℂ) ^ 2) * (R.dM a1 a2) ^ 2 - 1 =
        R.rM b1 b2 * ((R.rM a1 a2 + HahnSeries.C (Cj : ℂ)) * (R.dM a1 a2) ^ 2) := by
      have hdr : R.dM a1 a2 * R.rM a1 a2 = 1 := R.hdr_inv ha_ne
      have hra : R.rM a1 a2 = HahnSeries.C (Cj : ℂ) - R.rM b1 b2 := by
        linear_combination hpot
      have hC2 : HahnSeries.C ((Cj : ℂ) ^ 2) = (HahnSeries.C (Cj : ℂ)) ^ 2 :=
        map_pow (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (Cj : ℂ) 2
      rw [hC2]
      calc (HahnSeries.C (Cj : ℂ)) ^ 2 * (R.dM a1 a2) ^ 2 - 1
          = (HahnSeries.C (Cj : ℂ)) ^ 2 * (R.dM a1 a2) ^ 2 -
              (R.dM a1 a2 * R.rM a1 a2) ^ 2 := by rw [hdr, one_pow]
        _ = (HahnSeries.C (Cj : ℂ) - R.rM a1 a2) *
              ((R.rM a1 a2 + HahnSeries.C (Cj : ℂ)) * (R.dM a1 a2) ^ 2) := by ring
        _ = R.rM b1 b2 * ((R.rM a1 a2 + HahnSeries.C (Cj : ℂ)) * (R.dM a1 a2) ^ 2) := by
          have : HahnSeries.C (Cj : ℂ) - R.rM a1 a2 = R.rM b1 b2 := by rw [hra]; ring
          rw [this]
    let G : LaurentSeries ℂ := (R.rM a1 a2 + HahnSeries.C (Cj : ℂ)) * (R.dM a1 a2) ^ 2
    have hG_nn : ((0 : ℤ) : WithTop ℤ) ≤ G.orderTop := by
      dsimp only [G]; rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (orderTop_add_ge (hr_nn a1 a2 ha_ne) (orderTop_C_nonneg (Cj : ℂ))) hd2_nn
    have hG_c0 : G.coeff 0 = 2 * (Cj : ℂ) * ((Cj : ℂ)⁻¹) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop
        (orderTop_add_ge (hr_nn a1 a2 ha_ne) (orderTop_C_nonneg (Cj : ℂ))) hd2_nn
      rw [add_zero] at hcm
      change G.coeff 0 = _ at hcm
      rw [HahnSeries.coeff_add, hrc0, HahnSeries.C_apply, HahnSeries.coeff_single_same,
          hd2_c0] at hcm
      rw [hcm]; ring
    have hcm_m := congrArg (fun f : LaurentSeries ℂ => f.coeff m) hid
    have hlhs_m : (HahnSeries.C ((Cj : ℂ) ^ 2) * (R.dM a1 a2) ^ 2 - 1).coeff m =
        (Cj : ℂ) ^ 2 * ((R.dM a1 a2) ^ 2).coeff m := by
      rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          show (1 : LaurentSeries ℂ).coeff m = 0 from
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
    have hrhs_m : (R.rM b1 b2 * G).coeff m = (R.rM b1 b2).coeff m * G.coeff 0 := by
      have h1 := coeff_mul_at_sum_orderTop hrb_ge hG_nn
      rwa [add_zero] at h1
    change (HahnSeries.C ((Cj : ℂ) ^ 2) * (R.dM a1 a2) ^ 2 - 1).coeff m =
      (R.rM b1 b2 * G).coeff m at hcm_m
    rw [hlhs_m, hrhs_m, hG_c0] at hcm_m
    apply mul_left_cancel₀ (pow_ne_zero 2 hCj_ne)
    rw [hcm_m]
    have hi : (Cj : ℂ) * (Cj : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hCj_ne
    calc (R.rM b1 b2).coeff m * (2 * (Cj : ℂ) * ((Cj : ℂ)⁻¹) ^ 2)
        = 2 * ((Cj : ℂ) * (Cj : ℂ)⁻¹) * (Cj : ℂ)⁻¹ * (R.rM b1 b2).coeff m := by ring
      _ = 2 * 1 * (Cj : ℂ)⁻¹ * (R.rM b1 b2).coeff m := by rw [hi]
      _ = ((Cj : ℂ) * (Cj : ℂ)⁻¹) ^ 2 * (2 * (Cj : ℂ)⁻¹ * (R.rM b1 b2).coeff m) := by
          rw [hi]; ring
      _ = (Cj : ℂ) ^ 2 * (2 * ((Cj : ℂ)⁻¹) ^ 3 * (R.rM b1 b2).coeff m) := by ring
  -- Master order-`m` identity:
  -- `T_inv^2 * m^2 * (2 C_a⁻³ r23_m + 2 C_b⁻³ r13_m + 2 C_c⁻³ r03_m) = 3 * S_m`!
  have hmaster_m :
      T_inv ^ 2 * (m : ℂ) ^ 2 *
        (2 * ((C_a : ℂ)⁻¹) ^ 3 * (R.rM 2 3).coeff m +
         2 * ((C_b : ℂ)⁻¹) ^ 3 * (R.rM 1 3).coeff m +
         2 * ((C_c : ℂ)⁻¹) ^ 3 * (R.rM 0 3).coeff m) = 3 * S_m := by
    have hQPQM_m : (Q_P 3 * Q_M 3).coeff m = (-3 * w) * (Q_P 3).coeff m := by
      let dP := Q_P 3 - HahnSeries.C ((Q_P 3).coeff 0)
      let dM := Q_M 3 - HahnSeries.C (-3 * w)
      have hsplit : Q_P 3 * Q_M 3 =
          HahnSeries.C ((Q_P 3).coeff 0 * (-3 * w)) +
            HahnSeries.C (-3 * w) * dP + Q_P 3 * dM := by
        dsimp [dP, dM]
        rw [map_mul (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]; ring
      have hdP_m : dP.coeff m = (Q_P 3).coeff m := by
        dsimp only [dP]; rw [HahnSeries.coeff_sub, HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      have hQdM_ge : ((3 * m : ℤ) : WithTop ℤ) ≤ (Q_P 3 * dM).orderTop := by
        rw [show (3 * m : ℤ) = 0 + 3 * m by omega]; exact orderTop_mul_ge hQP3_nn hQM3_rem
      rw [hsplit, HahnSeries.coeff_add, HahnSeries.coeff_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), zero_add,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hdP_m,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : m < 3 * m)).trans_le hQdM_ge), add_zero]
    have hc_jac := congrArg (fun f : LaurentSeries ℂ => f.coeff m) hJac_d2
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hQPQM_m,
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega),
        hd2_coeff_m 0 1 2 3 C_a (by decide) ha (by rwa [hR_rM]) hr01_c0 hr23_ge,
        hd2_coeff_m 0 2 1 3 C_b (by decide) hb (by rwa [hR_rM]) hr02_c0
          ((WithTop.coe_le_coe.mpr hmn).trans hr13_ge),
        hd2_coeff_m 1 2 0 3 C_c (by decide) hc (by rwa [hR_rM]) hr12_c0
          ((WithTop.coe_le_coe.mpr hmn).trans hr03_ge)] at hc_jac
    have h4w_inv : (4 : ℂ) * w * (4 * w)⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero (by norm_num) hw_ne)
    linear_combination
      T_inv ^ 2 * (m : ℂ) ^ 2 * hc_jac + 12 * w * hQP3_cm + 3 * S_m * h4w_inv
  -- Step 5: Rule out `m < n`, proving `m = n`!
  have hm_eq_n : m = n := by
    by_contra hne_mn
    have hlt_mn : m < n := lt_of_le_of_ne hmn hne_mn
    have hr03_m0 : (R.rM 0 3).coeff m = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlt_mn).trans_le hr03_ge)
    have hr13_m0 : (R.rM 1 3).coeff m = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlt_mn).trans_le hr13_ge)
    have hr23_m_ne : (R.rM 2 3).coeff m ≠ 0 := by
      have ho := (R.order_rM (by decide : (2 : Fin 4) ≠ 3)).1
      rw [hR_dM, hp23, neg_neg] at ho
      rw [← ho]; exact HahnSeries.coeff_order_eq_zero.not.mpr (R.rM_ne_zero (by decide))
    have hSm_eq : S_m = (R.rM 2 3).coeff m := by
      dsimp [S_m]; rw [hr03_m0, hr13_m0]; ring
    have hm_id := hmaster_m
    rw [hr03_m0, hr13_m0, hSm_eq, mul_zero, mul_zero, add_zero, add_zero] at hm_id
    have hfac : (T_inv ^ 2 * (m : ℂ) ^ 2 * (2 * ((C_a : ℂ)⁻¹) ^ 3) - 3) * (R.rM 2 3).coeff m = 0 := by
      linear_combination hm_id
    have h1 := (mul_eq_zero.mp hfac).resolve_right hr23_m_ne
    rw [hT2_eq] at h1
    have hreal_eq : ((neg_t * (m : ℝ) ^ 2 * (2 * (C_a⁻¹) ^ 3) - 3 : ℝ) : ℂ) = 0 := by
      push_cast; exact h1
    have hr0 : neg_t * (m : ℝ) ^ 2 * (2 * (C_a⁻¹) ^ 3) - 3 = 0 :=
      Complex.ofReal_eq_zero.mp hreal_eq
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      positivity
    have hCa_inv_pos : (0 : ℝ) < 2 * (C_a⁻¹) ^ 3 := by positivity
    have hprod_neg : neg_t * (m : ℝ) ^ 2 * (2 * (C_a⁻¹) ^ 3) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg_t hm_pos) hCa_inv_pos
    rw [sub_eq_zero.mp hr0] at hprod_neg
    norm_num at hprod_neg
  subst hm_eq_n
  -- Step 6: Now `m = n`: prove `C_a = C_b = C_c = C.U0 / 3` and `lam_F = -3 * C_a^3`!
  have hZ13_ne : ((R.dM 1 3) ^ 2).coeff (-2 * m) ≠ 0 := by
    rw [hR_dM]
    have hd_ge : ((-m : ℤ) : WithTop ℤ) ≤ (C.dM 1 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), hp13]
    rw [sq, show (-2 * m : ℤ) = -m + -m by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
    have hc13 : (C.dM 1 3).coeff (-m) ≠ 0 := by
      rw [← hp13]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero (by decide))
    exact mul_ne_zero hc13 hc13
  have hZ23_ne : ((R.dM 2 3) ^ 2).coeff (-2 * m) ≠ 0 := by
    rw [hR_dM]
    have hd_ge : ((-m : ℤ) : WithTop ℤ) ≤ (C.dM 2 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), hp23]
    rw [sq, show (-2 * m : ℤ) = -m + -m by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
    have hc23 : (C.dM 2 3).coeff (-m) ≠ 0 := by
      rw [← hp23]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero (by decide))
    exact mul_ne_zero hc23 hc23
  have hP1_ne : P 1 ≠ 0 := fun hp1 => by
    have h13 := hPM 1 3
    dsimp [P] at hP3_zero hp1
    rw [hP3_zero, hp1, sub_self, zero_mul] at h13
    exact hZ13_ne h13.symm
  have hP2_ne : P 2 ≠ 0 := fun hp2 => by
    have h23 := hPM 2 3
    dsimp [P] at hP3_zero hp2
    rw [hP3_zero, hp2, sub_self, zero_mul] at h23
    exact hZ23_ne h23.symm
  -- Distinctness of `P 0, P 1, P 2` and `2 * m ≤ (Q_M j - Q_M i).orderTop` on `{0, 1, 2}`:
  have hQM_diff_2m_of_P_ne : ∀ {i j : Fin 4}, i ≠ j →
      (R.dM i j).order = 0 → P j - P i ≠ 0 →
      ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M j - Q_M i).orderTop := by
    intro i j hij hd0 hPij
    have hd2_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((R.dM i j) ^ 2).orderTop := by
      have hd_ge : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM i j).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hij), hd0]
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hd_ge hd_ge
    have hQP_ij_ge : ((-2 * m : ℤ) : WithTop ℤ) ≤ (Q_P j - Q_P i).orderTop :=
      orderTop_sub_ge (hQP_ge j).1 (hQP_ge i).1
    have hQP_ij_c : (Q_P j - Q_P i).coeff (-2 * m) ≠ 0 := by
      rw [HahnSeries.coeff_sub, (hQP_ge j).2, (hQP_ge i).2]; exact hPij
    obtain ⟨hQP_ne, hQP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hQP_ij_ge, hQP_ij_c⟩
    obtain ⟨hge, _⟩ := orderTop_and_coeff_of_mul_eq hQP_ne hQP_ord hd2_ge (hQP_QM_d2 i j)
    rwa [show (0 - -2 * m : ℤ) = 2 * m by omega] at hge
  have hP_distinct : P 1 - P 0 ≠ 0 ∧ P 2 - P 0 ≠ 0 ∧ P 2 - P 1 ≠ 0 := by
    have hd2_c0_ne : ∀ {i j : Fin 4} (hij : i ≠ j), (R.dM i j).order = 0 →
        ((R.dM i j) ^ 2).coeff 0 ≠ 0 := by
      intro i j hij hd0
      have hd_ge : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM i j).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hij), hd0]
      have hdc : (R.dM i j).coeff 0 ≠ 0 := by
        rw [← hd0]; exact HahnSeries.coeff_order_eq_zero.not.mpr (R.dM_ne_zero hij)
      rw [sq, show (0 : ℤ) = 0 + 0 by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
      exact mul_ne_zero hdc hdc
    have hno_eq : ∀ (i j l : Fin 4),
        i ≠ j → i ≠ l → j ≠ l →
        (R.dM i j).order = 0 → (R.dM i l).order = 0 → (R.dM j l).order = 0 →
        P i + P j + P l = 0 → P i ≠ 0 → P j - P i ≠ 0 := by
      intro i j l hij hil hjl hdij hdil hdjl hsum_ijl hPi h0
      have hPji : P j = P i := sub_eq_zero.mp h0
      have hPli : P l - P i ≠ 0 := fun hli => by
        have hPl : P l = P i := sub_eq_zero.mp hli
        rw [hPji, hPl] at hsum_ijl
        have h3 : (3 : ℂ) * P i = 0 := by linear_combination hsum_ijl
        exact hPi ((mul_eq_zero.mp h3).resolve_left (by norm_num))
      have hPlj : P l - P j ≠ 0 := by rwa [hPji]
      have hM_li := hQM_diff_2m_of_P_ne hil hdil hPli
      have hM_lj := hQM_diff_2m_of_P_ne hjl hdjl hPlj
      have hM_ji : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M j - Q_M i).orderTop := by
        rw [show Q_M j - Q_M i = (Q_M l - Q_M i) - (Q_M l - Q_M j) by ring]
        exact orderTop_sub_ge hM_li hM_lj
      have hP_ji : ((-2 * m + 1 : ℤ) : WithTop ℤ) ≤ (Q_P j - Q_P i).orderTop :=
        succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge (hQP_ge j).1 (hQP_ge i).1)
          (by rw [HahnSeries.coeff_sub, (hQP_ge j).2, (hQP_ge i).2]; exact h0)
      have hd2_1 : ((1 : ℤ) : WithTop ℤ) ≤ ((R.dM i j) ^ 2).orderTop := by
        rw [← hQP_QM_d2 i j, show (1 : ℤ) = (-2 * m + 1) + 2 * m by omega]
        exact orderTop_mul_ge hP_ji hM_ji
      exact hd2_c0_ne hij hdij
        (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hd2_1))
    rw [hR_dM] at *
    exact ⟨hno_eq 0 1 2 (by decide) (by decide) (by decide) hf01 hf02 hf12 hP_tri_sum hP0_ne,
      hno_eq 0 2 1 (by decide) (by decide) (by decide) hf02 hf01 (by rw [C.hd_comm 2 1]; exact hf12)
        (by linear_combination hP_tri_sum) hP0_ne,
      hno_eq 1 2 0 (by decide) (by decide) (by decide) hf12 (by rw [C.hd_comm 1 0]; exact hf01)
        (by rw [C.hd_comm 2 0]; exact hf02) (by linear_combination hP_tri_sum) hP1_ne⟩
  have hQM10_ge : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M 1 - Q_M 0).orderTop :=
    hQM_diff_2m_of_P_ne (by decide) (by rw [hR_dM]; exact hf01) hP_distinct.1
  have hQM20_ge : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M 2 - Q_M 0).orderTop :=
    hQM_diff_2m_of_P_ne (by decide) (by rw [hR_dM]; exact hf02) hP_distinct.2.1
  have hQM21_ge : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M 2 - Q_M 1).orderTop :=
    hQM_diff_2m_of_P_ne (by decide) (by rw [hR_dM]; exact hf12) hP_distinct.2.2
  let X_P (i : Fin 4) : LaurentSeries ℂ := Q_P i + HahnSeries.C ((3 : ℂ)⁻¹) * Q_P 3
  let X_M (i : Fin 4) : LaurentSeries ℂ := Q_M i + HahnSeries.C ((3 : ℂ)⁻¹) * Q_M 3
  have hXM_ge : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      ((2 * m : ℤ) : WithTop ℤ) ≤ (X_M i).orderTop := by
    intro i hi
    have hsM : Q_M 0 + Q_M 1 + Q_M 2 + Q_M 3 = 0 := by
      dsimp [Q_M]; have h := R.hsum_qM; rw [Fin.sum_univ_four] at h
      linear_combination E_M * h
    have hc3 : HahnSeries.C ((3 : ℂ)⁻¹) * (3 : LaurentSeries ℂ) = 1 := by
      have h3 : (3 : LaurentSeries ℂ) = HahnSeries.C (3 : ℂ) :=
        (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3).symm
      rw [h3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    rcases hi_cases with rfl | rfl | rfl
    · have hid0 : X_M 0 = HahnSeries.C ((3 : ℂ)⁻¹) * (-(Q_M 1 - Q_M 0) - (Q_M 2 - Q_M 0)) := by
        dsimp only [X_M]
        linear_combination -(Q_M 0) * hc3 + HahnSeries.C ((3 : ℂ)⁻¹) * hsM
      rw [hid0, show (2 * m : ℤ) = 0 + 2 * m by omega]
      refine orderTop_mul_ge (orderTop_C_nonneg ((3 : ℂ)⁻¹)) (orderTop_sub_ge ?_ hQM20_ge)
      rwa [orderTop_neg_eq]
    · have hid1 : X_M 1 = HahnSeries.C ((3 : ℂ)⁻¹) * ((Q_M 1 - Q_M 0) - (Q_M 2 - Q_M 1)) := by
        dsimp only [X_M]
        linear_combination -(Q_M 1) * hc3 + HahnSeries.C ((3 : ℂ)⁻¹) * hsM
      rw [hid1, show (2 * m : ℤ) = 0 + 2 * m by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg ((3 : ℂ)⁻¹)) (orderTop_sub_ge hQM10_ge hQM21_ge)
    · have hid2 : X_M 2 = HahnSeries.C ((3 : ℂ)⁻¹) * ((Q_M 2 - Q_M 0) + (Q_M 2 - Q_M 1)) := by
        dsimp only [X_M]
        linear_combination -(Q_M 2) * hc3 + HahnSeries.C ((3 : ℂ)⁻¹) * hsM
      rw [hid2, show (2 * m : ℤ) = 0 + 2 * m by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg ((3 : ℂ)⁻¹)) (orderTop_add_ge hQM20_ge hQM21_ge)
  -- Minus leading vector `y i := (X_M i).coeff (2 * m)` satisfies the exact same internal
  -- eigenvalue equation `lam_F * y i = F_M i` and `(P j - P i) * (y j - y i) = (C_{ij}⁻¹)^2`!
  let y (i : Fin 4) : ℂ := (X_M i).coeff (2 * m)
  have hy_sum : y 0 + y 1 + y 2 = 0 := by
    have hsM : Q_M 0 + Q_M 1 + Q_M 2 + Q_M 3 = 0 := by
      dsimp [Q_M]; have h := R.hsum_qM; rw [Fin.sum_univ_four] at h
      linear_combination E_M * h
    have hc3 : HahnSeries.C ((3 : ℂ)⁻¹) * (3 : LaurentSeries ℂ) = 1 := by
      have h3 : (3 : LaurentSeries ℂ) = HahnSeries.C (3 : ℂ) :=
        (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3).symm
      rw [h3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hXsum : X_M 0 + X_M 1 + X_M 2 = 0 := by
      dsimp [X_M]; linear_combination hsM + Q_M 3 * hc3
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff (2 * m)) hXsum
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_zero] at hc0
    exact hc0
  have hPy_prod :
      (P 1 - P 0) * (y 1 - y 0) = ((C_a : ℂ)⁻¹) ^ 2 ∧
      (P 2 - P 0) * (y 2 - y 0) = ((C_b : ℂ)⁻¹) ^ 2 ∧
      (P 2 - P 1) * (y 2 - y 1) = ((C_c : ℂ)⁻¹) ^ 2 := by
    have hprod_ij : ∀ (i j : Fin 4) (Cj : ℝ),
        i ∈ ({0, 1, 2} : Finset (Fin 4)) → j ∈ ({0, 1, 2} : Finset (Fin 4)) → i ≠ j →
        0 < Cj → (R.rM i j).coeff 0 = (Cj : ℂ) →
        (P j - P i) * (y j - y i) = ((Cj : ℂ)⁻¹) ^ 2 := by
      intro i j Cj hi hj hij hCj hrc0
      have hCj_ne : (Cj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCj.ne'
      have hXdiff : Q_M j - Q_M i = X_M j - X_M i := by dsimp [X_M]; ring
      have hQM_ji_ge : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M j - Q_M i).orderTop := by
        rw [hXdiff]; exact orderTop_sub_ge (hXM_ge j hj) (hXM_ge i hi)
      have hcm := coeff_mul_at_sum_orderTop
        (orderTop_sub_ge (hQP_ge j).1 (hQP_ge i).1) hQM_ji_ge
      rw [show (-2 * m + 2 * m : ℤ) = 0 by omega, hQP_QM_d2 i j, HahnSeries.coeff_sub,
          (hQP_ge j).2, (hQP_ge i).2, hXdiff, HahnSeries.coeff_sub] at hcm
      have hd_nn : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM i j).orderTop := by
        have ho := (R.order_rM hij).1
        have hr0 : (R.rM i j).order = 0 :=
          (order_eq_iff_orderTop_and_coeff.mpr ⟨hr_nn i j hij, by rw [hrc0]; exact hCj_ne⟩).2
        rw [hr0] at ho
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hij)]
        exact WithTop.coe_le_coe.mpr (by omega)
      have hdc : (R.dM i j).coeff 0 = (Cj : ℂ)⁻¹ := by
        have h1 := coeff_mul_at_sum_orderTop hd_nn (hr_nn i j hij)
        rw [add_zero, R.hdr_inv hij, hrc0] at h1
        have hone : (1 : LaurentSeries ℂ).coeff 0 = 1 := HahnSeries.coeff_single_same 0 1
        rw [hone] at h1; exact eq_inv_of_mul_eq_one_left h1.symm
      have hd2c := coeff_mul_at_sum_orderTop hd_nn hd_nn
      rw [add_zero, ← sq, hdc, ← sq] at hd2c
      exact hcm.symm.trans hd2c
    exact ⟨hprod_ij 0 1 C_a (by decide) (by decide) (by decide) ha hr01_c0,
      hprod_ij 0 2 C_b (by decide) (by decide) (by decide) hb hr02_c0,
      hprod_ij 1 2 C_c (by decide) (by decide) (by decide) hc hr12_c0⟩
  have hy_eig0 : lam_F * y 0 =
      ((C_a ^ 3 : ℝ) : ℂ) * (y 1 - y 0) + ((C_b ^ 3 : ℝ) : ℂ) * (y 2 - y 0) := by
    obtain ⟨_, hcy0⟩ := hDt_coeff (X_M 0) (2 * m) (hXM_ge 0 (by decide))
    have hDt_X0 : Dt (Dt (X_M 0)) =
        Dt (Dt (Q_M 0)) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_M 3)) := by
      have hC_Dt : ∀ (c : ℂ) (f : LaurentSeries ℂ), Dt (HahnSeries.C c * f) = HahnSeries.C c * Dt f := by
        intro c f; dsimp only [Dt]
        rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]; ring
      have hDt_add : ∀ f g : LaurentSeries ℂ, Dt (f + g) = Dt f + Dt g := by
        intro f g; dsimp only [Dt]; rw [map_add, mul_add]
      dsimp only [X_M]
      rw [hDt_add, hDt_add, hC_Dt, hC_Dt]
    have hext0 : (HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_M 3))).coeff (2 * m) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : 2 * m < 3 * m)).trans_le hddQM3_ge), mul_zero]
    have hpol0 : ((3 * m : ℤ) : WithTop ℤ) ≤ ((R.rM 0 3) ^ 3 * (Q_M 3 - Q_M 0)).orderTop := by
      rw [show (3 * m : ℤ) = 3 * m + 0 by omega]
      exact orderTop_mul_ge (hr_pow3_ge hr03_ge) (orderTop_sub_ge (hQM_ge 3).1 (hQM_ge 0).1)
    have hQ0_c : (Dt (Dt (Q_M 0))).coeff (2 * m) =
        ((C_a ^ 3 : ℝ) : ℂ) * (y 1 - y 0) + ((C_b ^ 3 : ℝ) : ℂ) * (y 2 - y 0) := by
      rw [hDt_sq_QM 0]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
        sub_zero, zero_add, HahnSeries.coeff_add]
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : 2 * m < 3 * m)).trans_le hpol0), add_zero]
      have h10 : Q_M 1 - Q_M 0 = X_M 1 - X_M 0 := by dsimp [X_M]; ring
      have h20 : Q_M 2 - Q_M 0 = X_M 2 - X_M 0 := by dsimp [X_M]; ring
      have hQM10_ge' : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M 1 - Q_M 0).orderTop := by
        rw [h10]; exact orderTop_sub_ge (hXM_ge 1 (by decide)) (hXM_ge 0 (by decide))
      have hQM20_ge' : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M 2 - Q_M 0).orderTop := by
        rw [h20]; exact orderTop_sub_ge (hXM_ge 2 (by decide)) (hXM_ge 0 (by decide))
      have hc10 := coeff_mul_at_sum_orderTop (hr3_nn 0 1 (by decide)) hQM10_ge'
      have hc20 := coeff_mul_at_sum_orderTop (hr3_nn 0 2 (by decide)) hQM20_ge'
      rw [zero_add, hpow3_c0 (hr_nn 0 1 (by decide)), hr01_c0, h10, HahnSeries.coeff_sub] at hc10
      rw [zero_add, hpow3_c0 (hr_nn 0 2 (by decide)), hr02_c0, h20, HahnSeries.coeff_sub] at hc20
      rw [h10, h20, hc10, hc20]; dsimp [y]; push_cast; ring
    rw [hDt_X0, HahnSeries.coeff_add, hext0, add_zero, hQ0_c] at hcy0
    rw [hcy0]; dsimp [lam_F, y]; push_cast; ring
  -- Deduce `C_a = C_b = C_c` and `lam_F = -3 * C_a^3` from `(P, y)` (`2×2` det ≠ 0 vs `= 0`):
  have hC_all_eq : C_a = C_b ∧ C_b = C_c ∧ lam_F = -3 * ((C_a ^ 3 : ℝ) : ℂ) := by
    let u1 : ℂ := P 1 - P 0
    let u2 : ℂ := P 2 - P 0
    let u3 : ℂ := P 2 - P 1
    let v1 : ℂ := y 1 - y 0
    let v2 : ℂ := y 2 - y 0
    let A_a : ℂ := 3 * ((C_a ^ 3 : ℝ) : ℂ) + lam_F
    let A_b : ℂ := 3 * ((C_b ^ 3 : ℝ) : ℂ) + lam_F
    let A_c : ℂ := 3 * ((C_c ^ 3 : ℝ) : ℂ) + lam_F
    have hrel_P0 : A_a * u1 + A_b * u2 = 0 := by
      dsimp [A_a, A_b, u1, u2, F0] at hP_eig ⊢
      linear_combination -3 * hP_eig.1 + lam_F * hP_tri_sum
    have hrel_y0 : A_a * v1 + A_b * v2 = 0 := by
      dsimp [A_a, A_b, v1, v2] at hy_eig0 ⊢
      linear_combination -3 * hy_eig0 + lam_F * hy_sum
    have hrel_P2 : A_b * u2 + A_c * u3 = 0 := by
      dsimp [A_b, A_c, u2, u3, F2] at hP_eig ⊢
      linear_combination 3 * hP_eig.2.2 - lam_F * hP_tri_sum
    by_cases hdet : u1 * v2 - u2 * v1 ≠ 0
    · have hAa_det : A_a * (u1 * v2 - u2 * v1) = 0 := by
        linear_combination v2 * hrel_P0 - u2 * hrel_y0
      have hAb_det : A_b * (u1 * v2 - u2 * v1) = 0 := by
        linear_combination u1 * hrel_y0 - v1 * hrel_P0
      have hAa0 : A_a = 0 := (mul_eq_zero.mp hAa_det).resolve_right hdet
      have hAb0 : A_b = 0 := (mul_eq_zero.mp hAb_det).resolve_right hdet
      have hAc0 : A_c = 0 := by
        rw [hAb0, zero_mul, zero_add] at hrel_P2
        exact (mul_eq_zero.mp hrel_P2).resolve_right hP_distinct.2.2
      have hlam_a : lam_F = -3 * ((C_a ^ 3 : ℝ) : ℂ) := by
        dsimp [A_a] at hAa0; linear_combination hAa0
      have hab3_c : ((C_a ^ 3 : ℝ) : ℂ) = ((C_b ^ 3 : ℝ) : ℂ) := by
        dsimp [A_a, A_b] at hAa0 hAb0
        apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        linear_combination hAa0 - hAb0
      have hbc3_c : ((C_b ^ 3 : ℝ) : ℂ) = ((C_c ^ 3 : ℝ) : ℂ) := by
        dsimp [A_b, A_c] at hAb0 hAc0
        apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        linear_combination hAb0 - hAc0
      have hab3 : C_a ^ 3 = C_b ^ 3 := Complex.ofReal_injective hab3_c
      have hbc3 : C_b ^ 3 = C_c ^ 3 := Complex.ofReal_injective hbc3_c
      have hcube_inj : ∀ {x z : ℝ}, 0 < x → 0 < z → x ^ 3 = z ^ 3 → x = z := by
        intro x z hx hz h3
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_left₀ hlt hx.le (by decide : 3 ≠ 0)).ne h3
        · exact (pow_lt_pow_left₀ hgt hz.le (by decide : 3 ≠ 0)).ne' h3
      exact ⟨hcube_inj ha hb hab3, hcube_inj hb hc hbc3, hlam_a⟩
    · -- Collinear branch `u1 * v2 - u2 * v1 = 0`: excluded by `collinear_star_limit_impossible`!
      exfalso
      push Not at hdet
      have hu1_ne : u1 ≠ 0 := hP_distinct.1
      let c_col : ℂ := v1 * u1⁻¹
      have hv1_eq : v1 = c_col * u1 := by dsimp [c_col]; rw [mul_assoc, inv_mul_cancel₀ hu1_ne, mul_one]
      have hv2_eq : v2 = c_col * u2 := by
        dsimp [c_col]
        apply mul_left_cancel₀ hu1_ne
        calc u1 * v2 = u2 * v1 := sub_eq_zero.mp hdet
          _ = u1 * (v1 * u1⁻¹ * u2) := by
            calc u2 * v1 = (u1 * u1⁻¹) * u2 * v1 := by rw [mul_inv_cancel₀ hu1_ne, one_mul]
              _ = u1 * (v1 * u1⁻¹ * u2) := by ring
      have hv3_eq : y 2 - y 1 = c_col * u3 := by
        have hy21 : y 2 - y 1 = v2 - v1 := by dsimp [v1, v2]; ring
        have hu21 : u3 = u2 - u1 := by dsimp [u1, u2, u3]; ring
        rw [hy21, hv1_eq, hv2_eq, hu21]; ring
      have hc1 : c_col * u1 ^ 2 = ((C_a : ℂ)⁻¹) ^ 2 := by
        have h := hPy_prod.1; dsimp [u1, v1] at hv1_eq ⊢; rw [hv1_eq] at h
        linear_combination h
      have hc2 : c_col * u2 ^ 2 = ((C_b : ℂ)⁻¹) ^ 2 := by
        have h := hPy_prod.2.1; dsimp [u2, v2] at hv2_eq ⊢; rw [hv2_eq] at h
        linear_combination h
      have hc3 : c_col * u3 ^ 2 = ((C_c : ℂ)⁻¹) ^ 2 := by
        have h := hPy_prod.2.2; dsimp [u3] at hv3_eq ⊢; rw [hv3_eq] at h
        linear_combination h
      have hCa_ne : (C_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hCb_ne : (C_b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      have hCc_ne : (C_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hcc_ne : c_col ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hc1; exact pow_ne_zero 2 (inv_ne_zero hCa_ne) hc1.symm
      have hrat_sq : (u2 * u1⁻¹) ^ 2 = (((C_a / C_b : ℝ) : ℂ)) ^ 2 := by
        apply mul_left_cancel₀ (mul_ne_zero hcc_ne (pow_ne_zero 2 hu1_ne))
        have hlhs : c_col * u1 ^ 2 * (u2 * u1⁻¹) ^ 2 = c_col * u2 ^ 2 := by
          have hi : u1 * u1⁻¹ = 1 := mul_inv_cancel₀ hu1_ne
          calc c_col * u1 ^ 2 * (u2 * u1⁻¹) ^ 2 = c_col * u2 ^ 2 * (u1 * u1⁻¹) ^ 2 := by ring
            _ = c_col * u2 ^ 2 := by rw [hi]; ring
        rw [hlhs, hc2, hc1]; push_cast
        field_simp [hCa_ne, hCb_ne]
      have hex_ρ : ∃ ρ : ℝ, u2 = (ρ : ℂ) * u1 ∧ |ρ| = C_a / C_b := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrat_sq with hpos_r | hneg_r
        · refine ⟨C_a / C_b, ?_, abs_of_pos (div_pos ha hb)⟩
          rw [← hpos_r, mul_assoc, inv_mul_cancel₀ hu1_ne, mul_one]
        · refine ⟨-(C_a / C_b), ?_, by rw [abs_neg, abs_of_pos (div_pos ha hb)]⟩
          rw [Complex.ofReal_neg, ← hneg_r, mul_assoc, inv_mul_cancel₀ hu1_ne, mul_one]
      obtain ⟨ρ, hu2_ρ, habs_ρ⟩ := hex_ρ
      have hu3_ρ : u3 = ((ρ - 1 : ℝ) : ℂ) * u1 := by
        have : u3 = u2 - u1 := by dsimp [u1, u2, u3]; ring
        rw [this, hu2_ρ]; push_cast; ring
      have habs_ρ1 : |ρ - 1| = C_a / C_c := by
        have hsq3 : (((ρ - 1 : ℝ) : ℂ)) ^ 2 = (((C_a / C_c : ℝ) : ℂ)) ^ 2 := by
          apply mul_left_cancel₀ (mul_ne_zero hcc_ne (pow_ne_zero 2 hu1_ne))
          have hl : c_col * u1 ^ 2 * (((ρ - 1 : ℝ) : ℂ)) ^ 2 = c_col * u3 ^ 2 := by
            rw [hu3_ρ]; ring
          rw [hl, hc3, hc1]; push_cast
          field_simp [hCa_ne, hCc_ne]
        have hsq_r : (ρ - 1) ^ 2 = (C_a / C_c) ^ 2 :=
          Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using hsq3)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_r with h1 | h1
        · rw [h1, abs_of_pos (div_pos ha hc)]
        · rw [h1, abs_neg, abs_of_pos (div_pos ha hc)]
      have hρ0 : ρ ≠ 0 := fun h0 => by
        rw [h0, Complex.ofReal_zero, zero_mul] at hu2_ρ; exact hP_distinct.2.1 hu2_ρ
      have hρ1 : ρ ≠ 1 := fun h1 => by
        rw [h1, sub_self, Complex.ofReal_zero, zero_mul] at hu3_ρ; exact hP_distinct.2.2 hu3_ρ
      have hρ_m1 : ρ ≠ -1 := fun hm1 => by
        have h3P0 : (3 : ℂ) * P 0 = -(u1 + u2) := by
          dsimp [u1, u2]; linear_combination hP_tri_sum
        rw [hu2_ρ, hm1] at h3P0; push_cast at h3P0
        have : (3 : ℂ) * P 0 = 0 := by linear_combination h3P0
        exact hP0_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have hρ_2 : ρ ≠ 2 := fun h2 => by
        have h3P1 : (3 : ℂ) * P 1 = 2 * u1 - u2 := by
          dsimp [u1, u2]; linear_combination hP_tri_sum
        rw [hu2_ρ, h2] at h3P1; push_cast at h3P1
        have : (3 : ℂ) * P 1 = 0 := by linear_combination h3P1
        exact hP1_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
      have hρ_half : 2 * ρ - 1 ≠ 0 := fun hhalf => by
        have h3P2 : (3 : ℂ) * P 2 = 2 * u2 - u1 := by
          dsimp [u1, u2]; linear_combination hP_tri_sum
        rw [hu2_ρ] at h3P2
        have h21 : 2 * ((ρ : ℂ) * u1) - u1 = (((2 * ρ - 1 : ℝ) : ℂ)) * u1 := by push_cast; ring
        rw [h21, hhalf, Complex.ofReal_zero, zero_mul] at h3P2
        exact hP2_ne ((mul_eq_zero.mp h3P2).resolve_left (by norm_num))
      have hCb_eq : C_b = C_a * |ρ|⁻¹ := by
        have ha_ne_r : |ρ| ≠ 0 := abs_ne_zero.mpr hρ0
        rw [habs_ρ]; field_simp [ha.ne', hb.ne']
      have hCc_eq : C_c = C_a * |ρ - 1|⁻¹ := by
        rw [habs_ρ1]; field_simp [ha.ne', hc.ne']
      let μ_r : ℝ := -neg_f / (3 * C_a ^ 3)
      have hμ_pos : 0 < μ_r := by
        dsimp [μ_r]
        exact div_pos (neg_pos.mpr hneg_f) (mul_pos (by norm_num) (pow_pos ha 3))
      have hlam_μ : lam_F = ((-3 * C_a ^ 3 * μ_r : ℝ) : ℂ) := by
        rw [hlamF_eq]; congr 1; dsimp [μ_r]
        have h3a : (3 : ℝ) * C_a ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha.ne')
        field_simp [h3a]
      -- Extract the 3 real equations from `hrel_P0`, `hP_eig.2.1`, and `hrel_P2`:
      have hrel_P1 : A_a * u1 - A_c * u3 = 0 := by
        dsimp [A_a, A_c, u1, u3, F1] at hP_eig ⊢
        linear_combination 3 * hP_eig.2.1 - lam_F * hP_tri_sum
      have h3a : 0 < 3 * C_a ^ 3 := mul_pos (by norm_num) (pow_pos ha 3)
      have heq0 : μ_r * (1 + ρ) = 1 + ρ * |ρ|⁻¹ ^ 3 := by
        dsimp [A_a, A_b] at hrel_P0
        rw [hu2_ρ, hlam_μ, hCb_eq] at hrel_P0
        have hfac : ((((3 * C_a ^ 3) * (1 + ρ * |ρ|⁻¹ ^ 3 - μ_r * (1 + ρ)) : ℝ) : ℂ)) * u1 = 0 := by
          push_cast at hrel_P0 ⊢; linear_combination hrel_P0
        have h0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hu1_ne)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h3a.ne')).symm
      have heq1 : μ_r * (2 - ρ) = 1 - (ρ - 1) * |ρ - 1|⁻¹ ^ 3 := by
        dsimp [A_a, A_c] at hrel_P1
        rw [hu3_ρ, hlam_μ, hCc_eq] at hrel_P1
        have hfac : ((((3 * C_a ^ 3) * (1 - (ρ - 1) * |ρ - 1|⁻¹ ^ 3 - μ_r * (2 - ρ)) : ℝ) : ℂ)) *
            u1 = 0 := by
          push_cast at hrel_P1 ⊢; linear_combination hrel_P1
        have h0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hu1_ne)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h3a.ne')).symm
      have heq2 : μ_r * (2 * ρ - 1) = ρ * |ρ|⁻¹ ^ 3 + (ρ - 1) * |ρ - 1|⁻¹ ^ 3 := by
        dsimp [A_b, A_c] at hrel_P2
        rw [hu2_ρ, hu3_ρ, hlam_μ, hCb_eq, hCc_eq] at hrel_P2
        have hfac :
            ((((3 * C_a ^ 3) * (ρ * |ρ|⁻¹ ^ 3 + (ρ - 1) * |ρ - 1|⁻¹ ^ 3 -
              μ_r * (2 * ρ - 1)) : ℝ) : ℂ)) * u1 = 0 := by
          push_cast at hrel_P2 ⊢; linear_combination hrel_P2
        have h0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hu1_ne)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h3a.ne')).symm
      exact collinear_star_limit_impossible hμ_pos hρ0 hρ1 hρ_m1 hρ_half hρ_2 heq0 heq1 heq2
  -- Deduce `C_a = C_b = C_c = C.U0 / 3`:
  have hC_sum : C_a + C_b + C_c = C.U0 := by
    have hs := C.hr_sum
    rw [Fin.sum_univ_six] at hs
    dsimp [sqDistPair, Matrix.cons_val] at hs
    have hsum_C : (HahnSeries.C (C_a : ℂ) : LaurentSeries ℂ) +
        HahnSeries.C (C_b : ℂ) + HahnSeries.C (C_c : ℂ) =
        HahnSeries.C (C.U0 : ℂ) := by
      simpa using (by linear_combination -hpot_a - hpot_b - hpot_c + hs :
        (HahnSeries.C (C_a : ℂ) : LaurentSeries ℂ) +
          HahnSeries.C (C_b : ℂ) + HahnSeries.C (C_c : ℂ) =
          HahnSeries.C (algebraMap ℂ ℂ (C.U0 : ℂ)))
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hsum_C
    simp only [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc0
    exact Complex.ofReal_injective (by push_cast; exact hc0)
  have hCa_U0 : C_a = C.U0 / 3 := by
    rw [← hC_all_eq.2.1, ← hC_all_eq.1] at hC_sum
    apply mul_right_cancel₀ (by norm_num : (3 : ℝ) ≠ 0)
    linear_combination hC_sum
  have hCb_U0 : C_b = C.U0 / 3 := hC_all_eq.1.symm.trans hCa_U0
  have hCc_U0 : C_c = C.U0 / 3 := hC_all_eq.2.1.symm.trans hCb_U0
  -- Step 7: Deduce `S_m = 0` from `hmaster_m` and `lam_F = -3 * C_a^3` (`-(3/2) * S_m = 3 * S_m`):
  have hSm_zero : S_m = 0 := by
    have hm_id := hmaster_m
    rw [← hC_all_eq.2.1, ← hC_all_eq.1] at hm_id
    have h1 : T_inv ^ 2 * (m : ℂ) ^ 2 * (2 * ((C_a : ℂ)⁻¹) ^ 3) * S_m = 3 * S_m := by
      dsimp [S_m] at hm_id ⊢; linear_combination hm_id
    have h4T : 4 * (m : ℂ) ^ 2 * T_inv ^ 2 = -3 * ((C_a ^ 3 : ℝ) : ℂ) := hC_all_eq.2.2
    have hCa_ne : (C_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hCa_inv : ((C_a ^ 3 : ℝ) : ℂ) * ((C_a : ℂ)⁻¹) ^ 3 = 1 := by
      push_cast; rw [← mul_pow, mul_inv_cancel₀ hCa_ne, one_pow]
    have h9 : (-9 : ℂ) * S_m = 0 := by
      linear_combination 2 * h1 - (((C_a : ℂ)⁻¹) ^ 3 * S_m) * h4T + (3 * S_m) * hCa_inv
    exact (mul_eq_zero.mp h9).resolve_left (by norm_num)
  -- Step 8: Principal-part cancellation via `Dt`-eigenfunction `W_n` and difference of squares!
  let a0 : ℂ := (R.dM 0 3).coeff (-m)
  let a1 : ℂ := (R.dM 1 3).coeff (-m)
  let a2 : ℂ := (R.dM 2 3).coeff (-m)
  have ha0_ne : a0 ≠ 0 := by
    dsimp [a0]; rw [hR_dM, ← hp03]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne03)
  have ha1_ne : a1 ≠ 0 := by
    dsimp [a1]; rw [hR_dM, ← hp13]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero (by decide))
  have ha2_ne : a2 ≠ 0 := by
    dsimp [a2]; rw [hR_dM, ← hp23]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero (by decide))
  have ha_inv_sum : a0⁻¹ + a1⁻¹ + a2⁻¹ = 0 := by
    have hc03 := (R.order_rM hne03).2
    have hc13 := (R.order_rM (by decide : (1 : Fin 4) ≠ 3)).2
    have hc23 := (R.order_rM (by decide : (2 : Fin 4) ≠ 3)).2
    rw [hR_dM, hp03, neg_neg] at hc03
    rw [hR_dM, hp13, neg_neg] at hc13
    rw [hR_dM, hp23, neg_neg] at hc23
    dsimp [S_m] at hSm_zero
    rw [hc03, hc13, hc23] at hSm_zero
    simpa [a0, a1, a2, hR_dM] using hSm_zero
  have ha_sq_eq : a0 ^ 2 = 4 * w * P 0 ∧ a1 ^ 2 = 4 * w * P 1 ∧ a2 ^ 2 = 4 * w * P 2 := by
    have hsq_i : ∀ (i : Fin 4), i ∈ ({0, 1, 2} : Finset (Fin 4)) →
        (R.dM i 3).order = -m →
        ((R.dM i 3).coeff (-m)) ^ 2 = 4 * w * P i := by
      intro i hi ho
      have hi3 : i ≠ 3 := by fin_cases i <;> simp at hi <;> decide
      have hd_ge : ((-m : ℤ) : WithTop ℤ) ≤ (R.dM i 3).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hi3), ho]
      have hcm := coeff_mul_at_sum_orderTop hd_ge hd_ge
      rw [show (-m + -m : ℤ) = -2 * m by omega, ← sq, ← sq, ← hPM i 3] at hcm
      have hMi : (R.qM i).coeff (-m) = w := by
        fin_cases i <;> simp at hi
        · rfl
        · exact hM_tri.1
        · exact hM_tri.2
      dsimp [P] at hP3_zero ⊢
      rw [hP3_zero, hMi, hM3_eq] at hcm
      rw [← hcm]; ring
    exact ⟨hsq_i 0 (by decide) (by rwa [hR_dM]),
      hsq_i 1 (by decide) (by rwa [hR_dM]),
      hsq_i 2 (by decide) (by rwa [hR_dM])⟩
  have ha_sum_zero : a0 + a1 + a2 = 0 := by
    have ha_sq_sum : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 0 := by
      rw [ha_sq_eq.1, ha_sq_eq.2.1, ha_sq_eq.2.2]; linear_combination 4 * w * hP_tri_sum
    have he2 : a1 * a2 + a0 * a2 + a0 * a1 = 0 := by
      have hmul : (a0⁻¹ + a1⁻¹ + a2⁻¹) * (a0 * a1 * a2) = 0 := by rw [ha_inv_sum, zero_mul]
      have hrew : (a0⁻¹ + a1⁻¹ + a2⁻¹) * (a0 * a1 * a2) = a1 * a2 + a0 * a2 + a0 * a1 := by
        calc (a0⁻¹ + a1⁻¹ + a2⁻¹) * (a0 * a1 * a2)
            = (a0⁻¹ * a0) * (a1 * a2) + (a1⁻¹ * a1) * (a0 * a2) + (a2⁻¹ * a2) * (a0 * a1) := by
              ring
          _ = _ := by
            rw [inv_mul_cancel₀ ha0_ne, inv_mul_cancel₀ ha1_ne, inv_mul_cancel₀ ha2_ne]; ring
      rwa [hrew] at hmul
    have hsum_sq : (a0 + a1 + a2) ^ 2 = 0 := by linear_combination ha_sq_sum + 2 * he2
    exact sq_eq_zero_iff.mp hsum_sq
  -- Construct `W_n : LaurentSeries ℂ` with `W_n.order = -m`, `W_n.coeff (-m) = 1`, and
  -- `Dt W_n = -C(m * T_inv) * W_n` via `exists_inertial_gauge_of_int_residue`!
  have hω_Wn_ord : ((-1 : ℤ) : WithTop ℤ) ≤
      (HahnSeries.C ((m : ℂ) * T_inv) * R.τ_inv⁻¹).orderTop := by
    obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
    rw [hk1] at hinv_ord
    have hinv_ge : ((-1 : ℤ) : WithTop ℤ) ≤ (R.τ_inv⁻¹).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero R.hτ_ne), hinv_ord]
    have hm := orderTop_mul_ge (orderTop_C_nonneg ((m : ℂ) * T_inv)) hinv_ge
    rwa [zero_add] at hm
  have hω_Wn_c : (HahnSeries.C ((m : ℂ) * T_inv) * R.τ_inv⁻¹).coeff (-1) = (m : ℂ) := by
    obtain ⟨hinv_ord, hinv_c⟩ := order_inv_laurent R.hτ_ne
    rw [hk1] at hinv_ord hinv_c
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hinv_c]
    dsimp [T_inv]
    rw [mul_assoc, mul_inv_cancel₀ hT_ne, mul_one]
  obtain ⟨_, W_n, _, _, hWn_ne, _, hWn_ord, _, hWn_c, _, hWn_cov⟩ :=
    exists_inertial_gauge_of_int_residue R.hτ_ne hω_Wn_ord m hω_Wn_c
  have hDt_Wn : Dt W_n = HahnSeries.C (-(m : ℂ) * T_inv) * W_n := by
    have h1 := hWn_cov 1
    dsimp [Dt, covDeriv] at h1 ⊢
    rw [mul_one, derivLaurent.map_one_eq_zero, mul_zero, zero_add, mul_one,
        ← map_neg (HahnSeries.C : ℂ →+* LaurentSeries ℂ)] at h1
    rw [h1, mul_comm W_n]; congr 2; ring
  have hDt_sq_Wn2 : Dt (Dt (W_n ^ 2)) = HahnSeries.C lam_F * (W_n ^ 2) := by
    have h1 : Dt (W_n ^ 2) = HahnSeries.C (-2 * (m : ℂ) * T_inv) * (W_n ^ 2) := by
      dsimp [Dt] at hDt_Wn ⊢
      rw [sq, derivLaurent.leibniz, smul_eq_mul]
      have hrew : R.τ_inv * (W_n * derivLaurent W_n + W_n * derivLaurent W_n) =
          2 * W_n * (R.τ_inv * derivLaurent W_n) := by ring
      rw [hrew, hDt_Wn]
      have h2C : (2 : LaurentSeries ℂ) = HahnSeries.C (2 : ℂ) :=
        (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 2).symm
      calc 2 * W_n * (HahnSeries.C (-(m : ℂ) * T_inv) * W_n)
          = ((2 : LaurentSeries ℂ) * HahnSeries.C (-(m : ℂ) * T_inv)) * (W_n * W_n) := by ring
        _ = HahnSeries.C (-2 * (m : ℂ) * T_inv) * (W_n * W_n) := by
          rw [h2C, ← map_mul]; congr 2; ring
    have hC_Dt : ∀ (c : ℂ) (f : LaurentSeries ℂ), Dt (HahnSeries.C c * f) = HahnSeries.C c * Dt f := by
      intro c f; dsimp [Dt]
      rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]; ring
    rw [h1, hC_Dt, h1, ← mul_assoc, ← map_mul (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
    congr 2; dsimp [lam_F]; ring
  have hWn_ge : ((-m : ℤ) : WithTop ℤ) ≤ W_n.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hWn_ne, hWn_ord]
  have hWn2_ge : ((-2 * m : ℤ) : WithTop ℤ) ≤ (W_n ^ 2).orderTop ∧
      (W_n ^ 2).coeff (-2 * m) = 1 := by
    refine ⟨?_, ?_⟩
    · rw [sq, show (-2 * m : ℤ) = -m + -m by omega]; exact orderTop_mul_ge hWn_ge hWn_ge
    · have hcm := coeff_mul_at_sum_orderTop hWn_ge hWn_ge
      rw [show (-m + -m : ℤ) = -2 * m by omega, ← sq, hWn_c, mul_one] at hcm; exact hcm
  -- Prove `-m ≤ (X_P i - C(P i) * W_n ^ 2).orderTop` for `i ∈ {0, 1, 2}`:
  have hr_sub_C3 : ∀ (a1 a2 b1 b2 : Fin 4),
      a1 ≠ a2 → R.rM a1 a2 + R.rM b1 b2 = HahnSeries.C (C_a : ℂ) →
      ((m : ℤ) : WithTop ℤ) ≤ (R.rM b1 b2).orderTop →
      ((m : ℤ) : WithTop ℤ) ≤ ((R.rM a1 a2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))).orderTop := by
    intro a1 a2 b1 b2 ha_ne hpot hrb_ge
    have hra : R.rM a1 a2 = HahnSeries.C (C_a : ℂ) - R.rM b1 b2 := by linear_combination hpot
    have hfac : (R.rM a1 a2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) =
        (-R.rM b1 b2) * ((R.rM a1 a2) ^ 2 + R.rM a1 a2 * HahnSeries.C (C_a : ℂ) +
          (HahnSeries.C (C_a : ℂ)) ^ 2) := by
      have hC3 : (HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) : LaurentSeries ℂ) =
          (HahnSeries.C (C_a : ℂ)) ^ 3 := by
        push_cast; exact map_pow (HahnSeries.C : ℂ →+* LaurentSeries ℂ) (C_a : ℂ) 3
      rw [hC3]
      have hdiff : R.rM a1 a2 - HahnSeries.C (C_a : ℂ) = -R.rM b1 b2 := by rw [hra]; ring
      calc (R.rM a1 a2) ^ 3 - (HahnSeries.C (C_a : ℂ)) ^ 3
          = (R.rM a1 a2 - HahnSeries.C (C_a : ℂ)) *
              ((R.rM a1 a2) ^ 2 + R.rM a1 a2 * HahnSeries.C (C_a : ℂ) +
                (HahnSeries.C (C_a : ℂ)) ^ 2) := by ring
        _ = _ := by rw [hdiff]
    rw [hfac, show (m : ℤ) = m + 0 by omega]
    refine orderTop_mul_ge (by rwa [orderTop_neg_eq]) (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_)
    · rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (hr_nn a1 a2 ha_ne) (hr_nn a1 a2 ha_ne)
    · rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_nn a1 a2 ha_ne) (orderTop_C_nonneg (C_a : ℂ))
    · rw [sq, show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (orderTop_C_nonneg (C_a : ℂ)) (orderTop_C_nonneg (C_a : ℂ))
  have hr01_sub : ((m : ℤ) : WithTop ℤ) ≤
      ((R.rM 0 1) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))).orderTop :=
    hr_sub_C3 0 1 2 3 (by decide) (by rwa [hR_rM]) hr23_ge
  have hr02_sub : ((m : ℤ) : WithTop ℤ) ≤
      ((R.rM 0 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))).orderTop :=
    hr_sub_C3 0 2 1 3 (by decide) (by rw [hR_rM, hC_all_eq.1]; exact hpot_b) hr13_ge
  have hr12_sub : ((m : ℤ) : WithTop ℤ) ≤
      ((R.rM 1 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))).orderTop :=
    hr_sub_C3 1 2 0 3 (by decide)
      (by rw [hR_rM, hC_all_eq.1, hC_all_eq.2.1]; exact hpot_c) hr03_ge
  have hXP_sum : X_P 0 + X_P 1 + X_P 2 = 0 := by
    have hsP : Q_P 0 + Q_P 1 + Q_P 2 + Q_P 3 = 0 := by
      dsimp [Q_P]; have h := R.hsum_qP; rw [Fin.sum_univ_four] at h
      linear_combination E_P * h
    have hc3 : HahnSeries.C ((3 : ℂ)⁻¹) * (3 : LaurentSeries ℂ) = 1 := by
      have h3 : (3 : LaurentSeries ℂ) = HahnSeries.C (3 : ℂ) :=
        (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3).symm
      rw [h3, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    dsimp only [X_P]; linear_combination hsP + Q_P 3 * hc3
  have hXP_ode_rem : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      ((-m : ℤ) : WithTop ℤ) ≤ (Dt (Dt (X_P i)) - HahnSeries.C lam_F * X_P i).orderTop := by
    intro i hi
    have hDt_Xi : Dt (Dt (X_P i)) =
        Dt (Dt (Q_P i)) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) := by
      have hC_Dt : ∀ (c : ℂ) (f : LaurentSeries ℂ), Dt (HahnSeries.C c * f) = HahnSeries.C c * Dt f := by
        intro c f; dsimp only [Dt]
        rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]; ring
      have hDt_add : ∀ f g : LaurentSeries ℂ, Dt (f + g) = Dt f + Dt g := by
        intro f g; dsimp only [Dt]; rw [map_add, mul_add]
      dsimp only [X_P]
      rw [hDt_add, hDt_add, hC_Dt, hC_Dt]
    have hext_ge : ((-m : ℤ) : WithTop ℤ) ≤ (HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3))).orderTop :=
      (WithTop.coe_le_coe.mpr (by omega : -m ≤ 0 + m)).trans
        (orderTop_mul_ge (orderTop_C_nonneg ((3 : ℂ)⁻¹)) hddQP3.1)
    have hlam_C : HahnSeries.C lam_F =
        (-3 : LaurentSeries ℂ) * HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) := by
      rw [hC_all_eq.2.2, map_mul, map_neg, map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3]
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
    rcases hi_cases with rfl | rfl | rfl <;>
      (rw [hDt_Xi, hDt_sq_QP _, hlam_C];
       simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
         sub_zero])
    · have hid0 :
          0 + (R.rM 0 1) ^ 3 * (Q_P 1 - Q_P 0) + (R.rM 0 2) ^ 3 * (Q_P 2 - Q_P 0) +
            (R.rM 0 3) ^ 3 * (Q_P 3 - Q_P 0) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) -
            (-3 : LaurentSeries ℂ) * HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * X_P 0 =
          ((R.rM 0 1) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 1 - Q_P 0) +
          ((R.rM 0 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 2 - Q_P 0) +
          (R.rM 0 3) ^ 3 * (Q_P 3 - Q_P 0) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) +
          HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * (X_P 0 + X_P 1 + X_P 2) := by
        dsimp only [X_P]; ring
      rw [hid0, hXP_sum, mul_zero, add_zero]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) hext_ge
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr01_sub (orderTop_sub_ge (hQP_ge 1).1 (hQP_ge 0).1)
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr02_sub (orderTop_sub_ge (hQP_ge 2).1 (hQP_ge 0).1)
      · exact (WithTop.coe_le_coe.mpr (by omega : -m ≤ 3 * m + -2 * m)).trans
          (orderTop_mul_ge (hr_pow3_ge hr03_ge) (orderTop_sub_ge (hQP_ge 3).1 (hQP_ge 0).1))
    · rw [R.hr_comm 1 0]
      have hid1 :
          (R.rM 0 1) ^ 3 * (Q_P 0 - Q_P 1) + 0 + (R.rM 1 2) ^ 3 * (Q_P 2 - Q_P 1) +
            (R.rM 1 3) ^ 3 * (Q_P 3 - Q_P 1) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) -
            (-3 : LaurentSeries ℂ) * HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * X_P 1 =
          ((R.rM 0 1) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 0 - Q_P 1) +
          ((R.rM 1 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 2 - Q_P 1) +
          (R.rM 1 3) ^ 3 * (Q_P 3 - Q_P 1) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) +
          HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * (X_P 0 + X_P 1 + X_P 2) := by
        dsimp only [X_P]; ring
      rw [hid1, hXP_sum, mul_zero, add_zero]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) hext_ge
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr01_sub (orderTop_sub_ge (hQP_ge 0).1 (hQP_ge 1).1)
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr12_sub (orderTop_sub_ge (hQP_ge 2).1 (hQP_ge 1).1)
      · exact (WithTop.coe_le_coe.mpr (by omega : -m ≤ 3 * m + -2 * m)).trans
          (orderTop_mul_ge (hr_pow3_ge hr13_ge) (orderTop_sub_ge (hQP_ge 3).1 (hQP_ge 1).1))
    · rw [R.hr_comm 2 0, R.hr_comm 2 1]
      have hid2 :
          (R.rM 0 2) ^ 3 * (Q_P 0 - Q_P 2) + (R.rM 1 2) ^ 3 * (Q_P 1 - Q_P 2) + 0 +
            (R.rM 2 3) ^ 3 * (Q_P 3 - Q_P 2) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) -
            (-3 : LaurentSeries ℂ) * HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * X_P 2 =
          ((R.rM 0 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 0 - Q_P 2) +
          ((R.rM 1 2) ^ 3 - HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ))) * (Q_P 1 - Q_P 2) +
          (R.rM 2 3) ^ 3 * (Q_P 3 - Q_P 2) + HahnSeries.C ((3 : ℂ)⁻¹) * Dt (Dt (Q_P 3)) +
          HahnSeries.C (((C_a ^ 3 : ℝ) : ℂ)) * (X_P 0 + X_P 1 + X_P 2) := by
        dsimp only [X_P]; ring
      rw [hid2, hXP_sum, mul_zero, add_zero]
      refine orderTop_add_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) hext_ge
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr02_sub (orderTop_sub_ge (hQP_ge 0).1 (hQP_ge 2).1)
      · rw [show (-m : ℤ) = m + (-2 * m) by omega]
        exact orderTop_mul_ge hr12_sub (orderTop_sub_ge (hQP_ge 1).1 (hQP_ge 2).1)
      · exact (WithTop.coe_le_coe.mpr (by omega : -m ≤ 3 * m + -2 * m)).trans
          (orderTop_mul_ge (hr_pow3_ge hr23_ge) (orderTop_sub_ge (hQP_ge 3).1 (hQP_ge 2).1))
  have hXP_prin : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      ((-m : ℤ) : WithTop ℤ) ≤ (X_P i - HahnSeries.C (P i) * W_n ^ 2).orderTop := by
    intro i hi
    let δ : LaurentSeries ℂ := X_P i - HahnSeries.C (P i) * W_n ^ 2
    have hXPi_ge : ((-2 * m : ℤ) : WithTop ℤ) ≤ (X_P i).orderTop ∧
        (X_P i).coeff (-2 * m) = P i := by
      dsimp only [X_P]
      have h3_ge : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C ((3 : ℂ)⁻¹) * Q_P 3).orderTop := by
        rw [show (0 : ℤ) = 0 + 0 by omega]
        exact orderTop_mul_ge (orderTop_C_nonneg ((3 : ℂ)⁻¹)) hQP3_nn
      refine ⟨orderTop_add_ge (hQP_ge i).1
        ((WithTop.coe_le_coe.mpr (by omega : -2 * m ≤ 0)).trans h3_ge), ?_⟩
      rw [HahnSeries.coeff_add, (hQP_ge i).2,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -2 * m < 0)).trans_le h3_ge), add_zero]
    have hδ_ge1 : ((-2 * m + 1 : ℤ) : WithTop ℤ) ≤ δ.orderTop := by
      dsimp only [δ]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge hXPi_ge.1
          (by rw [show (-2 * m : ℤ) = 0 + (-2 * m) by omega]
              exact orderTop_mul_ge (orderTop_C_nonneg (P i)) hWn2_ge.1)) ?_
      rw [HahnSeries.coeff_sub, hXPi_ge.2, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          hWn2_ge.2, mul_one, sub_self]
    have hδ_ode : ((-m : ℤ) : WithTop ℤ) ≤ (Dt (Dt δ) - HahnSeries.C lam_F * δ).orderTop := by
      have hlin : Dt (Dt δ) - HahnSeries.C lam_F * δ =
          Dt (Dt (X_P i)) - HahnSeries.C lam_F * X_P i := by
        have hC_Dt : ∀ (c : ℂ) (f : LaurentSeries ℂ),
            Dt (HahnSeries.C c * f) = HahnSeries.C c * Dt f := by
          intro c f; dsimp [Dt]
          rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]
          ring
        have hDt_sub : ∀ f g : LaurentSeries ℂ, Dt (f - g) = Dt f - Dt g := by
          intro f g; dsimp [Dt]; rw [map_sub, mul_sub]
        dsimp [δ]
        rw [hDt_sub, hDt_sub, hC_Dt, hC_Dt, hDt_sq_Wn2]; ring
      rw [hlin]; exact hXP_ode_rem i hi
    by_contra hlt_m
    push Not at hlt_m
    change δ.orderTop < ((-m : ℤ) : WithTop ℤ) at hlt_m
    have hδ_ne : δ ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.orderTop_zero] at hlt_m
      exact not_le_of_gt hlt_m le_top
    let l : ℤ := δ.order
    have hl_lt : l < -m := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hδ_ne, WithTop.coe_lt_coe] at hlt_m
      exact hlt_m
    have hl_gt : -2 * m < l := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hδ_ne, WithTop.coe_le_coe] at hδ_ge1
      dsimp [l]; omega
    have hδ_ord_ge : ((l : ℤ) : WithTop ℤ) ≤ δ.orderTop := by
      dsimp [l]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hδ_ne]
    obtain ⟨_, hcδ⟩ := hDt_coeff δ l hδ_ord_ge
    have hode0 : (Dt (Dt δ) - HahnSeries.C lam_F * δ).coeff l = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hl_lt).trans_le hδ_ode)
    rw [HahnSeries.coeff_sub, hcδ, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at hode0
    dsimp [lam_F] at hode0
    have hfac : T_inv ^ 2 * (((l ^ 2 - 4 * m ^ 2 : ℤ) : ℂ)) * δ.coeff l = 0 := by
      push_cast; linear_combination hode0
    have hδc_ne : δ.coeff l ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hδ_ne
    have hl2_ne : l ^ 2 - 4 * m ^ 2 ≠ 0 := by
      intro hsq
      have hf : (l - 2 * m) * (l + 2 * m) = 0 := by
        calc (l - 2 * m) * (l + 2 * m) = l ^ 2 - 4 * m ^ 2 := by ring
          _ = 0 := hsq
      rcases mul_eq_zero.mp hf with h1 | h2 <;> omega
    exact (Int.cast_ne_zero.mpr hl2_ne)
      ((mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hδc_ne)).resolve_left
        (pow_ne_zero 2 hT_ne))
  -- Difference of squares on `(R.dM i 3)^2 - (C(a_i) * W_n)^2`:
  have hd_i3_prin : ∀ (i : Fin 4) (ai : ℂ),
      i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      (R.dM i 3).order = -m →
      (R.dM i 3).coeff (-m) = ai →
      ai ≠ 0 →
      ai ^ 2 = 4 * w * P i →
      ((0 : ℤ) : WithTop ℤ) ≤ (R.dM i 3 - HahnSeries.C ai * W_n).orderTop := by
    intro i ai hi ho hai hai_ne hai_sq
    have hi3 : i ≠ 3 := by fin_cases i <;> simp at hi <;> decide
    have hΔP : ((-m : ℤ) : WithTop ℤ) ≤ (Q_P i - Q_P 3 - HahnSeries.C (P i) * W_n ^ 2).orderTop := by
      have hrew : Q_P i - Q_P 3 - HahnSeries.C (P i) * W_n ^ 2 =
          (X_P i - HahnSeries.C (P i) * W_n ^ 2) - HahnSeries.C ((4 : ℂ) * (3 : ℂ)⁻¹) * Q_P 3 := by
        dsimp only [X_P]
        have h43 : (HahnSeries.C ((4 : ℂ) * (3 : ℂ)⁻¹) : LaurentSeries ℂ) =
            1 + HahnSeries.C ((3 : ℂ)⁻¹) := by
          rw [map_mul, map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 4]
          have hc3 : (HahnSeries.C (3 : ℂ) : LaurentSeries ℂ) * HahnSeries.C ((3 : ℂ)⁻¹) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
          have h3C : (3 : LaurentSeries ℂ) = HahnSeries.C (3 : ℂ) :=
            (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3).symm
          rw [← h3C] at hc3
          linear_combination hc3
        rw [h43]; ring
      rw [hrew]
      refine orderTop_sub_ge (hXP_prin i hi)
        ((WithTop.coe_le_coe.mpr (by omega : -m ≤ 0 + 0)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hQP3_nn))
    have hΔM : ((2 * m : ℤ) : WithTop ℤ) ≤ (Q_M i - Q_M 3 - HahnSeries.C (4 * w)).orderTop := by
      have hrew : Q_M i - Q_M 3 - HahnSeries.C (4 * w) =
          X_M i - HahnSeries.C ((4 : ℂ) * (3 : ℂ)⁻¹) * (Q_M 3 - HahnSeries.C (-3 * w)) := by
        dsimp only [X_M]
        have h43 : (HahnSeries.C ((4 : ℂ) * (3 : ℂ)⁻¹) : LaurentSeries ℂ) =
            1 + HahnSeries.C ((3 : ℂ)⁻¹) := by
          rw [map_mul, map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 4]
          have hc3 : (HahnSeries.C (3 : ℂ) : LaurentSeries ℂ) * HahnSeries.C ((3 : ℂ)⁻¹) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
          have h3C : (3 : LaurentSeries ℂ) = HahnSeries.C (3 : ℂ) :=
            (map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 3).symm
          rw [← h3C] at hc3
          linear_combination hc3
        have h4w : (HahnSeries.C (4 * w) : LaurentSeries ℂ) =
            -HahnSeries.C ((4 : ℂ) * (3 : ℂ)⁻¹) * HahnSeries.C (-3 * w) := by
          rw [neg_mul, ← map_mul, ← map_neg]
          congr 1; ring
        rw [h4w, h43]; ring
      rw [hrew]
      refine orderTop_sub_ge (hXM_ge i hi)
        ((WithTop.coe_le_coe.mpr (by omega : 2 * m ≤ 0 + 3 * m)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hQM3_rem))
    have hd2_diff : ((-m : ℤ) : WithTop ℤ) ≤
        ((R.dM i 3) ^ 2 - (HahnSeries.C ai * W_n) ^ 2).orderTop := by
      let dP := Q_P i - Q_P 3 - HahnSeries.C (P i) * W_n ^ 2
      let dM := Q_M i - Q_M 3 - HahnSeries.C (4 * w)
      have hsplit : (R.dM i 3) ^ 2 - (HahnSeries.C ai * W_n) ^ 2 =
          dP * (Q_M i - Q_M 3) + (HahnSeries.C (P i) * W_n ^ 2) * dM := by
        rw [← hQP_QM_d2 i 3, mul_pow, ← map_pow (HahnSeries.C : ℂ →+* LaurentSeries ℂ),
            hai_sq, map_mul (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
        dsimp [dP, dM]; ring
      rw [hsplit]
      refine orderTop_add_ge ?_ ?_
      · rw [show (-m : ℤ) = -m + 0 by omega]
        exact orderTop_mul_ge hΔP (orderTop_sub_ge (hQM_ge i).1 (hQM_ge 3).1)
      · exact (WithTop.coe_le_coe.mpr (by omega : -m ≤ (0 + -2 * m) + 2 * m)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg (P i)) hWn2_ge.1) hΔM)
    have hsum_ord : (R.dM i 3 + HahnSeries.C ai * W_n) ≠ 0 ∧
        (R.dM i 3 + HahnSeries.C ai * W_n).order = -m := by
      have hd_ge : ((-m : ℤ) : WithTop ℤ) ≤ (R.dM i 3).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hi3), ho]
      have haW_ge : ((-m : ℤ) : WithTop ℤ) ≤ (HahnSeries.C ai * W_n).orderTop := by
        rw [show (-m : ℤ) = 0 + -m by omega]
        exact orderTop_mul_ge (orderTop_C_nonneg ai) hWn_ge
      refine order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_add_ge hd_ge haW_ge, ?_⟩
      rw [HahnSeries.coeff_add, hai, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          hWn_c, mul_one, ← two_mul]
      exact mul_ne_zero (by norm_num) hai_ne
    have hprod_sq : (R.dM i 3 + HahnSeries.C ai * W_n) * (R.dM i 3 - HahnSeries.C ai * W_n) =
        (R.dM i 3) ^ 2 - (HahnSeries.C ai * W_n) ^ 2 := by ring
    obtain ⟨hge0, _⟩ := orderTop_and_coeff_of_mul_eq hsum_ord.1 hsum_ord.2 hd2_diff hprod_sq
    rwa [sub_self] at hge0
  have hd03_p := hd_i3_prin 0 a0 (by decide) (by rwa [hR_dM]) rfl ha0_ne ha_sq_eq.1
  have hd13_p := hd_i3_prin 1 a1 (by decide) (by rwa [hR_dM]) rfl ha1_ne ha_sq_eq.2.1
  have hd23_p := hd_i3_prin 2 a2 (by decide) (by rwa [hR_dM]) rfl ha2_ne ha_sq_eq.2.2
  refine ⟨rfl, ⟨hCa_U0, hCb_U0, hCc_U0⟩, ?_⟩
  rw [Fin.sum_univ_six, ← hR_dM]
  dsimp [sqDistPair, Matrix.cons_val]
  have hd01_nn : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM 0 1).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero (by decide)), hR_dM, hf01]
  have hd02_nn : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM 0 2).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero (by decide)), hR_dM, hf02]
  have hd12_nn : ((0 : ℤ) : WithTop ℤ) ≤ (R.dM 1 2).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero (by decide)), hR_dM, hf12]
  have hsum_rew : R.dM 0 1 + R.dM 0 2 + R.dM 0 3 + R.dM 1 2 + R.dM 1 3 + R.dM 2 3 =
      (R.dM 0 1 + R.dM 0 2 + R.dM 1 2) +
      ((R.dM 0 3 - HahnSeries.C a0 * W_n) + (R.dM 1 3 - HahnSeries.C a1 * W_n) +
        (R.dM 2 3 - HahnSeries.C a2 * W_n)) +
      HahnSeries.C (a0 + a1 + a2) * W_n := by
    rw [map_add (HahnSeries.C : ℂ →+* LaurentSeries ℂ),
        map_add (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
    ring
  rw [hsum_rew, ha_sum_zero, map_zero (HahnSeries.C : ℂ →+* LaurentSeries ℂ), zero_mul, add_zero]
  exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge hd01_nn hd02_nn) hd12_nn)
    (orderTop_add_ge (orderTop_add_ge hd03_p hd13_p) hd23_p)

end CovariantCircularArc

private lemma edgeOfPair_compl_cls :
    ∀ i0 i1 i2 i3 : Fin 4,
      i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      ((edgeOfPair i0 i1 = 0 ∧ edgeOfPair i2 i3 = 5) ∨
       (edgeOfPair i0 i1 = 5 ∧ edgeOfPair i2 i3 = 0)) ∨
      ((edgeOfPair i0 i1 = 1 ∧ edgeOfPair i2 i3 = 4) ∨
       (edgeOfPair i0 i1 = 4 ∧ edgeOfPair i2 i3 = 1)) ∨
      ((edgeOfPair i0 i1 = 2 ∧ edgeOfPair i2 i3 = 3) ∨
       (edgeOfPair i0 i1 = 3 ∧ edgeOfPair i2 i3 = 2)) := by
  have hbool : ∀ i0 i1 i2 i3 : Fin 4,
      (!(i0 == i1) && !(i0 == i2) && !(i0 == i3) && !(i1 == i2) && !(i1 == i3) && !(i2 == i3)) = false ∨
      (((edgeOfPair i0 i1 == 0 && edgeOfPair i2 i3 == 5) ||
        (edgeOfPair i0 i1 == 5 && edgeOfPair i2 i3 == 0)) ||
       (((edgeOfPair i0 i1 == 1 && edgeOfPair i2 i3 == 4) ||
         (edgeOfPair i0 i1 == 4 && edgeOfPair i2 i3 == 1)) ||
        ((edgeOfPair i0 i1 == 2 && edgeOfPair i2 i3 == 3) ||
         (edgeOfPair i0 i1 == 3 && edgeOfPair i2 i3 == 2)))) = true := by
    decide
  intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
  have hneq :
      (!(i0 == i1) && !(i0 == i2) && !(i0 == i3) && !(i1 == i2) && !(i1 == i3) && !(i2 == i3)) = true := by
    simp [beq_eq_false_iff_ne, h01, h02, h03, h12, h13, h23]
  rcases hbool i0 i1 i2 i3 with hfalse | htrue
  · rw [hneq] at hfalse; cases hfalse
  · simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using htrue

set_option synthInstance.maxHeartbeats 80000 in
private lemma edgeOfPair_star_hits_05 :
    ∀ i0 i1 i2 i3 : Fin 4,
      i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      (edgeOfPair i0 i3 = 0 ∨ edgeOfPair i0 i3 = 5) ∨
      (edgeOfPair i1 i3 = 0 ∨ edgeOfPair i1 i3 = 5) ∨
      (edgeOfPair i2 i3 = 0 ∨ edgeOfPair i2 i3 = 5) := by
  decide

set_option maxHeartbeats 800000 in
/-- **Main Section 8.3 Infinity Theorem on `LaurentPhaseArc ℂ` (`saari_equal_mass.tex:5161–5333`, `0 sorry`):**
At any shape-infinity place (`∃ e, (A.d e).order < 0`) of a `LaurentPhaseArc ℂ` whose three
complementary partial potentials equal positive real constants `C₁, C₂, C₃ > 0`:
1. `C₁ = A.U0 / 3 ∧ C₂ = A.U0 / 3 ∧ C₃ = A.U0 / 3`,
2. Each complementary group `{0, 5}`, `{1, 4}`, `{2, 3}` has one edge with `(A.d e).order < 0` and
   its companion with `(A.d b).order = 0` (so `A.d 0 + A.d 5` has a pole `(A.d 0 + A.d 5).order < 0`!),
3. `0 ≤ (∑ e : Fin 6, A.d e).orderTop` (cancellation of all principal parts). -/
theorem LaurentPhaseArc.infinity_star_equal_potentials_and_principal_sum
    (A : LaurentPhaseArc ℂ)
    (h_inf : ∃ e : Fin 6, (A.d e).order < 0)
    {C1 C2 C3 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) (hC3 : 0 < C3)
    (hpot1 : A.r 0 + A.r 5 = HahnSeries.C (C1 : ℂ))
    (hpot2 : A.r 1 + A.r 4 = HahnSeries.C (C2 : ℂ))
    (hpot3 : A.r 2 + A.r 3 = HahnSeries.C (C3 : ℂ)) :
    (C1 = A.U0 / 3 ∧ C2 = A.U0 / 3 ∧ C3 = A.U0 / 3) ∧
    ((A.d 0 + A.d 5).orderTop < 0) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (∑ e : Fin 6, A.d e).orderTop) := by
  obtain ⟨hd_le0, hr_nn⟩ := A.no_distance_zeros_at_shape_infinity h_inf
  -- No complementary pair can both have poles:
  have hno_both_poles : ∀ (e b : Fin 6) (Cj : ℝ),
      0 < Cj → A.r e + A.r b = HahnSeries.C (Cj : ℂ) →
      ¬((A.d e).order < 0 ∧ (A.d b).order < 0) := by
    intro e b Cj hCj hpot ⟨he, hb⟩
    have hre0 : (A.r e).coeff 0 = 0 := by
      have ho : 1 ≤ (A.r e).order := by rw [(A.order_r_and_coeff e).1]; omega
      have hge : ((1 : ℤ) : WithTop ℤ) ≤ (A.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.r_ne_zero e), WithTop.coe_le_coe]; exact ho
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
    have hrb0 : (A.r b).coeff 0 = 0 := by
      have ho : 1 ≤ (A.r b).order := by rw [(A.order_r_and_coeff b).1]; omega
      have hge : ((1 : ℤ) : WithTop ℤ) ≤ (A.r b).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.r_ne_zero b), WithTop.coe_le_coe]; exact ho
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
    have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot
    rw [HahnSeries.coeff_add, hre0, hrb0, add_zero, HahnSeries.C_apply,
        HahnSeries.coeff_single_same] at hc0
    exact (Complex.ofReal_ne_zero.mpr hCj.ne') hc0.symm
  -- Find minimum signed-distance order `-n < 0`:
  obtain ⟨e_min, _, he_min_le⟩ :=
    Finset.exists_min_image Finset.univ (fun e : Fin 6 => (A.d e).order) Finset.univ_nonempty
  obtain ⟨e_inf, he_inf⟩ := h_inf
  let n : ℤ := -(A.d e_min).order
  have hn : 1 ≤ n := by
    have := he_min_le e_inf (Finset.mem_univ e_inf); dsimp [n]; omega
  have he_min_ord : (A.d e_min).order = -n := by dsimp [n]; omega
  have hmin : ∀ e : Fin 6, -n ≤ (A.d e).order := fun e => by
    have := he_min_le e (Finset.mem_univ e); dsimp [n]; omega
  let C0 := A.toCovariant
  have hC0_d : ∀ e : Fin 6, C0.dM (sqDistPair e).1 (sqDistPair e).2 = A.d e := by
    intro e; fin_cases e <;> rfl
  have hC0_r : ∀ e : Fin 6, C0.rM (sqDistPair e).1 (sqDistPair e).2 = A.r e := by
    intro e; fin_cases e <;> rfl
  have hmin_C0 : ∀ a b : Fin 4, a ≠ b → -n ≤ (C0.dM a b).order := by
    intro a b hab
    rw [← C0.dM_sqDistPair_edgeOfPair hab, hC0_d]; exact hmin _
  have hmax_C0 : ∀ a b : Fin 4, a ≠ b → (C0.dM a b).order ≤ 0 := by
    intro a b hab
    rw [← C0.dM_sqDistPair_edgeOfPair hab, hC0_d]; exact hd_le0 _
  let pmask : Fin 6 → Bool := fun e => decide ((A.d e).order = -n)
  -- `2 ≤ maskCount pmask ≤ 3`:
  have hp_ge2 : 2 ≤ maskCount pmask := by
    obtain ⟨hPR, hMR⟩ := C0.reorient_orderTop_ge_neg_maxPole (sqDistPair_fst_ne_snd e_min) hn
      hmin_C0 (by rw [hC0_d]; exact he_min_ord)
    obtain ⟨_, _, _, _, hZ_sum, _⟩ :=
      (C0.reorient (sqDistPair_fst_ne_snd e_min)).leading_pole_invariants hn hPR hMR
    let S_p := Finset.univ.filter (fun e : Fin 6 => pmask e = true)
    have hmem : e_min ∈ S_p := by
      simp [S_p, pmask, he_min_ord]
    have hpos : 1 ≤ S_p.card := Finset.card_pos.mpr ⟨e_min, hmem⟩
    change 2 ≤ S_p.card
    by_contra hlt2
    have hc1 : S_p.card = 1 := by omega
    obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp hc1
    have he1_eq : e_min = e1 := Finset.mem_singleton.mp (he1 ▸ hmem)
    subst he1_eq
    have hZ_other0 : ∀ e : Fin 6, e ≠ e_min →
        ((C0.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n) = 0 := by
      intro e he_ne
      have hnot : e ∉ S_p := by rw [he1, Finset.mem_singleton]; exact he_ne
      simp only [S_p, pmask, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_iff] at hnot
      have hgt : -n < (A.d e).order := lt_of_le_of_ne (hmin e) (Ne.symm hnot)
      rw [hC0_d]
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
      rw [sq, HahnSeries.orderTop_mul,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (A.d_ne_zero e), ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    change (∑ e : Fin 6, ((C0.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n)) = 0
      at hZ_sum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e_min),
        Finset.sum_eq_zero (fun e he => hZ_other0 e (Finset.ne_of_mem_erase he)),
        add_zero, hC0_d] at hZ_sum
    have hd_ge : ((-n : ℤ) : WithTop ℤ) ≤ (A.d e_min).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.d_ne_zero e_min), he_min_ord]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge] at hZ_sum
    have hc_ne : (A.d e_min).coeff (-n) ≠ 0 := by
      rw [← he_min_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr (A.d_ne_zero e_min)
    exact mul_ne_zero hc_ne hc_ne hZ_sum
  have hp_le3 : maskCount pmask ≤ 3 := by
    have h05 : ¬(pmask 0 = true ∧ pmask 5 = true) := fun ⟨h0, h5⟩ =>
      hno_both_poles 0 5 C1 hC1 hpot1
        ⟨by have := of_decide_eq_true h0; omega, by have := of_decide_eq_true h5; omega⟩
    have h14 : ¬(pmask 1 = true ∧ pmask 4 = true) := fun ⟨h1, h4⟩ =>
      hno_both_poles 1 4 C2 hC2 hpot2
        ⟨by have := of_decide_eq_true h1; omega, by have := of_decide_eq_true h4; omega⟩
    have h23 : ¬(pmask 2 = true ∧ pmask 3 = true) := fun ⟨h2, h3⟩ =>
      hno_both_poles 2 3 C3 hC3 hpot3
        ⟨by have := of_decide_eq_true h2; omega, by have := of_decide_eq_true h3; omega⟩
    have hbound : ∀ c : Fin 64,
        ¬(maskOfCode c 0 = true ∧ maskOfCode c 5 = true) →
        ¬(maskOfCode c 1 = true ∧ maskOfCode c 4 = true) →
        ¬(maskOfCode c 2 = true ∧ maskOfCode c 3 = true) →
        maskCount (maskOfCode c) ≤ 3 := by
      decide
    have hmc : maskOfCode (codeOfMask pmask) = pmask := funext (maskOfCode_codeOfMask pmask)
    have hb := hbound (codeOfMask pmask) (by rwa [hmc]) (by rwa [hmc]) (by rwa [hmc])
    rwa [hmc] at hb
  -- Helper transferring complementary potentials and `∑ d` along any `σ : Equiv.Perm (Fin 4)`:
  have hperm_pots : ∀ σ : Equiv.Perm (Fin 4),
      ∃ C_a C_b C_c : ℝ,
        0 < C_a ∧ 0 < C_b ∧ 0 < C_c ∧
        (C_a = A.U0 / 3 ∧ C_b = A.U0 / 3 ∧ C_c = A.U0 / 3 →
          C1 = A.U0 / 3 ∧ C2 = A.U0 / 3 ∧ C3 = A.U0 / 3) ∧
        (C0.perm σ).rM 0 1 + (C0.perm σ).rM 2 3 = HahnSeries.C (C_a : ℂ) ∧
        (C0.perm σ).rM 0 2 + (C0.perm σ).rM 1 3 = HahnSeries.C (C_b : ℂ) ∧
        (C0.perm σ).rM 1 2 + (C0.perm σ).rM 0 3 = HahnSeries.C (C_c : ℂ) := by
    intro σ
    have hpair_cls := edgeOfPair_compl_cls
    have hpot_pair : ∀ (a b c d : Fin 4),
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∃ Cg : ℝ, 0 < Cg ∧ (Cg = C1 ∨ Cg = C2 ∨ Cg = C3) ∧
          C0.rM a b + C0.rM c d = HahnSeries.C (Cg : ℂ) := by
      intro a b c d hab hac had hbc hbd hcd
      have hr_ab : C0.rM a b = A.r (edgeOfPair a b) := by
        dsimp [C0, LaurentPhaseArc.toCovariant]; simp [hab]
      have hr_cd : C0.rM c d = A.r (edgeOfPair c d) := by
        dsimp [C0, LaurentPhaseArc.toCovariant]; simp [hcd]
      rw [hr_ab, hr_cd]
      rcases hpair_cls a b c d hab hac had hbc hbd hcd with
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]; exact ⟨C1, hC1, Or.inl rfl, hpot1⟩
      · rw [h1, h2, add_comm]; exact ⟨C1, hC1, Or.inl rfl, hpot1⟩
      · rw [h1, h2]; exact ⟨C2, hC2, Or.inr (Or.inl rfl), hpot2⟩
      · rw [h1, h2, add_comm]; exact ⟨C2, hC2, Or.inr (Or.inl rfl), hpot2⟩
      · rw [h1, h2]; exact ⟨C3, hC3, Or.inr (Or.inr rfl), hpot3⟩
      · rw [h1, h2, add_comm]; exact ⟨C3, hC3, Or.inr (Or.inr rfl), hpot3⟩
    obtain ⟨C_a, ha, _, hpa⟩ := hpot_pair (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    obtain ⟨C_b, hb, _, hpb⟩ := hpot_pair (σ 0) (σ 2) (σ 1) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    obtain ⟨C_c, hc, _, hpc⟩ := hpot_pair (σ 1) (σ 2) (σ 0) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    refine ⟨C_a, C_b, C_c, ha, hb, hc, fun ⟨h1, h2, h3⟩ => ?_, hpa, hpb, hpc⟩
    -- Use `σ.symm` to express each original pair `(0,1)+(2,3)`, `(0,2)+(1,3)`, `(1,2)+(0,3)` as
    -- one of the 3 permuted pairs `{C_a, C_b, C_c}`!
    have hrev : ∀ (i0 i1 i2 i3 : Fin 4),
        i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        (C0.rM (σ i0) (σ i1) + C0.rM (σ i2) (σ i3) = HahnSeries.C (C_a : ℂ)) ∨
        (C0.rM (σ i0) (σ i1) + C0.rM (σ i2) (σ i3) = HahnSeries.C (C_b : ℂ)) ∨
        (C0.rM (σ i0) (σ i1) + C0.rM (σ i2) (σ i3) = HahnSeries.C (C_c : ℂ)) := by
      intro i0 i1 i2 i3 h01 h02 h03 h12 h13 h23
      have hcomm_e : ∀ u v : Fin 4, (C0.perm σ).rM u v = C0.rM (σ u) (σ v) := fun _ _ => rfl
      have hcase : ∀ i0 i1 i2 i3 : Fin 4,
          i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
          ((edgeOfPair i0 i1 = 0 ∧ edgeOfPair i2 i3 = 5) ∨
           (edgeOfPair i0 i1 = 5 ∧ edgeOfPair i2 i3 = 0)) ∨
          ((edgeOfPair i0 i1 = 1 ∧ edgeOfPair i2 i3 = 4) ∨
           (edgeOfPair i0 i1 = 4 ∧ edgeOfPair i2 i3 = 1)) ∨
          ((edgeOfPair i0 i1 = 2 ∧ edgeOfPair i2 i3 = 3) ∨
           (edgeOfPair i0 i1 = 3 ∧ edgeOfPair i2 i3 = 2)) := hpair_cls
      have he_eq : ∀ u v : Fin 4, u ≠ v →
          C0.rM (σ u) (σ v) =
            C0.rM (σ (sqDistPair (edgeOfPair u v)).1) (σ (sqDistPair (edgeOfPair u v)).2) := by
        intro u v huv
        revert huv
        fin_cases u <;> fin_cases v <;>
          first | (intro h; exact absurd rfl h) |
            (intro _; dsimp [edgeOfPair, sqDistPair, Matrix.cons_val]; first | rfl | exact C0.hr_comm _ _)
      rw [he_eq i0 i1 h01, he_eq i2 i3 h23]
      rcases hcase i0 i1 i2 i3 h01 h02 h03 h12 h13 h23 with
        (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; exact Or.inl hpa
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; rw [add_comm]; exact Or.inl hpa
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; exact Or.inr (Or.inl hpb)
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; rw [add_comm]; exact Or.inr (Or.inl hpb)
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; rw [add_comm]; exact Or.inr (Or.inr hpc)
      · rw [e1, e2]; dsimp [sqDistPair, Matrix.cons_val]; exact Or.inr (Or.inr hpc)
    have hextract : ∀ {X : ℝ},
        C0.rM 0 1 + C0.rM 2 3 = HahnSeries.C (X : ℂ) ∨
        C0.rM 0 2 + C0.rM 1 3 = HahnSeries.C (X : ℂ) ∨
        C0.rM 1 2 + C0.rM 0 3 = HahnSeries.C (X : ℂ) → True := fun _ => trivial
    have hC_val : ∀ (u0 u1 u2 u3 : Fin 4) (X : ℝ),
        u0 ≠ u1 → u0 ≠ u2 → u0 ≠ u3 → u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        C0.rM u0 u1 + C0.rM u2 u3 = HahnSeries.C (X : ℂ) →
        X = A.U0 / 3 := by
      intro u0 u1 u2 u3 X g01 g02 g03 g12 g13 g23 hX
      have hr := hrev (σ.symm u0) (σ.symm u1) (σ.symm u2) (σ.symm u3)
        (σ.symm.injective.ne g01) (σ.symm.injective.ne g02) (σ.symm.injective.ne g03)
        (σ.symm.injective.ne g12) (σ.symm.injective.ne g13) (σ.symm.injective.ne g23)
      simp only [σ.apply_symm_apply, hX] at hr
      have hinj_C : ∀ {x y : ℝ}, (HahnSeries.C (x : ℂ) : LaurentSeries ℂ) = HahnSeries.C (y : ℂ) →
          x = y := fun h => by
        have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) h
        simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc0
        exact Complex.ofReal_injective hc0
      rcases hr with ha' | hb' | hc'
      · exact (hinj_C ha').trans h1
      · exact (hinj_C hb').trans h2
      · exact (hinj_C hc').trans h3
    exact ⟨hC_val 0 1 2 3 C1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by simpa [C0, LaurentPhaseArc.toCovariant, edgeOfPair] using hpot1),
      hC_val 0 2 1 3 C2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by simpa [C0, LaurentPhaseArc.toCovariant, edgeOfPair] using hpot2),
      hC_val 1 2 0 3 C3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by rw [add_comm]; simpa [C0, LaurentPhaseArc.toCovariant, edgeOfPair] using hpot3)⟩
  have hsum_d_perm : ∀ σ : Equiv.Perm (Fin 4),
      (∑ e : Fin 6, (C0.perm σ).dM (sqDistPair e).1 (sqDistPair e).2) = ∑ e : Fin 6, A.d e := by
    intro σ
    rw [← Finset.sum_congr rfl (fun e _ => hC0_d e)]
    apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries ℂ) ≠ 0)
    have hdbl : ∀ B : CovariantCircularArc ℂ,
        2 * (∑ e : Fin 6, B.dM (sqDistPair e).1 (sqDistPair e).2) =
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, B.dM i j := by
      intro B
      rw [Fin.sum_univ_six]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, B.hd_diag]
      dsimp [sqDistPair, Matrix.cons_val]
      rw [B.hd_comm 1 0, B.hd_comm 2 0, B.hd_comm 3 0,
          B.hd_comm 2 1, B.hd_comm 3 1, B.hd_comm 3 2]
      ring
    rw [hdbl (C0.perm σ), hdbl C0]
    dsimp [CovariantCircularArc.perm]
    rw [← Equiv.sum_comp σ (fun i => ∑ j ∈ Finset.univ.erase i, C0.dM i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_bij (fun j _ => σ j)
      (fun j hj => Finset.mem_erase.mpr
        ⟨σ.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩)
      (fun j1 _ j2 _ h => σ.injective h)
      (fun j' hj' => ⟨σ.symm j', Finset.mem_erase.mpr
        ⟨fun h => (Finset.ne_of_mem_erase hj') (by rw [← h, σ.apply_symm_apply]),
         Finset.mem_univ _⟩, σ.apply_symm_apply j'⟩)
      (fun _ _ => rfl)
  -- Produce a permutation `σ` putting `C0.perm σ` in canonical star position `{(0,3), (1,3), (2,3)}`:
  have hex_star : ∃ (σ : Equiv.Perm (Fin 4)) (m : ℤ),
      1 ≤ m ∧ m ≤ n ∧
      ((C0.perm σ).dM 0 3).order = -n ∧
      ((C0.perm σ).dM 1 3).order = -n ∧
      ((C0.perm σ).dM 2 3).order = -m ∧
      ((C0.perm σ).dM 0 1).order = 0 ∧
      ((C0.perm σ).dM 0 2).order = 0 ∧
      ((C0.perm σ).dM 1 2).order = 0 := by
    have hp_23 : maskCount pmask = 2 ∨ maskCount pmask = 3 := by omega
    rcases hp_23 with hp2 | hp3
    · obtain ⟨σ0, hσ_adj | hσ_compl⟩ := exists_perm_of_maskCount_eq_two hp2
      · -- `σ0` puts the 2 maximal poles at `{0, 1} = {(0, 1), (0, 2)}`; compose with `τ` sending
        -- `(0, 1, 2, 3) ↦ (3, 0, 1, 2)`? Or `(0 ↦ 1, 1 ↦ 0, 2 ↦ 2, 3 ↦ 3)`?
        -- Wait: we want `0 ↦ 3`, `1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2`? Let `τ := swap 0 3 * swap 0 1 * swap 1 2`:
        -- Easier: `τ = (Equiv.swap 0 3).trans (Equiv.swap 0 2)`:
        -- `τ 0 = 3`, `τ 1 = 1`, `τ 2 = 0`, `τ 3 = 2`!
        -- Wait: we want `σ 0 = σ0 1`, `σ 1 = σ0 2`, `σ 2 = σ0 3`, `σ 3 = σ0 0`!
        let τ : Equiv.Perm (Fin 4) :=
          ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 2 3)
        -- Check `τ`: `3 ↦ 2 ↦ 1 ↦ 0` (`τ 3 = 0`), `0 ↦ 1` (`τ 0 = 1`), `1 ↦ 0`?
        -- Wait: `((s01.trans s12).trans s23) x = s23 (s12 (s01 x))`:
        -- `x = 0`: `s01 0 = 1`, `s12 1 = 2`, `s23 2 = 3` (`τ 0 = 3`) — wait, we want `τ 3 = 0`!
        let τ' : Equiv.Perm (Fin 4) := τ.symm
        let σ := τ'.trans σ0
        have hτ'_val : τ' 0 = 1 ∧ τ' 1 = 2 ∧ τ' 2 = 3 ∧ τ' 3 = 0 := by decide
        have hiff : ∀ a b : Fin 4, a ≠ b →
            (((C0.perm σ).dM a b).order = -n ↔ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
              (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) := by
          intro a b hab
          have he0 := hσ_adj 0; have he1 := hσ_adj 1; have he2 := hσ_adj 2
          have he3 := hσ_adj 3; have he4 := hσ_adj 4; have he5 := hσ_adj 5
          dsimp [permEdgeMask, pmask, sqDistPair, Matrix.cons_val] at he0 he1 he2 he3 he4 he5
          have ho01 : (A.d (edgeOfPair (σ0 0) (σ0 1))).order = -n := of_decide_eq_true he0
          have ho02 : (A.d (edgeOfPair (σ0 0) (σ0 2))).order = -n := of_decide_eq_true he1
          have ho03 : (A.d (edgeOfPair (σ0 0) (σ0 3))).order ≠ -n := of_decide_eq_false he2
          have ho12 : (A.d (edgeOfPair (σ0 1) (σ0 2))).order ≠ -n := of_decide_eq_false he3
          have ho13 : (A.d (edgeOfPair (σ0 1) (σ0 3))).order ≠ -n := of_decide_eq_false he4
          have ho23 : (A.d (edgeOfPair (σ0 2) (σ0 3))).order ≠ -n := of_decide_eq_false he5
          have hsym : ∀ u v : Fin 4, edgeOfPair u v = edgeOfPair v u := by
            intro u v; fin_cases u <;> fin_cases v <;> rfl
          change (C0.dM (σ0 (τ' a)) (σ0 (τ' b))).order = -n ↔ _
          revert hab
          fin_cases a <;> fin_cases b <;>
            first | (intro h; exact absurd rfl h) |
              (intro _;
               rw [← C0.dM_sqDistPair_edgeOfPair (σ0.injective.ne (τ'.injective.ne (by decide))),
                   hC0_d];
               dsimp only [fin4_mk0', fin4_mk1', fin4_mk2', fin4_mk3'];
               simp only [hτ'_val.1, hτ'_val.2.1, hτ'_val.2.2.1, hτ'_val.2.2.2];
               (try rw [hsym (σ0 1) (σ0 0)]); (try rw [hsym (σ0 2) (σ0 0)]);
               (try rw [hsym (σ0 3) (σ0 0)]); (try rw [hsym (σ0 2) (σ0 1)]);
               (try rw [hsym (σ0 3) (σ0 1)]); (try rw [hsym (σ0 3) (σ0 2)]);
               simp only [ho01, ho02, ho03, ho12, ho13, ho23];
               decide)
        have hp03_σ : ((C0.perm σ).dM 0 3).order = -n :=
          (hiff 0 3 (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)
        have hp13_σ : ((C0.perm σ).dM 1 3).order = -n :=
          (hiff 1 3 (by decide)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hgt_01 : -n < ((C0.perm σ).dM 0 1).order :=
          lt_of_le_of_ne (hmin_C0 _ _ (σ.injective.ne (by decide)))
            (fun h => absurd ((hiff 0 1 (by decide)).mp h.symm) (by decide))
        have hgt_02 : -n < ((C0.perm σ).dM 0 2).order :=
          lt_of_le_of_ne (hmin_C0 _ _ (σ.injective.ne (by decide)))
            (fun h => absurd ((hiff 0 2 (by decide)).mp h.symm) (by decide))
        have hgt_12 : -n < ((C0.perm σ).dM 1 2).order :=
          lt_of_le_of_ne (hmin_C0 _ _ (σ.injective.ne (by decide)))
            (fun h => absurd ((hiff 1 2 (by decide)).mp h.symm) (by decide))
        have hgt_23 : -n < ((C0.perm σ).dM 2 3).order :=
          lt_of_le_of_ne (hmin_C0 _ _ (σ.injective.ne (by decide)))
            (fun h => absurd ((hiff 2 3 (by decide)).mp h.symm) (by decide))
        -- By `exclude_two_adj_poles_with_finite_third`, `(2, 3)` CANNOT have order `0`!
        have hp23_neg : ((C0.perm σ).dM 2 3).order < 0 := by
          have hle0 : ((C0.perm σ).dM 2 3).order ≤ 0 := hmax_C0 _ _ (σ.injective.ne (by decide))
          by_contra hge0
          have heq0 : ((C0.perm σ).dM 2 3).order = 0 := by omega
          exact (C0.perm σ).exclude_two_adj_poles_with_finite_third hn
            (fun a b hab => hmin_C0 _ _ (σ.injective.ne hab))
            (fun a b hab => hmax_C0 _ _ (σ.injective.ne hab))
            hp03_σ hp13_σ hgt_01 hgt_02 hgt_12 heq0
        let m : ℤ := -((C0.perm σ).dM 2 3).order
        obtain ⟨C_a, C_b, C_c, ha, hb, hc, _, hpa, hpb, hpc⟩ := hperm_pots σ
        -- Complement of a polar edge has order `0`!
        have hcomp_ord0 : ∀ (a1 a2 b1 b2 : Fin 4) (Cj : ℝ),
            a1 ≠ a2 → b1 ≠ b2 → 0 < Cj →
            (C0.perm σ).rM a1 a2 + (C0.perm σ).rM b1 b2 = HahnSeries.C (Cj : ℂ) →
            ((C0.perm σ).dM b1 b2).order < 0 →
            ((C0.perm σ).dM a1 a2).order = 0 := by
          intro a1 a2 b1 b2 Cj ha_ne hb_ne hCj hpot hdb_neg
          have hle : ((C0.perm σ).dM a1 a2).order ≤ 0 := hmax_C0 _ _ (σ.injective.ne ha_ne)
          by_contra hne0
          have hda_neg : ((C0.perm σ).dM a1 a2).order < 0 := by omega
          have hra0 : ((C0.perm σ).rM a1 a2).coeff 0 = 0 := by
            have ho : 1 ≤ ((C0.perm σ).rM a1 a2).order := by
              rw [((C0.perm σ).order_rM ha_ne).1]; omega
            have hge : ((1 : ℤ) : WithTop ℤ) ≤ ((C0.perm σ).rM a1 a2).orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ).rM_ne_zero ha_ne),
                  WithTop.coe_le_coe]; exact ho
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
          have hrb0 : ((C0.perm σ).rM b1 b2).coeff 0 = 0 := by
            have ho : 1 ≤ ((C0.perm σ).rM b1 b2).order := by
              rw [((C0.perm σ).order_rM hb_ne).1]; omega
            have hge : ((1 : ℤ) : WithTop ℤ) ≤ ((C0.perm σ).rM b1 b2).orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ).rM_ne_zero hb_ne),
                  WithTop.coe_le_coe]; exact ho
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
          have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot
          rw [HahnSeries.coeff_add, hra0, hrb0, add_zero, HahnSeries.C_apply,
              HahnSeries.coeff_single_same] at hc0
          exact (Complex.ofReal_ne_zero.mpr hCj.ne') hc0.symm
        exact ⟨σ, m, by dsimp [m]; omega, by dsimp [m]; omega, hp03_σ, hp13_σ,
          by dsimp [m]; omega,
          hcomp_ord0 0 1 2 3 C_a (by decide) (by decide) ha hpa hp23_neg,
          hcomp_ord0 0 2 1 3 C_b (by decide) (by decide) hb hpb (by omega),
          hcomp_ord0 1 2 0 3 C_c (by decide) (by decide) hc hpc (by omega)⟩
      · -- Complementary 2 maximal poles `{0, 5}`: impossible because `hpot_a` forbids both polar!
        exfalso
        obtain ⟨C_a, _, _, ha, _, _, _, hpa, _, _⟩ := hperm_pots σ0
        have he0 := hσ_compl 0; have he5 := hσ_compl 5
        dsimp [permEdgeMask, pmask, sqDistPair, Matrix.cons_val] at he0 he5
        have hp01 : ((C0.perm σ0).dM 0 1).order = -n := by
          change (C0.dM (σ0 0) (σ0 1)).order = -n
          rw [← C0.dM_sqDistPair_edgeOfPair (σ0.injective.ne (by decide)), hC0_d]
          exact of_decide_eq_true he0
        have hp23 : ((C0.perm σ0).dM 2 3).order = -n := by
          change (C0.dM (σ0 2) (σ0 3)).order = -n
          rw [← C0.dM_sqDistPair_edgeOfPair (σ0.injective.ne (by decide)), hC0_d]
          exact of_decide_eq_true he5
        have hr01_0 : ((C0.perm σ0).rM 0 1).coeff 0 = 0 := by
          have ho : ((C0.perm σ0).rM 0 1).order = n := by
            rw [((C0.perm σ0).order_rM (by decide)).1, hp01, neg_neg]
          have hge : ((n : ℤ) : WithTop ℤ) ≤ ((C0.perm σ0).rM 0 1).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ0).rM_ne_zero (by decide)), ho]
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hge)
        have hr23_0 : ((C0.perm σ0).rM 2 3).coeff 0 = 0 := by
          have ho : ((C0.perm σ0).rM 2 3).order = n := by
            rw [((C0.perm σ0).order_rM (by decide)).1, hp23, neg_neg]
          have hge : ((n : ℤ) : WithTop ℤ) ≤ ((C0.perm σ0).rM 2 3).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ0).rM_ne_zero (by decide)), ho]
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hge)
        have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpa
        rw [HahnSeries.coeff_add, hr01_0, hr23_0, add_zero, HahnSeries.C_apply,
            HahnSeries.coeff_single_same] at hc0
        exact (Complex.ofReal_ne_zero.mpr ha.ne') hc0.symm
    · -- `maskCount pmask = 3`: must be star `{2, 4, 5}`!
      obtain ⟨σ, hσ_tri | hσ_path | hσ_star⟩ := exists_perm_of_maskCount_eq_three hp3
      · -- Triangle `{0, 1, 3}` impossible by `three_max_poles_not_triangle_or_path`!
        exfalso
        let CS := C0.perm σ
        have hCS_mask : ∀ e : Fin 6,
            decide ((CS.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) =
              decide (e = 0 ∨ e = 1 ∨ e = 3) := by
          intro e
          rw [C0.perm_order_mask_eq σ (-n) e]
          have hm_eq : (fun e' => decide ((C0.dM (sqDistPair e').1 (sqDistPair e').2).order = -n)) =
              pmask := funext fun e' => by rw [hC0_d]
          rw [hm_eq]; exact hσ_tri e
        have hp0 : (CS.dM 0 1).order = -n := of_decide_eq_true ((hCS_mask 0).trans rfl)
        obtain ⟨hPR, hMR⟩ := CS.reorient_orderTop_ge_neg_maxPole (by decide : (0 : Fin 4) ≠ 1) hn
          (fun a b hab => hmin_C0 _ _ (σ.injective.ne hab)) hp0
        obtain ⟨_, _, _, _, hZ_sum, hZ_gram⟩ :=
          (CS.reorient (by decide : (0 : Fin 4) ≠ 1)).leading_pole_invariants hn hPR hMR
        have hZ_nz : ∀ e : Fin 6,
            ((CS.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n) ≠ 0 ↔
              (e = 0 ∨ e = 1 ∨ e = 3) := by
          intro e
          constructor
          · intro hne_z
            by_contra hnot
            have hf : decide ((CS.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) = false := by
              rw [hCS_mask e]; exact decide_eq_false hnot
            have hgt : -n < (CS.dM (sqDistPair e).1 (sqDistPair e).2).order :=
              lt_of_le_of_ne (hmin_C0 _ _ (σ.injective.ne (sqDistPair_fst_ne_snd e)))
                (Ne.symm (of_decide_eq_false hf))
            refine hne_z (HahnSeries.coeff_eq_zero_of_lt_orderTop ?_)
            rw [sq, HahnSeries.orderTop_mul,
                ← HahnSeries.order_eq_orderTop_of_ne_zero (CS.dM_ne_zero (sqDistPair_fst_ne_snd e)),
                ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (by omega)
          · intro hmem
            have ho : (CS.dM (sqDistPair e).1 (sqDistPair e).2).order = -n :=
              of_decide_eq_true ((hCS_mask e).trans (decide_eq_true hmem))
            have hd_ge : ((-n : ℤ) : WithTop ℤ) ≤
                (CS.dM (sqDistPair e).1 (sqDistPair e).2).orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero
                    (CS.dM_ne_zero (sqDistPair_fst_ne_snd e)), ho]
            rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge]
            have hc_ne : (CS.dM (sqDistPair e).1 (sqDistPair e).2).coeff (-n) ≠ 0 := by
              rw [← ho]; exact HahnSeries.coeff_order_eq_zero.not.mpr
                (CS.dM_ne_zero (sqDistPair_fst_ne_snd e))
            exact mul_ne_zero hc_ne hc_ne
        exact (CovariantCircularArc.three_max_poles_not_triangle_or_path hZ_sum hZ_gram).1
          ⟨(hZ_nz 0).mpr (by decide), (hZ_nz 1).mpr (by decide), (hZ_nz 3).mpr (by decide),
           Classical.not_not.mp ((hZ_nz 2).not.mpr (by decide)),
           Classical.not_not.mp ((hZ_nz 4).not.mpr (by decide)),
           Classical.not_not.mp ((hZ_nz 5).not.mpr (by decide))⟩
      · -- Path `{1, 2, 4}` impossible by `three_max_poles_not_triangle_or_path` (or complementary `{1, 4}`)!
        exfalso
        obtain ⟨_, C_b, _, _, hb, _, _, _, hpb, _⟩ := hperm_pots σ
        have he1 := hσ_path 1; have he4 := hσ_path 4
        dsimp [permEdgeMask, pmask, sqDistPair, Matrix.cons_val] at he1 he4
        have hp02 : ((C0.perm σ).dM 0 2).order = -n := by
          change (C0.dM (σ 0) (σ 2)).order = -n
          rw [← C0.dM_sqDistPair_edgeOfPair (σ.injective.ne (by decide)), hC0_d]
          exact of_decide_eq_true he1
        have hp13 : ((C0.perm σ).dM 1 3).order = -n := by
          change (C0.dM (σ 1) (σ 3)).order = -n
          rw [← C0.dM_sqDistPair_edgeOfPair (σ.injective.ne (by decide)), hC0_d]
          exact of_decide_eq_true he4
        have hr02_0 : ((C0.perm σ).rM 0 2).coeff 0 = 0 := by
          have ho : ((C0.perm σ).rM 0 2).order = n := by
            rw [((C0.perm σ).order_rM (by decide)).1, hp02, neg_neg]
          have hge : ((n : ℤ) : WithTop ℤ) ≤ ((C0.perm σ).rM 0 2).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ).rM_ne_zero (by decide)), ho]
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hge)
        have hr13_0 : ((C0.perm σ).rM 1 3).coeff 0 = 0 := by
          have ho : ((C0.perm σ).rM 1 3).order = n := by
            rw [((C0.perm σ).order_rM (by decide)).1, hp13, neg_neg]
          have hge : ((n : ℤ) : WithTop ℤ) ≤ ((C0.perm σ).rM 1 3).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((C0.perm σ).rM_ne_zero (by decide)), ho]
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < n)).trans_le hge)
        have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpb
        rw [HahnSeries.coeff_add, hr02_0, hr13_0, add_zero, HahnSeries.C_apply,
            HahnSeries.coeff_single_same] at hc0
        exact (Complex.ofReal_ne_zero.mpr hb.ne') hc0.symm
      · -- Star `{2, 4, 5}` (`(0, 3), (1, 3), (2, 3)` all of order `-n`)!
        let CS := C0.perm σ
        have hCS_mask : ∀ e : Fin 6,
            decide ((CS.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) =
              decide (e = 2 ∨ e = 4 ∨ e = 5) := by
          intro e
          rw [C0.perm_order_mask_eq σ (-n) e]
          have hm_eq : (fun e' => decide ((C0.dM (sqDistPair e').1 (sqDistPair e').2).order = -n)) =
              pmask := funext fun e' => by rw [hC0_d]
          rw [hm_eq]; exact hσ_star e
        have hp2 : (CS.dM 0 3).order = -n := of_decide_eq_true ((hCS_mask 2).trans rfl)
        have hp4 : (CS.dM 1 3).order = -n := of_decide_eq_true ((hCS_mask 4).trans rfl)
        have hp5 : (CS.dM 2 3).order = -n := of_decide_eq_true ((hCS_mask 5).trans rfl)
        obtain ⟨C_a, C_b, C_c, ha, hb, hc, _, hpa, hpb, hpc⟩ := hperm_pots σ
        have hcomp0 : ∀ (a1 a2 b1 b2 : Fin 4) (Cj : ℝ),
            a1 ≠ a2 → b1 ≠ b2 → 0 < Cj →
            CS.rM a1 a2 + CS.rM b1 b2 = HahnSeries.C (Cj : ℂ) →
            (CS.dM b1 b2).order = -n →
            (CS.dM a1 a2).order = 0 := by
          intro a1 a2 b1 b2 Cj ha_ne hb_ne hCj hpot hdb
          have hle : (CS.dM a1 a2).order ≤ 0 := hmax_C0 _ _ (σ.injective.ne ha_ne)
          by_contra hne0
          have hda_neg : (CS.dM a1 a2).order < 0 := by omega
          have hra0 : (CS.rM a1 a2).coeff 0 = 0 := by
            have ho : 1 ≤ (CS.rM a1 a2).order := by rw [(CS.order_rM ha_ne).1]; omega
            have hge : ((1 : ℤ) : WithTop ℤ) ≤ (CS.rM a1 a2).orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero (CS.rM_ne_zero ha_ne),
                  WithTop.coe_le_coe]; exact ho
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
          have hrb0 : (CS.rM b1 b2).coeff 0 = 0 := by
            have ho : 1 ≤ (CS.rM b1 b2).order := by rw [(CS.order_rM hb_ne).1]; omega
            have hge : ((1 : ℤ) : WithTop ℤ) ≤ (CS.rM b1 b2).orderTop := by
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero (CS.rM_ne_zero hb_ne),
                  WithTop.coe_le_coe]; exact ho
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hge)
          have hc0 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) hpot
          rw [HahnSeries.coeff_add, hra0, hrb0, add_zero, HahnSeries.C_apply,
              HahnSeries.coeff_single_same] at hc0
          exact (Complex.ofReal_ne_zero.mpr hCj.ne') hc0.symm
        exact ⟨σ, n, hn, le_rfl, hp2, hp4, hp5,
          hcomp0 0 1 2 3 C_a (by decide) (by decide) ha hpa hp5,
          hcomp0 0 2 1 3 C_b (by decide) (by decide) hb hpb hp4,
          hcomp0 1 2 0 3 C_c (by decide) (by decide) hc hpc hp2⟩
  obtain ⟨σ, m, hm1, hmn, hp03_σ, hp13_σ, hp23_σ, hf01_σ, hf02_σ, hf12_σ⟩ := hex_star
  obtain ⟨C_a, C_b, C_c, ha, hb, hc, hC_back, hpa, hpb, hpc⟩ := hperm_pots σ
  obtain ⟨rfl, hCab_eq, hsum_nn⟩ :=
    (C0.perm σ).canonical_star_equal_potentials_and_principal_sum
      hn hm1 hmn ha hb hc hpa hpb hpc hp03_σ hp13_σ hp23_σ hf01_σ hf02_σ hf12_σ
  rw [hsum_d_perm σ] at hsum_nn
  have hC123 : C1 = A.U0 / 3 ∧ C2 = A.U0 / 3 ∧ C3 = A.U0 / 3 := hC_back hCab_eq
  refine ⟨hC123, ?_, hsum_nn⟩
  -- Prove `(A.d 0 + A.d 5).orderTop < 0`: one of `{0, 5}` is one of the 3 star poles `(σ 0, σ 3), (σ 1, σ 3), (σ 2, σ 3)`!
  have h05_has_pole : (A.d 0).order = -n ∨ (A.d 5).order = -n := by
    have hhit := edgeOfPair_star_hits_05
    have hord_e : ∀ a b : Fin 4, a ≠ b →
        ((C0.perm σ).dM a b).order = (A.d (edgeOfPair (σ a) (σ b))).order := by
      intro a b hab
      change (C0.dM (σ a) (σ b)).order = _
      rw [← C0.dM_sqDistPair_edgeOfPair (σ.injective.ne hab), hC0_d]
    rw [hord_e 0 3 (by decide)] at hp03_σ
    rw [hord_e 1 3 (by decide)] at hp13_σ
    rw [hord_e 2 3 (by decide)] at hp23_σ
    rcases hhit (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) with
      (he | he) | (he | he) | (he | he)
    · rw [he] at hp03_σ; exact Or.inl hp03_σ
    · rw [he] at hp03_σ; exact Or.inr hp03_σ
    · rw [he] at hp13_σ; exact Or.inl hp13_σ
    · rw [he] at hp13_σ; exact Or.inr hp13_σ
    · rw [he] at hp23_σ; exact Or.inl hp23_σ
    · rw [he] at hp23_σ; exact Or.inr hp23_σ
  rcases h05_has_pole with hd0_m | hd5_m
  · have hd5_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (A.d 5).orderTop := by
      have h5_not_neg : ¬((A.d 5).order < 0) := fun h5n =>
        hno_both_poles 0 5 C1 hC1 hpot1 ⟨by omega, h5n⟩
      have h5_0 : (A.d 5).order = 0 := by have := hd_le0 5; omega
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.d_ne_zero 5), h5_0]
    have hc_m : (A.d 0 + A.d 5).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -n < 0)).trans_le hd5_ge0), add_zero]
      rw [← hd0_m]; exact HahnSeries.coeff_order_eq_zero.not.mpr (A.d_ne_zero 0)
    have hne : A.d 0 + A.d 5 ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc_m
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne]
    exact WithTop.coe_lt_coe.mpr
      (lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hc_m) (by omega : -n < 0))
  · have hd0_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (A.d 0).orderTop := by
      have h0_not_neg : ¬((A.d 0).order < 0) := fun h0n =>
        hno_both_poles 0 5 C1 hC1 hpot1 ⟨h0n, by omega⟩
      have h0_0 : (A.d 0).order = 0 := by have := hd_le0 0; omega
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.d_ne_zero 0), h0_0]
    have hc_m : (A.d 0 + A.d 5).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -n < 0)).trans_le hd0_ge0), zero_add]
      rw [← hd5_m]; exact HahnSeries.coeff_order_eq_zero.not.mpr (A.d_ne_zero 5)
    have hne : A.d 0 + A.d 5 ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc_m
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne]
    exact WithTop.coe_lt_coe.mpr
      (lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hc_m) (by omega : -n < 0))

end Saari.EqualMass
