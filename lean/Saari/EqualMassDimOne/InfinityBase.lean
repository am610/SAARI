import Saari.EqualMassDimOne.Laurent

/-!
# Equal-Mass (`d ∈ {1, 2}`): Formal Laurent Covariant Operators, `S₄ × ℤ/2` Circular Frame Symmetries, Star-Pole Theorem, & Sundman Angular Bound (`0 sorry`)

Shared formal-Laurent foundation for Section 8 (`saari_equal_mass.tex:4688–5409`) over any
`[Field κ] [CharZero κ] [Algebra ℂ κ]` (instantiated with `κ = ℂ` in `d = 1` and reusable with
`κ = AlgebraicClosure κ_D` on transverse height-1 divisors in `d = 2`):
1. **Laurent Valuation & Covariant Circular Operators (`Dp`, `Dm`, `Dt`, `0 sorry`):**
   - `coeff_mul_at_sum_orderTop`, `derivLaurent_single`,
   - Regime 1 (`α.order ≤ -2`): exact dominant pole order & leading coefficient of `Dp (Dp f)` and
     `Dm (Dm f)`,
   - Regime 2 (`-1 ≤ α.orderTop`): exact unconditional leading-order multiplier
     `T_inv ^ 2 * ((m : κ) ± c_α) * (((m + k - 1 : ℤ) : κ) ± c_α) * f.coeff m` for all
     `m ≤ f.orderTop`,
   - Integer-residue inertial Laurent gauge `exists_inertial_gauge_of_int_residue`
     (`E_P = z^r exp(∫ α_reg)`, `E_M = z^{-r} exp(-∫ α_reg)`, `E_P * E_M = 1`),
   - 2-step `Dt`-integration expansion `C w₀ + C v * τ + O(z^{2λ + N})` when `k = τ_inv.order < 1`
     (`λ = 1 - k ≥ 1`).
2. **`CovariantCircularArc κ` & `S₄ × ℤ/2` + Edge-Reorientation Symmetries (`0 sorry`):**
   - `LaurentPhaseArc.toCovariant`, `perm`, `conjSwap`, `reorient`, `hAng_rel`, `hSundman`,
     `planarGramCleared_eq_zero`, and kernel-verified `K₄` edge-mask canonicalization up to
     `Equiv.Perm (Fin 4)` (`2`, `3`, and `4` edges).
3. **Shape-Infinity Leading Frame, Star-Pole Theorem (Section 8.1), & Sundman Angular Bound (`0 sorry`):**
   - Reorienting along any maximal-pole edge `(i₀, i₃)` (`(dM i₀ i₃).order = -n < 0`, `n ≥ 1`) gives
     `((-n : ℤ) : WithTop ℤ) ≤ (qP k).orderTop` and `((-n : ℤ) : WithTop ℤ) ≤ (qM k).orderTop` for
     all `k : Fin 4`,
   - Section 8.1 (`three_max_poles_not_triangle`, `three_max_poles_not_path`): 3 maximal poles
     must form a star,
   - Potential pole cancellation (`≥ 2` maximal-zero edges with `∑ a_e⁻¹ = 0`),
   - `sundman_angular_bound_of_weak_coord` (`τ_inv.order ≤ n` and `-1 ≤ (i_ω * τ_inv⁻¹).orderTop`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Laurent Valuation Helpers, Covariant Operators `Dp` / `Dm`, & Inertial Gauge (`0 sorry`) -/

lemma orderTop_neg_eq {κ : Type*} [Field κ] (f : LaurentSeries κ) :
    (-f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (neg_ne_zero.mpr hf),
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf, HahnSeries.order_neg]

lemma orderTop_sub_ge {κ : Type*} [Field κ] {f g : LaurentSeries κ} {m : ℤ}
    (hf : (m : WithTop ℤ) ≤ f.orderTop) (hg : (m : WithTop ℤ) ≤ g.orderTop) :
    (m : WithTop ℤ) ≤ (f - g).orderTop := by
  rw [sub_eq_add_neg]
  have hng : (m : WithTop ℤ) ≤ (-g).orderTop := by rwa [orderTop_neg_eq]
  exact le_trans (le_min hf hng) HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_add_ge {κ : Type*} [Field κ] {f g : LaurentSeries κ} {m : ℤ}
    (hf : (m : WithTop ℤ) ≤ f.orderTop) (hg : (m : WithTop ℤ) ≤ g.orderTop) :
    (m : WithTop ℤ) ≤ (f + g).orderTop :=
  le_trans (le_min hf hg) HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sum_ge {κ : Type*} [Field κ] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries κ) (m : ℤ)
    (hf : ∀ i ∈ s, (m : WithTop ℤ) ≤ (f i).orderTop) :
    (m : WithTop ℤ) ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderTop_add_ge (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma orderTop_mul_ge {κ : Type*} [Field κ] {f g : LaurentSeries κ} {a b : ℤ}
    (hf : (a : WithTop ℤ) ≤ f.orderTop) (hg : (b : WithTop ℤ) ≤ g.orderTop) :
    ((a + b : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hf hg

lemma succ_le_orderTop_of_coeff_eq_zero {κ : Type*} [Field κ]
    {f : LaurentSeries κ} {m : ℤ}
    (hf : (m : WithTop ℤ) ≤ f.orderTop) (hc : f.coeff m = 0) :
    ((m + 1 : ℤ) : WithTop ℤ) ≤ f.orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hf ⊢
  intro k hk
  by_cases hkm : k = m
  · subst hkm; exact hc
  · exact hf k (by omega)

lemma order_eq_iff_orderTop_and_coeff {κ : Type*} [Field κ]
    {f : LaurentSeries κ} {m : ℤ} :
    (f ≠ 0 ∧ f.order = m) ↔ ((m : WithTop ℤ) ≤ f.orderTop ∧ f.coeff m ≠ 0) := by
  constructor
  · rintro ⟨hf, rfl⟩
    refine ⟨?_, HahnSeries.coeff_order_eq_zero.not.mpr hf⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  · rintro ⟨hm, hc⟩
    have hf : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
    refine ⟨hf, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe] at hm
    exact hm

/-- Master leading-order Cauchy product formula in `LaurentSeries κ` (`0 sorry`):
whenever `a ≤ f.orderTop` and `b ≤ g.orderTop`, `(a + b) ≤ (f * g).orderTop` and
`(f * g).coeff (a + b) = f.coeff a * g.coeff b`. -/
theorem coeff_mul_at_sum_orderTop {κ : Type*} [Field κ]
    {f g : LaurentSeries κ} {a b : ℤ}
    (hf : (a : WithTop ℤ) ≤ f.orderTop) (hg : (b : WithTop ℤ) ≤ g.orderTop) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  by_cases hfa : f.coeff a = 0
  · have hf1 := succ_le_orderTop_of_coeff_eq_zero hf hfa
    have hfg1 := orderTop_mul_ge hf1 hg
    have hlt : (((a + b : ℤ) : WithTop ℤ)) < (((a + 1 + b : ℤ) : WithTop ℤ)) :=
      WithTop.coe_lt_coe.mpr (by omega)
    rw [hfa, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le hfg1)
  · by_cases hgb : g.coeff b = 0
    · have hg1 := succ_le_orderTop_of_coeff_eq_zero hg hgb
      have hfg1 := orderTop_mul_ge hf hg1
      have hlt : (((a + b : ℤ) : WithTop ℤ)) < (((a + (b + 1) : ℤ) : WithTop ℤ)) :=
        WithTop.coe_lt_coe.mpr (by omega)
      rw [hgb, mul_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le hfg1)
    · obtain ⟨_, hfo⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hf, hfa⟩
      obtain ⟨_, hgo⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hg, hgb⟩
      rw [← hfo, ← hgo, HahnSeries.coeff_mul_order_add_order,
          HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]

lemma order_inv_laurent {κ : Type*} [Field κ] {f : LaurentSeries κ} (hf : f ≠ 0) :
    (f⁻¹).order = -f.order ∧ (f⁻¹).coeff (-f.order) = (f.coeff f.order)⁻¹ := by
  have hinv_ne : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hprod : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
  have ho := congrArg HahnSeries.orderTop hprod
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne] at ho
  have hsum : f.order + (f⁻¹).order = 0 := by exact_mod_cast ho
  have hord : (f⁻¹).order = -f.order := by omega
  refine ⟨hord, ?_⟩
  have hfo : ((f.order : ℤ) : WithTop ℤ) ≤ f.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  have hio : ((-f.order : ℤ) : WithTop ℤ) ≤ (f⁻¹).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne, hord]
  have hc := coeff_mul_at_sum_orderTop hfo hio
  rw [add_neg_cancel, hprod] at hc
  have h1 : (1 : LaurentSeries κ).coeff 0 = 1 := by
    change (HahnSeries.single (0 : ℤ) (1 : κ)).coeff 0 = 1
    exact HahnSeries.coeff_single_same 0 1
  rw [h1] at hc
  have hfc_ne : f.coeff f.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
  exact eq_inv_of_mul_eq_one_right hc.symm

lemma derivLaurent_single {κ : Type*} [Field κ] [CharZero κ] (r : ℤ) (c : κ) :
    derivLaurent (HahnSeries.single r c) =
      HahnSeries.single (r - 1) ((r : κ) * c) := by
  ext m
  rw [coeff_derivLaurent]
  by_cases hm : m + 1 = r
  · have hmr : m = r - 1 := by omega
    rw [hm, hmr, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
  · have hmr : m ≠ r - 1 := by omega
    rw [HahnSeries.coeff_single_of_ne hm, HahnSeries.coeff_single_of_ne hmr, mul_zero]

/-- Covariant derivative operator `covDeriv τ_inv i_ω f = τ_inv * derivLaurent f + i_ω * f`
(covers both `Dp = covDeriv τ_inv i_ω` and `Dm = covDeriv τ_inv (-i_ω)`). -/
noncomputable def covDeriv {κ : Type*} [Field κ] [CharZero κ]
    (τ_inv i_ω f : LaurentSeries κ) : LaurentSeries κ :=
  τ_inv * derivLaurent f + i_ω * f

lemma covDeriv_add {κ : Type*} [Field κ] [CharZero κ]
    (τ_inv i_ω f g : LaurentSeries κ) :
    covDeriv τ_inv i_ω (f + g) = covDeriv τ_inv i_ω f + covDeriv τ_inv i_ω g := by
  dsimp [covDeriv]; rw [map_add]; ring

lemma covDeriv_sub {κ : Type*} [Field κ] [CharZero κ]
    (τ_inv i_ω f g : LaurentSeries κ) :
    covDeriv τ_inv i_ω (f - g) = covDeriv τ_inv i_ω f - covDeriv τ_inv i_ω g := by
  dsimp [covDeriv]; rw [map_sub]; ring

lemma covDeriv_C_mul {κ : Type*} [Field κ] [CharZero κ]
    (τ_inv i_ω : LaurentSeries κ) (c : κ) (f : LaurentSeries κ) :
    covDeriv τ_inv i_ω (HahnSeries.C c * f) = HahnSeries.C c * covDeriv τ_inv i_ω f := by
  dsimp [covDeriv]
  rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C, mul_zero, add_zero]
  ring

/-- **Regime 1 (`i_ω.order < τ_inv.order - 1`, i.e., `(i_ω * τ_inv⁻¹).order ≤ -2`):**
`covDeriv τ_inv i_ω f` is strictly dominated by `i_ω * f`. -/
lemma order_covDeriv_of_lt {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω f : LaurentSeries κ}
    (hτ : τ_inv ≠ 0) (hω : i_ω ≠ 0) (hf : f ≠ 0)
    (hlt : i_ω.order < τ_inv.order - 1) :
    covDeriv τ_inv i_ω f ≠ 0 ∧
      (covDeriv τ_inv i_ω f).order = f.order + i_ω.order ∧
      (covDeriv τ_inv i_ω f).coeff (f.order + i_ω.order) =
        i_ω.coeff i_ω.order * f.coeff f.order := by
  have hτ_ord : ((τ_inv.order : ℤ) : WithTop ℤ) ≤ τ_inv.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hτ]
  have hω_ord : ((i_ω.order : ℤ) : WithTop ℤ) ≤ i_ω.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hω]
  have hf_ord : ((f.order : ℤ) : WithTop ℤ) ≤ f.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  have hdf_ge : ((τ_inv.order + (f.order - 1) : ℤ) : WithTop ℤ) ≤
      (τ_inv * derivLaurent f).orderTop :=
    orderTop_mul_ge hτ_ord (orderTop_derivLaurent_ge f hf_ord)
  have hωf_ge : ((f.order + i_ω.order : ℤ) : WithTop ℤ) ≤ (i_ω * f).orderTop := by
    rw [add_comm]; exact orderTop_mul_ge hω_ord hf_ord
  have hge : ((f.order + i_ω.order : ℤ) : WithTop ℤ) ≤ (covDeriv τ_inv i_ω f).orderTop := by
    dsimp [covDeriv]
    refine orderTop_add_ge (le_trans ?_ hdf_ge) hωf_ge
    exact WithTop.coe_le_coe.mpr (by dsimp only; omega)
  have hdf_c0 : (τ_inv * derivLaurent f).coeff (f.order + i_ω.order) = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ hdf_ge)
    exact WithTop.coe_lt_coe.mpr (by omega)
  have hωf_c : (i_ω * f).coeff (f.order + i_ω.order) =
      i_ω.coeff i_ω.order * f.coeff f.order := by
    rw [add_comm f.order i_ω.order]
    exact coeff_mul_at_sum_orderTop hω_ord hf_ord
  have hc : (covDeriv τ_inv i_ω f).coeff (f.order + i_ω.order) =
      i_ω.coeff i_ω.order * f.coeff f.order := by
    dsimp [covDeriv]
    rw [hdf_c0, zero_add, hωf_c]
  have hc_ne : (covDeriv τ_inv i_ω f).coeff (f.order + i_ω.order) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (HahnSeries.coeff_order_eq_zero.not.mpr hω)
      (HahnSeries.coeff_order_eq_zero.not.mpr hf)
  obtain ⟨hne, hord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc_ne⟩
  exact ⟨hne, hord, hc⟩

/-- **Regime 1 Squared:** when `i_ω.order < τ_inv.order - 1`, applying `covDeriv` twice to
any `f ≠ 0` gives exact order `f.order + 2 * i_ω.order` and nonzero leading coefficient
`(i_ω.coeff i_ω.order) ^ 2 * f.coeff f.order`. -/
theorem order_covDeriv_sq_of_lt {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω f : LaurentSeries κ}
    (hτ : τ_inv ≠ 0) (hω : i_ω ≠ 0) (hf : f ≠ 0)
    (hlt : i_ω.order < τ_inv.order - 1) :
    let g := covDeriv τ_inv i_ω (covDeriv τ_inv i_ω f)
    g ≠ 0 ∧
      g.order = f.order + 2 * i_ω.order ∧
      g.coeff (f.order + 2 * i_ω.order) =
        (i_ω.coeff i_ω.order) ^ 2 * f.coeff f.order := by
  obtain ⟨h1_ne, h1_ord, h1_c⟩ := order_covDeriv_of_lt hτ hω hf hlt
  obtain ⟨h2_ne, h2_ord, h2_c⟩ := order_covDeriv_of_lt hτ hω h1_ne hlt
  have hsum : (covDeriv τ_inv i_ω f).order + i_ω.order = f.order + 2 * i_ω.order := by
    rw [h1_ord]; ring
  refine ⟨h2_ne, h2_ord.trans hsum, ?_⟩
  rw [← hsum, h2_c, h1_ord, h1_c]
  ring

/-- **Regime 2 Single Step (`-1 ≤ (i_ω * τ_inv⁻¹).orderTop`):**
For ANY `m : ℤ` with `m ≤ f.orderTop`, `(m + k - 1) ≤ (covDeriv τ_inv i_ω f).orderTop` and
`(covDeriv τ_inv i_ω f).coeff (m + k - 1) = τ_inv.coeff k * ((m : κ) + c_α) * f.coeff m`
where `k = τ_inv.order` and `c_α = (i_ω * τ_inv⁻¹).coeff (-1)`. -/
lemma coeff_covDeriv_of_ge_neg_one {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω f : LaurentSeries κ}
    (hτ : τ_inv ≠ 0)
    (hα : ((-1 : ℤ) : WithTop ℤ) ≤ (i_ω * τ_inv⁻¹).orderTop)
    {m : ℤ} (hf : (m : WithTop ℤ) ≤ f.orderTop) :
    let k := τ_inv.order
    let c_α := (i_ω * τ_inv⁻¹).coeff (-1)
    (((m + k - 1 : ℤ) : WithTop ℤ) ≤ (covDeriv τ_inv i_ω f).orderTop) ∧
      (covDeriv τ_inv i_ω f).coeff (m + k - 1) =
        τ_inv.coeff k * ((m : κ) + c_α) * f.coeff m := by
  intro k c_α
  let α := i_ω * τ_inv⁻¹
  have hω_eq : i_ω = τ_inv * α := by
    dsimp [α]; rw [mul_comm τ_inv, mul_assoc, inv_mul_cancel₀ hτ, mul_one]
  have hcov_eq : covDeriv τ_inv i_ω f = τ_inv * (derivLaurent f + α * f) := by
    dsimp [covDeriv]; rw [hω_eq]; ring
  have hk_ord : ((k : ℤ) : WithTop ℤ) ≤ τ_inv.orderTop := by
    dsimp [k]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hτ]
  have hdf_ge : ((m - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent f).orderTop :=
    orderTop_derivLaurent_ge f hf
  have hαf_ge : ((m - 1 : ℤ) : WithTop ℤ) ≤ (α * f).orderTop := by
    have heq : (m - 1 : ℤ) = -1 + m := by omega
    rw [heq]; exact orderTop_mul_ge hα hf
  have hsum_ge : ((m - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent f + α * f).orderTop :=
    orderTop_add_ge hdf_ge hαf_ge
  have htot_ge : ((m + k - 1 : ℤ) : WithTop ℤ) ≤ (covDeriv τ_inv i_ω f).orderTop := by
    rw [hcov_eq, show (m + k - 1 : ℤ) = k + (m - 1) by omega]
    exact orderTop_mul_ge hk_ord hsum_ge
  refine ⟨htot_ge, ?_⟩
  rw [hcov_eq, show (m + k - 1 : ℤ) = k + (m - 1) by omega,
      coeff_mul_at_sum_orderTop hk_ord hsum_ge, HahnSeries.coeff_add,
      coeff_derivLaurent, sub_add_cancel]
  have hαf_c : (α * f).coeff (m - 1) = c_α * f.coeff m := by
    rw [show (m - 1 : ℤ) = -1 + m by omega]
    exact coeff_mul_at_sum_orderTop hα hf
  rw [hαf_c]
  ring

/-- **Regime 2 Squared (`-1 ≤ (i_ω * τ_inv⁻¹).orderTop`, unconditional in `m ≤ f.orderTop`):**
`(m + 2k - 2) ≤ (covDeriv^2 f).orderTop` and
`(covDeriv^2 f).coeff (m + 2k - 2) = (τ_inv.coeff k)^2 * (m + c_α) * (m + k - 1 + c_α) * f.coeff m`. -/
theorem coeff_covDeriv_sq_of_ge_neg_one {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω f : LaurentSeries κ}
    (hτ : τ_inv ≠ 0)
    (hα : ((-1 : ℤ) : WithTop ℤ) ≤ (i_ω * τ_inv⁻¹).orderTop)
    {m : ℤ} (hf : (m : WithTop ℤ) ≤ f.orderTop) :
    let k := τ_inv.order
    let c_α := (i_ω * τ_inv⁻¹).coeff (-1)
    let g := covDeriv τ_inv i_ω (covDeriv τ_inv i_ω f)
    (((m + 2 * k - 2 : ℤ) : WithTop ℤ) ≤ g.orderTop) ∧
      g.coeff (m + 2 * k - 2) =
        (τ_inv.coeff k) ^ 2 * ((m : κ) + c_α) * (((m + k - 1 : ℤ) : κ) + c_α) * f.coeff m := by
  intro k c_α g
  obtain ⟨h1_ge, h1_c⟩ := coeff_covDeriv_of_ge_neg_one hτ hα hf
  obtain ⟨h2_ge, h2_c⟩ := coeff_covDeriv_of_ge_neg_one hτ hα h1_ge
  have hidx : (m + k - 1) + k - 1 = m + 2 * k - 2 := by omega
  dsimp only [g]
  rw [hidx] at h2_ge h2_c
  refine ⟨h2_ge, ?_⟩
  rw [h2_c, h1_c]
  dsimp only [k, c_α]
  ring

/-- **Integer-Residue Inertial Laurent Gauge (`0 sorry`):**
Whenever `-1 ≤ (i_ω * τ_inv⁻¹).orderTop` and `(i_ω * τ_inv⁻¹).coeff (-1) = (r : κ)` for an
integer `r : ℤ`, there exist Laurent series `E_P, E_M : LaurentSeries κ` with `E_P * E_M = 1`,
`E_P.order = r`, `E_M.order = -r`, `E_P.coeff r = 1`, `E_M.coeff (-r) = 1`, and for all `f`,
`τ_inv * derivLaurent (E_P * f) = E_P * covDeriv τ_inv i_ω f` and
`τ_inv * derivLaurent (E_M * f) = E_M * covDeriv τ_inv (-i_ω) f`. -/
theorem exists_inertial_gauge_of_int_residue {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω : LaurentSeries κ} (hτ : τ_inv ≠ 0)
    (hα : ((-1 : ℤ) : WithTop ℤ) ≤ (i_ω * τ_inv⁻¹).orderTop)
    (r : ℤ) (hr : (i_ω * τ_inv⁻¹).coeff (-1) = (r : κ)) :
    ∃ E_P E_M : LaurentSeries κ,
      E_P * E_M = 1 ∧
      E_P ≠ 0 ∧ E_M ≠ 0 ∧
      E_P.order = r ∧ E_M.order = -r ∧
      E_P.coeff r = 1 ∧ E_M.coeff (-r) = 1 ∧
      (∀ f : LaurentSeries κ,
        τ_inv * derivLaurent (E_P * f) = E_P * covDeriv τ_inv i_ω f) ∧
      (∀ f : LaurentSeries κ,
        τ_inv * derivLaurent (E_M * f) = E_M * covDeriv τ_inv (-i_ω) f) := by
  let α := i_ω * τ_inv⁻¹
  have hω_eq : i_ω = τ_inv * α := by
    dsimp [α]; rw [mul_comm τ_inv, mul_assoc, inv_mul_cancel₀ hτ, mul_one]
  let α_reg_L : LaurentSeries κ := α - HahnSeries.single (-1 : ℤ) (r : κ)
  have hreg_nn : 0 ≤ α_reg_L.orderTop := by
    change ((0 : ℤ) : WithTop ℤ) ≤ α_reg_L.orderTop
    rw [le_orderTop_iff_coeff_eq_zero]
    intro m hm
    dsimp [α_reg_L]
    by_cases hm1 : m = -1
    · subst hm1; rw [hr, HahnSeries.coeff_single_same, sub_self]
    · have hlt : (m : WithTop ℤ) < ((-1 : ℤ) : WithTop ℤ) :=
        WithTop.coe_lt_coe.mpr (by omega)
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (hlt.trans_le hα),
          HahnSeries.coeff_single_of_ne hm1, sub_zero]
  obtain ⟨α_reg, hα_reg⟩ := (zero_le_orderTop_iff_exists_powerSeries α_reg_L).mp hreg_nn
  have hα_split : α = HahnSeries.single (-1 : ℤ) (r : κ) +
      HahnSeries.ofPowerSeries ℤ κ α_reg := by
    rw [← hα_reg]; dsimp [α_reg_L]; ring
  let h_int : PowerSeries κ := intPS α_reg
  have hh0 : h_int.constantCoeff = 0 := constantCoeff_intPS α_reg
  have hnh0 : (-h_int).constantCoeff = 0 := by rw [map_neg, hh0, neg_zero]
  let uP_PS : PowerSeries κ := expZeroPS h_int
  let uM_PS : PowerSeries κ := expZeroPS (-h_int)
  have hu_prod_PS : uP_PS * uM_PS = 1 := expZeroPS_mul_neg hh0
  let uP : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ uP_PS
  let uM : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ uM_PS
  have hu_prod : uP * uM = 1 := by
    dsimp [uP, uM]; rw [← map_mul, hu_prod_PS, map_one]
  have huP_c0 : uP.coeff 0 = 1 := by
    dsimp [uP, uP_PS]
    have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := κ) (expZeroPS h_int) 0
    simp only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_expZeroPS] at hc
    exact hc
  have huM_c0 : uM.coeff 0 = 1 := by
    dsimp [uM, uM_PS]
    have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := κ) (expZeroPS (-h_int)) 0
    simp only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_expZeroPS] at hc
    exact hc
  have huP_ord0 : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    (zero_le_orderTop_iff_exists_powerSeries uP).mpr ⟨uP_PS, rfl⟩
  have huM_ord0 : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    (zero_le_orderTop_iff_exists_powerSeries uM).mpr ⟨uM_PS, rfl⟩
  let E_P : LaurentSeries κ := HahnSeries.single r (1 : κ) * uP
  let E_M : LaurentSeries κ := HahnSeries.single (-r) (1 : κ) * uM
  have hE_prod : E_P * E_M = 1 := by
    dsimp [E_P, E_M]
    calc (HahnSeries.single r (1 : κ) * uP) * (HahnSeries.single (-r) (1 : κ) * uM)
        = (HahnSeries.single r (1 : κ) * HahnSeries.single (-r) (1 : κ)) * (uP * uM) := by ring
      _ = 1 := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, hu_prod, mul_one]
        rfl
  have hEP_c : E_P.coeff r = 1 := by
    dsimp [E_P]
    have h1 := HahnSeries.coeff_single_mul_add (r := (1 : κ)) (x := uP) (a := 0) (b := r)
    rw [zero_add, one_mul, huP_c0] at h1
    exact h1
  have hEM_c : E_M.coeff (-r) = 1 := by
    dsimp [E_M]
    have h1 := HahnSeries.coeff_single_mul_add (r := (1 : κ)) (x := uM) (a := 0) (b := -r)
    rw [zero_add, one_mul, huM_c0] at h1
    exact h1
  have hEP_ge : ((r : ℤ) : WithTop ℤ) ≤ E_P.orderTop := by
    dsimp [E_P]
    have hs : ((r : ℤ) : WithTop ℤ) ≤ (HahnSeries.single r (1 : κ)).orderTop := by
      rw [HahnSeries.orderTop_single one_ne_zero]
    have hr0 : r = r + 0 := (add_zero r).symm
    conv_lhs => rw [hr0]
    exact orderTop_mul_ge hs huP_ord0
  have hEM_ge : ((-r : ℤ) : WithTop ℤ) ≤ E_M.orderTop := by
    dsimp [E_M]
    have hs : ((-r : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (-r) (1 : κ)).orderTop :=
      le_of_eq (HahnSeries.orderTop_single one_ne_zero).symm
    have h1 := orderTop_mul_ge hs huM_ord0
    rwa [add_zero] at h1
  obtain ⟨hEP_ne, hEP_ord⟩ :=
    order_eq_iff_orderTop_and_coeff.mpr ⟨hEP_ge, by rw [hEP_c]; exact one_ne_zero⟩
  obtain ⟨hEM_ne, hEM_ord⟩ :=
    order_eq_iff_orderTop_and_coeff.mpr ⟨hEM_ge, by rw [hEM_c]; exact one_ne_zero⟩
  have hderiv_EP : derivLaurent E_P = α * E_P := by
    dsimp [E_P, uP, uP_PS]
    rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_single, mul_one,
        derivLaurent_ofPowerSeries, derivPS_expZeroPS hh0, derivPS_intPS, map_mul, hα_split]
    have hsr : HahnSeries.single (r - 1) (r : κ) =
        HahnSeries.single (-1 : ℤ) (r : κ) * HahnSeries.single r (1 : κ) := by
      rw [HahnSeries.single_mul_single, mul_one, show (-1 : ℤ) + r = r - 1 by omega]
    rw [hsr]
    ring
  have hderiv_EM : derivLaurent E_M = -α * E_M := by
    dsimp [E_M, uM, uM_PS]
    rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_single, mul_one,
        derivLaurent_ofPowerSeries, derivPS_expZeroPS hnh0, map_neg, derivPS_intPS,
        neg_mul, map_neg, map_mul, hα_split]
    have hsr : HahnSeries.single (-r - 1) ((-r : ℤ) : κ) =
        -(HahnSeries.single (-1 : ℤ) (r : κ) * HahnSeries.single (-r) (1 : κ)) := by
      rw [HahnSeries.single_mul_single, mul_one, show (-1 : ℤ) + -r = -r - 1 by omega,
          Int.cast_neg, ← HahnSeries.single_neg]
    rw [hsr]
    ring
  refine ⟨E_P, E_M, hE_prod, hEP_ne, hEM_ne, hEP_ord, hEM_ord, hEP_c, hEM_c, ?_, ?_⟩
  · intro f
    dsimp [covDeriv]
    rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, hderiv_EP, hω_eq]
    ring
  · intro f
    dsimp [covDeriv]
    rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, hderiv_EM, hω_eq]
    ring

/-- Formal integration lemma in `LaurentSeries κ` (`0 sorry`):
if `0 ≤ g.orderTop` and `(N - 1 : ℤ) ≤ (derivLaurent g).orderTop` with `1 ≤ N`, then
`N ≤ (g - HahnSeries.C (g.coeff 0)).orderTop`. -/
lemma sub_const_orderTop_of_derivLaurent_ge {κ : Type*} [Field κ] [CharZero κ]
    {g : LaurentSeries κ} {N : ℤ} (_hN : 1 ≤ N)
    (hg0 : ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop)
    (hdg : ((N - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent g).orderTop) :
    (N : WithTop ℤ) ≤ (g - HahnSeries.C (g.coeff 0)).orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hg0 hdg ⊢
  intro m hm
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply]
  by_cases hm0 : m < 0
  · rw [hg0 m hm0, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  · by_cases hmz : m = 0
    · subst hmz; rw [HahnSeries.coeff_single_same, sub_self]
    · have hm_pos : 1 ≤ m := by omega
      have hd_zero := hdg (m - 1) (by omega)
      rw [coeff_derivLaurent, sub_add_cancel] at hd_zero
      have hm_ne : ((m : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      rw [(mul_eq_zero.mp hd_zero).resolve_left hm_ne,
          HahnSeries.coeff_single_of_ne (by omega), sub_zero]

/-- Two-step physical-time integration expansion (`0 sorry`, `saari_equal_mass.tex:5100–5106`):
when `k = τ_inv.order ≤ 0` (`λ = 1 - k ≥ 1`), `dt_dz := τ_inv⁻¹` integrates to `τ ∈ LaurentSeries κ`
with `τ.order = λ` and `τ_inv * derivLaurent τ = 1`; and any `Q` with `0 ≤ Q.orderTop` and
`1 ≤ N ≤ (Dt (Dt Q)).orderTop` expands as
`Q = C(Q.coeff 0) + C((Dt Q).coeff 0) * τ + R_Q` with `(2 * λ + N) ≤ R_Q.orderTop` and
`Dt Q = C((Dt Q).coeff 0) + R_V` with `(λ + N) ≤ R_V.orderTop`. -/
theorem two_step_inertial_time_expansion {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv : LaurentSeries κ} (hτ : τ_inv ≠ 0) (hk : τ_inv.order ≤ 0) :
    let lam : ℤ := 1 - τ_inv.order
    ∃ τ : LaurentSeries κ,
      τ ≠ 0 ∧
      τ.order = lam ∧
      τ_inv * derivLaurent τ = 1 ∧
      ∀ (Q : LaurentSeries κ) (N : ℤ),
        1 ≤ N →
        ((0 : ℤ) : WithTop ℤ) ≤ Q.orderTop →
        (N : WithTop ℤ) ≤ (τ_inv * derivLaurent (τ_inv * derivLaurent Q)).orderTop →
        let w0 := Q.coeff 0
        let v0 := (τ_inv * derivLaurent Q).coeff 0
        (((lam + N : ℤ) : WithTop ℤ) ≤
          (τ_inv * derivLaurent Q - HahnSeries.C v0).orderTop) ∧
        (((2 * lam + N : ℤ) : WithTop ℤ) ≤
          (Q - HahnSeries.C w0 - HahnSeries.C v0 * τ).orderTop) := by
  intro lam
  obtain ⟨hdt_ord, hdt_c⟩ := order_inv_laurent hτ
  have hdt_ne : τ_inv⁻¹ ≠ 0 := inv_ne_zero hτ
  have hdt_ge : ((lam - 1 : ℤ) : WithTop ℤ) ≤ (τ_inv⁻¹).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdt_ne, hdt_ord]
    exact WithTop.coe_le_coe.mpr (by dsimp [lam]; omega)
  have hdt_nn : 0 ≤ (τ_inv⁻¹).orderTop := by
    refine le_trans ?_ hdt_ge
    exact WithTop.coe_le_coe.mpr (by dsimp [lam]; omega)
  obtain ⟨dt_PS, hdt_PS⟩ := (zero_le_orderTop_iff_exists_powerSeries (τ_inv⁻¹)).mp hdt_nn
  let τ : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ (intPS dt_PS)
  have hderiv_τ : derivLaurent τ = τ_inv⁻¹ := by
    dsimp [τ]; rw [derivLaurent_ofPowerSeries, derivPS_intPS, ← hdt_PS]
  have hDt_τ : τ_inv * derivLaurent τ = 1 := by
    rw [hderiv_τ]; exact mul_inv_cancel₀ hτ
  have hτ0 : τ.coeff 0 = 0 := by
    dsimp [τ]
    have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := κ) (intPS dt_PS) 0
    simp only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_intPS] at hc
    exact hc
  have hτ_nn : ((0 : ℤ) : WithTop ℤ) ≤ τ.orderTop :=
    (zero_le_orderTop_iff_exists_powerSeries τ).mpr ⟨intPS dt_PS, rfl⟩
  have hτ_ge_lam : (lam : WithTop ℤ) ≤ τ.orderTop := by
    have h := sub_const_orderTop_of_derivLaurent_ge (by dsimp [lam]; omega : 1 ≤ lam) hτ_nn
      (by rwa [hderiv_τ])
    rwa [hτ0, map_zero, sub_zero] at h
  have hτ_c_lam : τ.coeff lam = ((lam : κ)⁻¹) * (τ_inv⁻¹).coeff (lam - 1) := by
    have hd := coeff_derivLaurent τ (lam - 1)
    rw [sub_add_cancel, hderiv_τ] at hd
    have hlam_ne : (lam : κ) ≠ 0 := Int.cast_ne_zero.mpr (by dsimp [lam]; omega)
    calc τ.coeff lam = ((lam : κ)⁻¹) * ((lam : κ) * τ.coeff lam) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
      _ = _ := by rw [hd]
  have hτ_c_ne : τ.coeff lam ≠ 0 := by
    rw [hτ_c_lam]
    have hlam_eq : lam - 1 = -τ_inv.order := by dsimp [lam]; omega
    rw [hlam_eq, hdt_c]
    exact mul_ne_zero (inv_ne_zero (Int.cast_ne_zero.mpr (by dsimp [lam]; omega)))
      (inv_ne_zero (HahnSeries.coeff_order_eq_zero.not.mpr hτ))
  obtain ⟨hτ_ser_ne, hτ_ser_ord⟩ :=
    order_eq_iff_orderTop_and_coeff.mpr ⟨hτ_ge_lam, hτ_c_ne⟩
  refine ⟨τ, hτ_ser_ne, hτ_ser_ord, hDt_τ, ?_⟩
  intro Q N hN hQ0 hddQ w0 v0
  let V := τ_inv * derivLaurent Q
  -- Note `derivLaurent V = τ_inv⁻¹ * (τ_inv * derivLaurent V)` has `orderTop ≥ (lam - 1) + N`:
  have hdV_eq : derivLaurent V = τ_inv⁻¹ * (τ_inv * derivLaurent V) := by
    rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
  have hdV_ge : (((lam + N) - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent V).orderTop := by
    rw [hdV_eq, show (lam + N - 1 : ℤ) = (lam - 1) + N by omega]
    exact orderTop_mul_ge hdt_ge hddQ
  -- Also `0 ≤ V.orderTop` because `derivLaurent V` has `orderTop ≥ 0`!
  -- Wait: if `V` had a pole of order `-p < 0` (`p ≥ 1`), `derivLaurent V` would have order `-p - 1 ≤ -2 < 0`!
  have hV_nn : ((0 : ℤ) : WithTop ℤ) ≤ V.orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro m hm
    -- Prove by induction on `(-m).toNat`? No: for ANY `m < 0`, `m - 1 < 0 ≤ lam + N - 1`,
    -- Wait: `(derivLaurent V).coeff (m - 1) = (m : κ) * V.coeff m = 0` IMMEDIATELY for `m ≠ 0`!!
    have hd0 : (derivLaurent V).coeff (m - 1) = 0 := by
      refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ hdV_ge)
      exact WithTop.coe_lt_coe.mpr (by dsimp [lam]; omega)
    rw [coeff_derivLaurent, sub_add_cancel] at hd0
    have hm_ne : (m : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hd0).resolve_left hm_ne
  have hRV : ((lam + N : ℤ) : WithTop ℤ) ≤ (V - HahnSeries.C v0).orderTop :=
    sub_const_orderTop_of_derivLaurent_ge (by dsimp [lam]; omega) hV_nn hdV_ge
  -- Second step: set `G := Q - HahnSeries.C v0 * τ`, so `G.coeff 0 = w0` and
  -- `τ_inv * derivLaurent G = V - HahnSeries.C v0`:
  let G : LaurentSeries κ := Q - HahnSeries.C v0 * τ
  have hG_nn : ((0 : ℤ) : WithTop ℤ) ≤ G.orderTop := by
    refine orderTop_sub_ge hQ0 ?_
    rw [show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg v0) hτ_nn
  have hG0 : G.coeff 0 = w0 := by
    dsimp [G, w0]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hτ0, mul_zero, sub_zero]
  have hdG_eq : derivLaurent G = τ_inv⁻¹ * (V - HahnSeries.C v0) := by
    dsimp [G, V]
    rw [map_sub, derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent_C,
        mul_zero, add_zero, hderiv_τ]
    calc derivLaurent Q - HahnSeries.C v0 * τ_inv⁻¹
        = τ_inv⁻¹ * (τ_inv * derivLaurent Q) - HahnSeries.C v0 * τ_inv⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
      _ = τ_inv⁻¹ * (τ_inv * derivLaurent Q - HahnSeries.C v0) := by ring
  have hdG_ge : (((2 * lam + N) - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent G).orderTop := by
    rw [hdG_eq, show (2 * lam + N - 1 : ℤ) = (lam - 1) + (lam + N) by omega]
    exact orderTop_mul_ge hdt_ge hRV
  have hRG := sub_const_orderTop_of_derivLaurent_ge (by dsimp [lam]; omega) hG_nn hdG_ge
  rw [hG0] at hRG
  have hG_sub : G - HahnSeries.C w0 = Q - HahnSeries.C w0 - HahnSeries.C v0 * τ := by
    dsimp [G]; ring
  rw [hG_sub] at hRG
  exact ⟨hRV, hRG⟩

/-! ## 2. `CovariantCircularArc κ`, `S₄ × ℤ/2` + Edge Reorientation, & `K₄` Canonicalization (`0 sorry`) -/

/-- Symmetry-closed covariant circular 4-body formal Laurent system over `κ`, closed under
arbitrary body permutations `Equiv.Perm (Fin 4)`, `(±)` conjugation swap, and edge
reorientation. -/
structure CovariantCircularArc (κ : Type*) [Field κ] [CharZero κ] [Algebra ℂ κ] where
  U0 : ℝ
  L0 : ℝ
  hU0_sq : 54 ≤ U0 ^ 2
  hUL_pos : 0 < U0 - L0 ^ 2
  τ_inv : LaurentSeries κ
  hτ_ne : τ_inv ≠ 0
  i_sign : LaurentSeries κ
  hi_sq : i_sign ^ 2 = -1
  hi_ord : ((0 : ℤ) : WithTop ℤ) ≤ i_sign.orderTop
  i_ω : LaurentSeries κ
  qP : Fin 4 → LaurentSeries κ
  qM : Fin 4 → LaurentSeries κ
  vP : Fin 4 → LaurentSeries κ
  vM : Fin 4 → LaurentSeries κ
  dM : Fin 4 → Fin 4 → LaurentSeries κ
  rM : Fin 4 → Fin 4 → LaurentSeries κ
  hd_diag : ∀ i : Fin 4, dM i i = 0
  hr_diag : ∀ i : Fin 4, rM i i = 0
  hd_comm : ∀ i j : Fin 4, dM i j = dM j i
  hr_comm : ∀ i j : Fin 4, rM i j = rM j i
  hdr_inv : ∀ {i j : Fin 4}, i ≠ j → dM i j * rM i j = 1
  hd_sq : ∀ i j : Fin 4, (dM i j) ^ 2 = (qP j - qP i) * (qM j - qM i)
  hsum_qP : (∑ i : Fin 4, qP i) = 0
  hsum_qM : (∑ i : Fin 4, qM i) = 0
  hinertia : (∑ i : Fin 4, qP i * qM i) = 1
  hr_sum : (∑ e : Fin 6, rM (sqDistPair e).1 (sqDistPair e).2) =
    HahnSeries.C (algebraMap ℂ κ (U0 : ℂ))
  hKin : (∑ i : Fin 4, vP i * vM i) = HahnSeries.C (algebraMap ℂ κ (U0 : ℂ))
  hAng : (∑ i : Fin 4, (qP i * vM i - qM i * vP i)) =
    -2 * i_sign * HahnSeries.C (algebraMap ℂ κ (L0 : ℂ))
  hvP_eq : ∀ i : Fin 4, vP i = covDeriv τ_inv i_ω (qP i)
  hvM_eq : ∀ i : Fin 4, vM i = covDeriv τ_inv (-i_ω) (qM i)
  haccP_eq : ∀ i : Fin 4,
    covDeriv τ_inv i_ω (vP i) =
      ∑ j ∈ Finset.univ.erase i, (rM i j) ^ 3 * (qP j - qP i)
  haccM_eq : ∀ i : Fin 4,
    covDeriv τ_inv (-i_ω) (vM i) =
      ∑ j ∈ Finset.univ.erase i, (rM i j) ^ 3 * (qM j - qM i)

namespace CovariantCircularArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (C : CovariantCircularArc κ)

lemma dM_ne_zero {i j : Fin 4} (hij : i ≠ j) : C.dM i j ≠ 0 := fun h0 => by
  have h := C.hdr_inv hij; rw [h0, zero_mul] at h; exact zero_ne_one h

lemma rM_ne_zero {i j : Fin 4} (hij : i ≠ j) : C.rM i j ≠ 0 := fun h0 => by
  have h := C.hdr_inv hij; rw [h0, mul_zero] at h; exact zero_ne_one h

lemma order_rM {i j : Fin 4} (hij : i ≠ j) :
    (C.rM i j).order = -(C.dM i j).order ∧
      (C.rM i j).coeff (-(C.dM i j).order) = ((C.dM i j).coeff (C.dM i j).order)⁻¹ := by
  have hinv : C.rM i j = (C.dM i j)⁻¹ :=
    eq_inv_of_mul_eq_one_right (C.hdr_inv hij)
  rw [hinv]
  exact order_inv_laurent (C.dM_ne_zero hij)

lemma sum_all_rM :
    (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, C.rM i j) =
      2 * HahnSeries.C (algebraMap ℂ κ (C.U0 : ℂ)) := by
  rw [← C.hr_sum, Fin.sum_univ_six]
  simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, C.hr_diag]
  dsimp [sqDistPair, Matrix.cons_val]
  rw [C.hr_comm 1 0, C.hr_comm 2 0, C.hr_comm 3 0,
      C.hr_comm 2 1, C.hr_comm 3 1, C.hr_comm 3 2]
  ring

lemma sum_all_dM_sq :
    (∑ e : Fin 6, (C.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2) = 4 := by
  simp_rw [C.hd_sq]
  rw [Fin.sum_univ_six]
  dsimp [sqDistPair, Matrix.cons_val]
  have hsumP := C.hsum_qP
  have hsumM := C.hsum_qM
  have hIn := C.hinertia
  rw [Fin.sum_univ_four] at hsumP hsumM hIn
  linear_combination 4 * hIn - (C.qP 0 + C.qP 1 + C.qP 2 + C.qP 3) * hsumM

lemma Dp_sq_qP (i : Fin 4) :
    covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i)) =
      ∑ j ∈ Finset.univ.erase i, (C.rM i j) ^ 3 * (C.qP j - C.qP i) := by
  rw [← C.hvP_eq i, C.haccP_eq i]

lemma Dm_sq_qM (i : Fin 4) :
    covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i)) =
      ∑ j ∈ Finset.univ.erase i, (C.rM i j) ^ 3 * (C.qM j - C.qM i) := by
  rw [← C.hvM_eq i, C.haccM_eq i]

/-- Exact planar Gram identity holds unconditionally on `(C.dM i j)^2` (`0 sorry`). -/
lemma planarGramCleared_eq_zero :
    let Z : Fin 6 → LaurentSeries κ := fun e => (C.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2
    Z 0 * (4 * Z 1 * Z 2 - (Z 1 + Z 2 - Z 5) ^ 2) -
      Z 2 * (Z 0 + Z 1 - Z 3) ^ 2 -
      Z 1 * (Z 0 + Z 2 - Z 4) ^ 2 +
      (Z 0 + Z 1 - Z 3) * (Z 0 + Z 2 - Z 4) * (Z 1 + Z 2 - Z 5) = 0 := by
  dsimp only
  simp only [C.hd_sq, sqDistPair, Matrix.cons_val]
  ring

/-- Angular-form & circular Sundman identities on any `CovariantCircularArc κ` (`0 sorry`). -/
noncomputable def Az : LaurentSeries κ :=
  ∑ k : Fin 4, (C.qP k * derivLaurent (C.qM k) - C.qM k * derivLaurent (C.qP k))

noncomputable def Kz : LaurentSeries κ :=
  ∑ k : Fin 4, derivLaurent (C.qP k) * derivLaurent (C.qM k)

lemma ang_rel :
    2 * C.i_ω = C.τ_inv * C.Az + 2 * C.i_sign * HahnSeries.C (algebraMap ℂ κ (C.L0 : ℂ)) := by
  have h1 := C.hAng
  simp_rw [C.hvP_eq, C.hvM_eq] at h1
  dsimp [covDeriv] at h1
  have h2 : (∑ k : Fin 4,
      (C.qP k * (C.τ_inv * derivLaurent (C.qM k) + -C.i_ω * C.qM k) -
        C.qM k * (C.τ_inv * derivLaurent (C.qP k) + C.i_ω * C.qP k))) =
      C.τ_inv * C.Az - 2 * C.i_ω * (∑ k : Fin 4, C.qP k * C.qM k) := by
    dsimp [Az]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
  rw [h2, C.hinertia, mul_one] at h1
  linear_combination -h1

lemma sundman_id :
    (C.τ_inv) ^ 2 * (C.Kz + HahnSeries.C ((4 : κ)⁻¹) * (C.Az) ^ 2) =
      HahnSeries.C (algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ)) := by
  have hi2 := C.hi_sq
  have hc4 : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
    have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
    rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
  have hUL_split :
      (HahnSeries.C (algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ)) : LaurentSeries κ) =
        (HahnSeries.C (algebraMap ℂ κ (C.U0 : ℂ)) : LaurentSeries κ) -
          (HahnSeries.C (algebraMap ℂ κ (C.L0 : ℂ)) : LaurentSeries κ) ^ 2 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, map_sub, map_pow]
  rw [hUL_split]
  have h1 := C.hKin
  simp_rw [C.hvP_eq, C.hvM_eq] at h1
  dsimp [covDeriv] at h1
  have h2 : (∑ k : Fin 4,
      (C.τ_inv * derivLaurent (C.qP k) + C.i_ω * C.qP k) *
        (C.τ_inv * derivLaurent (C.qM k) + -C.i_ω * C.qM k)) =
      (C.τ_inv) ^ 2 * C.Kz + C.i_ω * (C.τ_inv * C.Az) -
        (C.i_ω) ^ 2 * (∑ k : Fin 4, C.qP k * C.qM k) := by
    dsimp [Kz, Az]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
  rw [h2, C.hinertia, mul_one] at h1
  have hAng_rel := C.ang_rel
  apply mul_left_cancel₀ (by norm_num : (4 : LaurentSeries κ) ≠ 0)
  linear_combination 4 * h1 +
    ((C.τ_inv) ^ 2 * (C.Az) ^ 2) * hc4 +
    (2 * C.i_ω - C.τ_inv * C.Az + 2 * C.i_sign * HahnSeries.C (algebraMap ℂ κ (C.L0 : ℂ))) *
      hAng_rel +
    4 * (HahnSeries.C (algebraMap ℂ κ (C.L0 : ℂ)) : LaurentSeries κ) ^ 2 * hi2

/-- Permute body labels by `σ : Equiv.Perm (Fin 4)` (`0 sorry`). -/
noncomputable def perm (σ : Equiv.Perm (Fin 4)) : CovariantCircularArc κ where
  U0 := C.U0
  L0 := C.L0
  hU0_sq := C.hU0_sq
  hUL_pos := C.hUL_pos
  τ_inv := C.τ_inv
  hτ_ne := C.hτ_ne
  i_sign := C.i_sign
  hi_sq := C.hi_sq
  hi_ord := C.hi_ord
  i_ω := C.i_ω
  qP := fun i => C.qP (σ i)
  qM := fun i => C.qM (σ i)
  vP := fun i => C.vP (σ i)
  vM := fun i => C.vM (σ i)
  dM := fun i j => C.dM (σ i) (σ j)
  rM := fun i j => C.rM (σ i) (σ j)
  hd_diag := fun i => C.hd_diag (σ i)
  hr_diag := fun i => C.hr_diag (σ i)
  hd_comm := fun i j => C.hd_comm (σ i) (σ j)
  hr_comm := fun i j => C.hr_comm (σ i) (σ j)
  hdr_inv := fun hij => C.hdr_inv (σ.injective.ne hij)
  hd_sq := fun i j => C.hd_sq (σ i) (σ j)
  hsum_qP := (Equiv.sum_comp σ C.qP).trans C.hsum_qP
  hsum_qM := (Equiv.sum_comp σ C.qM).trans C.hsum_qM
  hinertia := (Equiv.sum_comp σ (fun i => C.qP i * C.qM i)).trans C.hinertia
  hr_sum := by
    apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
    have hdbl : 2 * (∑ e : Fin 6, C.rM (σ (sqDistPair e).1) (σ (sqDistPair e).2)) =
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, C.rM (σ i) (σ j) := by
      rw [Fin.sum_univ_six]
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, C.hr_diag]
      dsimp [sqDistPair, Matrix.cons_val]
      rw [C.hr_comm (σ 1) (σ 0), C.hr_comm (σ 2) (σ 0), C.hr_comm (σ 3) (σ 0),
          C.hr_comm (σ 2) (σ 1), C.hr_comm (σ 3) (σ 1), C.hr_comm (σ 3) (σ 2)]
      ring
    rw [hdbl, ← C.sum_all_rM]
    rw [← Equiv.sum_comp σ (fun i => ∑ j ∈ Finset.univ.erase i, C.rM i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub]
    rw [Equiv.sum_comp σ (fun j => C.rM (σ i) j)]
  hKin := (Equiv.sum_comp σ (fun i => C.vP i * C.vM i)).trans C.hKin
  hAng := (Equiv.sum_comp σ (fun i => C.qP i * C.vM i - C.qM i * C.vP i)).trans C.hAng
  hvP_eq := fun i => C.hvP_eq (σ i)
  hvM_eq := fun i => C.hvM_eq (σ i)
  haccP_eq := fun i => by
    rw [C.haccP_eq (σ i)]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
    exact (Equiv.sum_comp σ (fun j => (C.rM (σ i) j) ^ 3 * (C.qP j - C.qP (σ i)))).symm
  haccM_eq := fun i => by
    rw [C.haccM_eq (σ i)]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
    exact (Equiv.sum_comp σ (fun j => (C.rM (σ i) j) ^ 3 * (C.qM j - C.qM (σ i)))).symm

/-- Swap `(+)` and `(-)` circular components (`qP ↔ qM`, `vP ↔ vM`, `i_ω ↦ -i_ω`,
`i_sign ↦ -i_sign`, `0 sorry`). -/
noncomputable def conjSwap : CovariantCircularArc κ where
  U0 := C.U0
  L0 := C.L0
  hU0_sq := C.hU0_sq
  hUL_pos := C.hUL_pos
  τ_inv := C.τ_inv
  hτ_ne := C.hτ_ne
  i_sign := -C.i_sign
  hi_sq := by rw [neg_sq]; exact C.hi_sq
  hi_ord := by rw [orderTop_neg_eq]; exact C.hi_ord
  i_ω := -C.i_ω
  qP := C.qM
  qM := C.qP
  vP := C.vM
  vM := C.vP
  dM := C.dM
  rM := C.rM
  hd_diag := C.hd_diag
  hr_diag := C.hr_diag
  hd_comm := C.hd_comm
  hr_comm := C.hr_comm
  hdr_inv := C.hdr_inv
  hd_sq := fun i j => by rw [C.hd_sq i j, mul_comm]
  hsum_qP := C.hsum_qM
  hsum_qM := C.hsum_qP
  hinertia := by
    rw [← C.hinertia]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hr_sum := C.hr_sum
  hKin := by
    rw [← C.hKin]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hAng := by
    have hneg : (∑ i : Fin 4, (C.qM i * C.vP i - C.qP i * C.vM i)) =
        -(∑ i : Fin 4, (C.qP i * C.vM i - C.qM i * C.vP i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hneg, C.hAng]; ring
  hvP_eq := C.hvM_eq
  hvM_eq := fun i => by rw [neg_neg]; exact C.hvP_eq i
  haccP_eq := C.haccM_eq
  haccM_eq := fun i => by rw [neg_neg]; exact C.haccP_eq i

/-- Reorient circular coordinates along edge `(i0, i3)` (`i0 ≠ i3`) so that
`qP' i3 - qP' i0 = C.dM i0 i3` and `qM' i3 - qM' i0 = C.dM i0 i3` (`0 sorry`). -/
noncomputable def reorient {i0 i3 : Fin 4} (hne : i0 ≠ i3) : CovariantCircularArc κ := by
  let uP : LaurentSeries κ := (C.qP i3 - C.qP i0) * C.rM i0 i3
  let uM : LaurentSeries κ := (C.qM i3 - C.qM i0) * C.rM i0 i3
  have hu_prod : uP * uM = 1 := by
    dsimp [uP, uM]
    calc ((C.qP i3 - C.qP i0) * C.rM i0 i3) * ((C.qM i3 - C.qM i0) * C.rM i0 i3)
        = ((C.qP i3 - C.qP i0) * (C.qM i3 - C.qM i0)) * (C.rM i0 i3) ^ 2 := by ring
      _ = (C.dM i0 i3 * C.rM i0 i3) ^ 2 := by rw [← C.hd_sq i0 i3]; ring
      _ = 1 := by rw [C.hdr_inv hne, one_pow]
  have hu_deriv : uP * derivLaurent uM + uM * derivLaurent uP = 0 := by
    have h := congrArg derivLaurent hu_prod
    rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, derivLaurent.map_one_eq_zero] at h
    exact h
  let i_ω' : LaurentSeries κ := uM * (C.τ_inv * derivLaurent uP) + C.i_ω
  exact
    { U0 := C.U0
      L0 := C.L0
      hU0_sq := C.hU0_sq
      hUL_pos := C.hUL_pos
      τ_inv := C.τ_inv
      hτ_ne := C.hτ_ne
      i_sign := C.i_sign
      hi_sq := C.hi_sq
      hi_ord := C.hi_ord
      i_ω := i_ω'
      qP := fun k => uM * C.qP k
      qM := fun k => uP * C.qM k
      vP := fun k => uM * C.vP k
      vM := fun k => uP * C.vM k
      dM := C.dM
      rM := C.rM
      hd_diag := C.hd_diag
      hr_diag := C.hr_diag
      hd_comm := C.hd_comm
      hr_comm := C.hr_comm
      hdr_inv := C.hdr_inv
      hd_sq := fun i j => by
        rw [C.hd_sq i j]
        calc (C.qP j - C.qP i) * (C.qM j - C.qM i)
            = (uP * uM) * ((C.qP j - C.qP i) * (C.qM j - C.qM i)) := by rw [hu_prod, one_mul]
          _ = (uM * C.qP j - uM * C.qP i) * (uP * C.qM j - uP * C.qM i) := by ring
      hsum_qP := by rw [← Finset.mul_sum, C.hsum_qP, mul_zero]
      hsum_qM := by rw [← Finset.mul_sum, C.hsum_qM, mul_zero]
      hinertia := by
        rw [← C.hinertia]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (uM * C.qP k) * (uP * C.qM k) = (uP * uM) * (C.qP k * C.qM k) := by ring
          _ = C.qP k * C.qM k := by rw [hu_prod, one_mul]
      hr_sum := C.hr_sum
      hKin := by
        rw [← C.hKin]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (uM * C.vP k) * (uP * C.vM k) = (uP * uM) * (C.vP k * C.vM k) := by ring
          _ = C.vP k * C.vM k := by rw [hu_prod, one_mul]
      hAng := by
        rw [← C.hAng]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (uM * C.qP k) * (uP * C.vM k) - (uP * C.qM k) * (uM * C.vP k)
            = (uP * uM) * (C.qP k * C.vM k - C.qM k * C.vP k) := by ring
          _ = _ := by rw [hu_prod, one_mul]
      hvP_eq := fun k => by
        rw [C.hvP_eq k]
        dsimp [covDeriv, i_ω']
        rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination -C.τ_inv * C.qP k * uM * hu_deriv +
          C.τ_inv * C.qP k * derivLaurent uM * hu_prod
      hvM_eq := fun k => by
        rw [C.hvM_eq k]
        dsimp [covDeriv, i_ω']
        rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination C.τ_inv * C.qM k * derivLaurent uP * hu_prod
      haccP_eq := fun k => by
        have h1 : covDeriv C.τ_inv i_ω' (uM * C.vP k) =
            uM * covDeriv C.τ_inv C.i_ω (C.vP k) := by
          dsimp [covDeriv, i_ω']
          rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]
          linear_combination C.τ_inv * C.vP k * uM * hu_deriv -
            C.τ_inv * C.vP k * derivLaurent uM * hu_prod
        rw [h1, C.haccP_eq k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      haccM_eq := fun k => by
        have h1 : covDeriv C.τ_inv (-i_ω') (uP * C.vM k) =
            uP * covDeriv C.τ_inv (-C.i_ω) (C.vM k) := by
          dsimp [covDeriv, i_ω']
          rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]
          linear_combination -C.τ_inv * C.vM k * derivLaurent uP * hu_prod
        rw [h1, C.haccM_eq k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

lemma reorient_qP_sub {i0 i3 : Fin 4} (hne : i0 ≠ i3) :
    (C.reorient hne).qP i3 - (C.reorient hne).qP i0 = C.dM i0 i3 := by
  change ((C.qM i3 - C.qM i0) * C.rM i0 i3) * C.qP i3 -
      ((C.qM i3 - C.qM i0) * C.rM i0 i3) * C.qP i0 = C.dM i0 i3
  calc ((C.qM i3 - C.qM i0) * C.rM i0 i3) * C.qP i3 -
          ((C.qM i3 - C.qM i0) * C.rM i0 i3) * C.qP i0
      = ((C.qP i3 - C.qP i0) * (C.qM i3 - C.qM i0)) * C.rM i0 i3 := by ring
    _ = C.dM i0 i3 * (C.dM i0 i3 * C.rM i0 i3) := by rw [← C.hd_sq i0 i3]; ring
    _ = C.dM i0 i3 := by rw [C.hdr_inv hne, mul_one]

lemma reorient_qM_sub {i0 i3 : Fin 4} (hne : i0 ≠ i3) :
    (C.reorient hne).qM i3 - (C.reorient hne).qM i0 = C.dM i0 i3 := by
  change ((C.qP i3 - C.qP i0) * C.rM i0 i3) * C.qM i3 -
      ((C.qP i3 - C.qP i0) * C.rM i0 i3) * C.qM i0 = C.dM i0 i3
  calc ((C.qP i3 - C.qP i0) * C.rM i0 i3) * C.qM i3 -
          ((C.qP i3 - C.qP i0) * C.rM i0 i3) * C.qM i0
      = ((C.qP i3 - C.qP i0) * (C.qM i3 - C.qM i0)) * C.rM i0 i3 := by ring
    _ = C.dM i0 i3 * (C.dM i0 i3 * C.rM i0 i3) := by rw [← C.hd_sq i0 i3]; ring
    _ = C.dM i0 i3 := by rw [C.hdr_inv hne, mul_one]

lemma reorient_dM {i0 i3 : Fin 4} (hne : i0 ≠ i3) :
    (C.reorient hne).dM = C.dM := rfl

lemma reorient_rM {i0 i3 : Fin 4} (hne : i0 ≠ i3) :
    (C.reorient hne).rM = C.rM := rfl

lemma reorient_τ_inv {i0 i3 : Fin 4} (hne : i0 ≠ i3) :
    (C.reorient hne).τ_inv = C.τ_inv := rfl

end CovariantCircularArc

/-- Instantiates a `CovariantCircularArc κ` from any `A : LaurentPhaseArc κ` (`0 sorry`). -/
noncomputable def LaurentPhaseArc.toCovariant
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ) :
    CovariantCircularArc κ where
  U0 := A.U0
  L0 := A.L0
  hU0_sq := A.hU0_sq
  hUL_pos := A.hUL_pos
  τ_inv := A.τ_inv
  hτ_ne := A.hτ_ne
  i_sign := A.iC
  hi_sq := A.iC_sq
  hi_ord := orderTop_C_nonneg _
  i_ω := A.iC * A.ω
  qP := A.pPlus
  qM := A.pMinus
  vP := A.vPlus
  vM := A.vMinus
  dM := fun i j => if i = j then 0 else A.d (edgeOfPair i j)
  rM := fun i j => if i = j then 0 else A.r (edgeOfPair i j)
  hd_diag := fun i => by simp
  hr_diag := fun i => by simp
  hd_comm := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  hr_comm := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  hdr_inv := fun {i j} hij => by
    simp only [hij, ↓reduceIte]
    exact A.d_mul_r (edgeOfPair i j)
  hd_sq := fun i j => by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, A.d_sq]
      exact (A.ZMat_eq_Z_edgeOfPair hij).symm
  hsum_qP := A.sum_pPlus
  hsum_qM := A.sum_pMinus
  hinertia := A.sum_pPlus_mul_pMinus
  hr_sum := by
    rw [← A.hr_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    fin_cases e <;> rfl
  hKin := A.sum_vPlus_mul_vMinus
  hAng := A.sum_pPlus_vMinus_sub_pMinus_vPlus
  hvP_eq := fun i => by
    dsimp [covDeriv, LaurentPhaseArc.Dt] at *
    exact A.vPlus_eq i
  hvM_eq := fun i => by
    dsimp [covDeriv]
    rw [neg_mul]
    simpa [LaurentPhaseArc.Dt, sub_eq_add_neg] using A.vMinus_eq i
  haccP_eq := fun i => by
    have h := A.Dt_vPlus_eq i
    dsimp [covDeriv, LaurentPhaseArc.Dt] at h ⊢
    rw [h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte, A.rMat_eq_r_edgeOfPair hij]
  haccM_eq := fun i => by
    have h := A.Dt_vMinus_eq i
    dsimp [covDeriv, LaurentPhaseArc.Dt] at h ⊢
    rw [neg_mul, ← sub_eq_add_neg, h]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte, A.rMat_eq_r_edgeOfPair hij]

/-! ### Finite `K₄` Edge-Mask Canonicalization up to `Equiv.Perm (Fin 4)` (`0 sorry`) -/

/-- Explicit list of all 24 permutations of `Fin 4` for fast kernel `decide` canonicalization. -/
def allPerms4 : List (Equiv.Perm (Fin 4)) :=
  let s01 := Equiv.swap (0 : Fin 4) 1
  let s02 := Equiv.swap (0 : Fin 4) 2
  let s03 := Equiv.swap (0 : Fin 4) 3
  let s12 := Equiv.swap (1 : Fin 4) 2
  let s13 := Equiv.swap (1 : Fin 4) 3
  let s23 := Equiv.swap (2 : Fin 4) 3
  let base6 : List (Equiv.Perm (Fin 4)) :=
    [Equiv.refl _, s12, s13, s23, s12.trans s23, s23.trans s12]
  base6 ++ base6.map (s01.trans ·) ++ base6.map (s02.trans ·) ++ base6.map (s03.trans ·)

def maskOfCode (code : Fin 64) (e : Fin 6) : Bool :=
  Nat.testBit code.1 e.1

def codeOfMask (mask : Fin 6 → Bool) : Fin 64 :=
  ⟨(if mask 0 then 1 else 0) +
   (if mask 1 then 2 else 0) +
   (if mask 2 then 4 else 0) +
   (if mask 3 then 8 else 0) +
   (if mask 4 then 16 else 0) +
   (if mask 5 then 32 else 0), by
    cases mask 0 <;> cases mask 1 <;> cases mask 2 <;>
      cases mask 3 <;> cases mask 4 <;> cases mask 5 <;> decide⟩

lemma maskOfCode_codeOfMask (mask : Fin 6 → Bool) (e : Fin 6) :
    maskOfCode (codeOfMask mask) e = mask e := by
  revert e
  cases hm0 : mask 0 <;> cases hm1 : mask 1 <;> cases hm2 : mask 2 <;>
    cases hm3 : mask 3 <;> cases hm4 : mask 4 <;> cases hm5 : mask 5 <;>
    (intro e; fin_cases e <;>
      (dsimp [codeOfMask, maskOfCode];
       simp only [hm0, hm1, hm2, hm3, hm4, hm5]; decide))

def permEdgeMask (σ : Equiv.Perm (Fin 4)) (mask : Fin 6 → Bool) (e : Fin 6) : Bool :=
  mask (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))

def maskCount (mask : Fin 6 → Bool) : ℕ :=
  (Finset.univ.filter fun e : Fin 6 => mask e = true).card

private lemma code_canon_two :
    ∀ c : Fin 64,
      maskCount (maskOfCode c) = 2 →
      ∃ σ ∈ allPerms4,
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 1)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 5)) := by
  decide

private lemma code_canon_three :
    ∀ c : Fin 64,
      maskCount (maskOfCode c) = 3 →
      ∃ σ ∈ allPerms4,
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 0 ∨ e = 1 ∨ e = 3)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 1 ∨ e = 2 ∨ e = 4)) ∨
        (∀ e : Fin 6, permEdgeMask σ (maskOfCode c) e = decide (e = 2 ∨ e = 4 ∨ e = 5)) := by
  decide

/-- Every 2-edge subset of `K₄` is `S₄`-equivalent to adjacent `{(0,1), (0,2)}` (`e ∈ {0, 1}`)
or complementary `{(0,1), (2,3)}` (`e ∈ {0, 5}`). -/
theorem exists_perm_of_maskCount_eq_two {mask : Fin 6 → Bool} (h2 : maskCount mask = 2) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 1)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 5)) := by
  have heq : maskOfCode (codeOfMask mask) = mask := funext (maskOfCode_codeOfMask mask)
  have hc : maskCount (maskOfCode (codeOfMask mask)) = 2 := by rwa [heq]
  obtain ⟨σ, _, hσ⟩ := code_canon_two (codeOfMask mask) hc
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

/-- Every 3-edge subset of `K₄` is `S₄`-equivalent to triangle `{0, 1, 3}`, path `{1, 2, 4}`,
or star `{2, 4, 5}` (`{(0,3), (1,3), (2,3)}`). -/
theorem exists_perm_of_maskCount_eq_three {mask : Fin 6 → Bool} (h3 : maskCount mask = 3) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 0 ∨ e = 1 ∨ e = 3)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 1 ∨ e = 2 ∨ e = 4)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e = 2 ∨ e = 4 ∨ e = 5)) := by
  have heq : maskOfCode (codeOfMask mask) = mask := funext (maskOfCode_codeOfMask mask)
  have hc : maskCount (maskOfCode (codeOfMask mask)) = 3 := by rwa [heq]
  obtain ⟨σ, _, hσ⟩ := code_canon_three (codeOfMask mask) hc
  rw [heq] at hσ
  exact ⟨σ, hσ⟩

/-- Every 4-edge subset of `K₄` is `S₄`-equivalent to the complement of `{0, 1}` (adjacent
missing edges `(0,1), (0,2)`) or the complement of `{0, 5}` (complementary missing edges
`(0,1), (2,3)`). -/
theorem exists_perm_of_maskCount_eq_four {mask : Fin 6 → Bool} (h4 : maskCount mask = 4) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e ≠ 0 ∧ e ≠ 1)) ∨
      (∀ e : Fin 6, permEdgeMask σ mask e = decide (e ≠ 0 ∧ e ≠ 5)) := by
  let cmask : Fin 6 → Bool := fun e => !(mask e)
  have hc2 : maskCount cmask = 2 := by
    have hpart : maskCount mask + maskCount cmask = 6 := by
      dsimp [maskCount, cmask]
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 : ∀ e : Fin 6,
          (if mask e = true then 1 else 0) + (if (!mask e) = true then 1 else 0) = 1 := by
        intro e; cases mask e <;> rfl
      simp only [h1, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  obtain ⟨σ, hσ | hσ⟩ := exists_perm_of_maskCount_eq_two hc2
  · refine ⟨σ, Or.inl fun e => ?_⟩
    have h := hσ e
    dsimp [permEdgeMask, cmask] at h ⊢
    revert h; fin_cases e <;> cases mask _ <;> decide
  · refine ⟨σ, Or.inr fun e => ?_⟩
    have h := hσ e
    dsimp [permEdgeMask, cmask] at h ⊢
    revert h; fin_cases e <;> cases mask _ <;> decide

/-! ## 3. Shape-Infinity Reoriented Frame, Section 8.1 Star Theorem, & Sundman Bound (`0 sorry`) -/

namespace CovariantCircularArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (C : CovariantCircularArc κ)

/-- When `(C.dM i0 i3).order = -n` (`n ≥ 1`) is the minimum signed-distance order across all
6 edges (`∀ e, -n ≤ (C.dM (sqDistPair e).1 (sqDistPair e).2).order`), reorienting along `(i0, i3)`
automatically bounds ALL circular coordinates `qP k, qM k` from below by order `-n` (`0 sorry`). -/
theorem reorient_orderTop_ge_neg_maxPole
    {i0 i3 : Fin 4} (hne : i0 ≠ i3) {n : ℤ} (_hn : 1 ≤ n)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (he0 : (C.dM i0 i3).order = -n) :
    let R := C.reorient hne
    (∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop) ∧
    (∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop) := by
  intro R
  have hZ_ge : ∀ a b : Fin 4, a ≠ b → ((-2 * n : ℤ) : WithTop ℤ) ≤ ((R.dM a b) ^ 2).orderTop := by
    intro a b hab
    rw [sq, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hab),
        ← WithTop.coe_add]
    have hm := hmin a b hab
    change -n ≤ (C.dM a b).order at hm
    exact WithTop.coe_le_coe.mpr (by change -2 * n ≤ (C.dM a b).order + (C.dM a b).order; omega)
  have hd0_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM i0 i3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hne), he0]
  have hr0_ge : ((n : ℤ) : WithTop ℤ) ≤ (C.rM i0 i3).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.rM_ne_zero hne),
        (C.order_rM hne).1, he0, neg_neg]
  let Xn : LaurentSeries κ := HahnSeries.single n (1 : κ)
  have hXn_ord : ((n : ℤ) : WithTop ℤ) ≤ Xn.orderTop := by
    dsimp [Xn]; rw [HahnSeries.orderTop_single one_ne_zero]
  let Xn_inv : LaurentSeries κ := HahnSeries.single (-n) (1 : κ)
  have hXn_inv_ord : ((-n : ℤ) : WithTop ℤ) ≤ Xn_inv.orderTop :=
    le_of_eq (HahnSeries.orderTop_single one_ne_zero).symm
  have hXn_mul : Xn_inv * Xn = 1 := by
    dsimp [Xn, Xn_inv]
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
  let ΔP (k : Fin 4) : LaurentSeries κ := R.qP k - R.qP i0
  let ΔM (k : Fin 4) : LaurentSeries κ := R.qM k - R.qM i0
  have hΔ_i3 : ΔP i3 = C.dM i0 i3 ∧ ΔM i3 = C.dM i0 i3 :=
    ⟨C.reorient_qP_sub hne, C.reorient_qM_sub hne⟩
  have hΔ_ge : ∀ k : Fin 4,
      ((-n : ℤ) : WithTop ℤ) ≤ (ΔP k).orderTop ∧ ((-n : ℤ) : WithTop ℤ) ≤ (ΔM k).orderTop := by
    intro k
    by_cases hk0 : k = i0
    · subst hk0; simp [ΔP, ΔM]
    · by_cases hk3 : k = i3
      · subst hk3; rw [hΔ_i3.1, hΔ_i3.2]; exact ⟨hd0_ge, hd0_ge⟩
      · -- Scale `ΔP k` and `ΔM k` by `Xn` so both sum and product have `0 ≤ orderTop`!
        have hprod : (Xn * ΔP k) * (Xn * ΔM k) = Xn ^ 2 * (R.dM i0 k) ^ 2 := by
          rw [R.hd_sq i0 k]; dsimp [ΔP, ΔM]; ring
        have hprod_k3 : (ΔP k - C.dM i0 i3) * (ΔM k - C.dM i0 i3) = (R.dM i3 k) ^ 2 := by
          have h1 : ΔP k - C.dM i0 i3 = ΔP k - ΔP i3 := by rw [hΔ_i3.1]
          have h2 : ΔM k - C.dM i0 i3 = ΔM k - ΔM i3 := by rw [hΔ_i3.2]
          rw [h1, h2, R.hd_sq i3 k]; dsimp [ΔP, ΔM]; ring
        have hsum_d : C.dM i0 i3 * (ΔP k + ΔM k) =
            (R.dM i0 k) ^ 2 + (C.dM i0 i3) ^ 2 - (R.dM i3 k) ^ 2 := by
          rw [← hprod_k3, R.hd_sq i0 k]; dsimp [ΔP, ΔM]; ring
        have hsum_Xn : Xn * ΔP k + Xn * ΔM k =
            Xn * C.rM i0 i3 * ((R.dM i0 k) ^ 2 + (C.dM i0 i3) ^ 2 - (R.dM i3 k) ^ 2) := by
          calc Xn * ΔP k + Xn * ΔM k
              = Xn * ((C.rM i0 i3 * C.dM i0 i3) * (ΔP k + ΔM k)) := by
                rw [mul_comm (C.rM i0 i3), C.hdr_inv hne, one_mul]; ring
            _ = Xn * C.rM i0 i3 * (C.dM i0 i3 * (ΔP k + ΔM k)) := by ring
            _ = _ := by rw [hsum_d]
        have hmul_nn : 0 ≤ ((Xn * ΔP k) * (Xn * ΔM k)).orderTop := by
          change ((0 : ℤ) : WithTop ℤ) ≤ _
          rw [hprod, sq Xn, show (0 : ℤ) = (n + n) + (-2 * n) by omega]
          exact orderTop_mul_ge (orderTop_mul_ge hXn_ord hXn_ord) (hZ_ge i0 k (Ne.symm hk0))
        have hadd_nn : 0 ≤ (Xn * ΔP k + Xn * ΔM k).orderTop := by
          change ((0 : ℤ) : WithTop ℤ) ≤ _
          rw [hsum_Xn, show (0 : ℤ) = (n + n) + (-2 * n) by omega]
          refine orderTop_mul_ge (orderTop_mul_ge hXn_ord hr0_ge) ?_
          exact orderTop_sub_ge
            (orderTop_add_ge (hZ_ge i0 k (Ne.symm hk0)) (hZ_ge i0 i3 hne))
            (hZ_ge i3 k (Ne.symm hk3))
        obtain ⟨ha, hb⟩ := nonneg_orderTop_of_add_and_mul_nonneg hadd_nn hmul_nn
        have hP_eq : ΔP k = Xn_inv * (Xn * ΔP k) := by
          rw [← mul_assoc, hXn_mul, one_mul]
        have hM_eq : ΔM k = Xn_inv * (Xn * ΔM k) := by
          rw [← mul_assoc, hXn_mul, one_mul]
        refine ⟨?_, ?_⟩
        · rw [hP_eq, show (-n : ℤ) = -n + 0 by omega]
          exact orderTop_mul_ge hXn_inv_ord ha
        · rw [hM_eq, show (-n : ℤ) = -n + 0 by omega]
          exact orderTop_mul_ge hXn_inv_ord hb
  -- Recover `R.qP k = ΔP k - (1/4) * ∑ m, ΔP m` and `R.qM k = ΔM k - (1/4) * ∑ m, ΔM m`:
  have hc4 : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
    have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
    rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
  constructor
  · intro k
    have hrel : R.qP k = ΔP k - HahnSeries.C ((4 : κ)⁻¹) * (∑ m : Fin 4, ΔP m) := by
      have hsum_Δ : (∑ m : Fin 4, ΔP m) = -(4 : LaurentSeries κ) * R.qP i0 := by
        dsimp [ΔP]
        rw [Finset.sum_sub_distrib, R.hsum_qP, Finset.sum_const, Finset.card_fin]
        simp
      rw [hsum_Δ]; dsimp [ΔP]
      linear_combination -R.qP i0 * hc4
    rw [hrel]
    refine orderTop_sub_ge (hΔ_ge k).1 ?_
    rw [show (-n : ℤ) = 0 + (-n) by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _)
      (orderTop_sum_ge Finset.univ ΔP (-n) fun m _ => (hΔ_ge m).1)
  · intro k
    have hrel : R.qM k = ΔM k - HahnSeries.C ((4 : κ)⁻¹) * (∑ m : Fin 4, ΔM m) := by
      have hsum_Δ : (∑ m : Fin 4, ΔM m) = -(4 : LaurentSeries κ) * R.qM i0 := by
        dsimp [ΔM]
        rw [Finset.sum_sub_distrib, R.hsum_qM, Finset.sum_const, Finset.card_fin]
        simp
      rw [hsum_Δ]; dsimp [ΔM]
      linear_combination -R.qM i0 * hc4
    rw [hrel]
    refine orderTop_sub_ge (hΔ_ge k).2 ?_
    rw [show (-n : ℤ) = 0 + (-n) by omega]
    exact orderTop_mul_ge (orderTop_C_nonneg _)
      (orderTop_sum_ge Finset.univ ΔM (-n) fun m _ => (hΔ_ge m).2)

/-- Leading order-`(-n)` circular vectors `P_lead, M_lead : Fin 4 → κ` and their fundamental
algebraic invariants (`∑ P_lead = 0`, `∑ M_lead = 0`, `∑ P_lead * M_lead = 0`,
`(P_lead j - P_lead i) * (M_lead j - M_lead i) = ((dM i j)^2).coeff (-2n)`, `0 sorry`). -/
lemma leading_pole_invariants {n : ℤ} (hn : 1 ≤ n)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop) :
    let P := fun k : Fin 4 => (C.qP k).coeff (-n)
    let M := fun k : Fin 4 => (C.qM k).coeff (-n)
    let Z_lead := fun e : Fin 6 => ((C.dM (sqDistPair e).1 (sqDistPair e).2) ^ 2).coeff (-2 * n)
    (∑ k : Fin 4, P k) = 0 ∧
    (∑ k : Fin 4, M k) = 0 ∧
    (∑ k : Fin 4, P k * M k) = 0 ∧
    (∀ i j : Fin 4, (P j - P i) * (M j - M i) = ((C.dM i j) ^ 2).coeff (-2 * n)) ∧
    (∑ e : Fin 6, Z_lead e) = 0 ∧
    Z_lead 0 * (4 * Z_lead 1 * Z_lead 2 - (Z_lead 1 + Z_lead 2 - Z_lead 5) ^ 2) -
      Z_lead 2 * (Z_lead 0 + Z_lead 1 - Z_lead 3) ^ 2 -
      Z_lead 1 * (Z_lead 0 + Z_lead 2 - Z_lead 4) ^ 2 +
      (Z_lead 0 + Z_lead 1 - Z_lead 3) * (Z_lead 0 + Z_lead 2 - Z_lead 4) *
        (Z_lead 1 + Z_lead 2 - Z_lead 5) = 0 := by
  intro P M Z_lead
  have hsumP : (∑ k : Fin 4, P k) = 0 := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (-n)) C.hsum_qP
    rw [Fin.sum_univ_four] at hc ⊢
    simpa [P] using hc
  have hsumM : (∑ k : Fin 4, M k) = 0 := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (-n)) C.hsum_qM
    rw [Fin.sum_univ_four] at hc ⊢
    simpa [M] using hc
  have hIn0 : (∑ k : Fin 4, P k * M k) = 0 := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (-2 * n)) C.hinertia
    have h1_0 : (1 : LaurentSeries κ).coeff (-2 * n) = 0 := by
      change (HahnSeries.single (0 : ℤ) (1 : κ)).coeff (-2 * n) = 0
      exact HahnSeries.coeff_single_of_ne (by omega)
    rw [h1_0, Fin.sum_univ_four] at hc
    simp only [HahnSeries.coeff_add] at hc
    have hmul_k : ∀ k : Fin 4, (C.qP k * C.qM k).coeff (-2 * n) = P k * M k := fun k => by
      rw [show (-2 * n : ℤ) = -n + -n by omega]
      exact coeff_mul_at_sum_orderTop (hP k) (hM k)
    rw [Fin.sum_univ_four, ← hmul_k 0, ← hmul_k 1, ← hmul_k 2, ← hmul_k 3]
    exact hc
  have hPM_Z : ∀ i j : Fin 4, (P j - P i) * (M j - M i) = ((C.dM i j) ^ 2).coeff (-2 * n) := by
    intro i j
    rw [C.hd_sq i j, show (-2 * n : ℤ) = -n + -n by omega,
        coeff_mul_at_sum_orderTop (orderTop_sub_ge (hP j) (hP i)) (orderTop_sub_ge (hM j) (hM i)),
        HahnSeries.coeff_sub, HahnSeries.coeff_sub]
  have hZ_sum0 : (∑ e : Fin 6, Z_lead e) = 0 := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (-2 * n)) C.sum_all_dM_sq
    have h4_0 : (4 : LaurentSeries κ).coeff (-2 * n) = 0 := by
      have h4 : (4 : LaurentSeries κ) = HahnSeries.single 0 (4 : κ) :=
        (map_ofNat HahnSeries.C 4).symm
      rw [h4, HahnSeries.coeff_single_of_ne (by omega)]
    rw [h4_0, Fin.sum_univ_six] at hc
    rw [Fin.sum_univ_six]
    simpa [Z_lead] using hc
  refine ⟨hsumP, hsumM, hIn0, hPM_Z, hZ_sum0, ?_⟩
  have hZE : ∀ e : Fin 6, Z_lead e =
      (P (sqDistPair e).2 - P (sqDistPair e).1) * (M (sqDistPair e).2 - M (sqDistPair e).1) :=
    fun e => (hPM_Z (sqDistPair e).1 (sqDistPair e).2).symm
  simp only [hZE, sqDistPair, Matrix.cons_val]
  ring

omit [Algebra ℂ κ] in
/-- **Section 8.1 Star-Pole Theorem (`saari_equal_mass.tex:4723–4746`, `0 sorry`):**
Three maximal-pole edges can neither form a triangle `{0, 1, 3}` nor a 3-path `{1, 2, 4}`;
therefore up to `Equiv.Perm (Fin 4)` they MUST form the star `{2, 4, 5}` (`{(0,3), (1,3), (2,3)}`). -/
lemma three_max_poles_not_triangle_or_path {Z : Fin 6 → κ}
    (hsum : (∑ e : Fin 6, Z e) = 0)
    (hgram : Z 0 * (4 * Z 1 * Z 2 - (Z 1 + Z 2 - Z 5) ^ 2) -
      Z 2 * (Z 0 + Z 1 - Z 3) ^ 2 -
      Z 1 * (Z 0 + Z 2 - Z 4) ^ 2 +
      (Z 0 + Z 1 - Z 3) * (Z 0 + Z 2 - Z 4) * (Z 1 + Z 2 - Z 5) = 0) :
    ¬(Z 0 ≠ 0 ∧ Z 1 ≠ 0 ∧ Z 3 ≠ 0 ∧ Z 2 = 0 ∧ Z 4 = 0 ∧ Z 5 = 0) ∧
    ¬(Z 1 ≠ 0 ∧ Z 2 ≠ 0 ∧ Z 4 ≠ 0 ∧ Z 0 = 0 ∧ Z 3 = 0 ∧ Z 5 = 0) := by
  rw [Fin.sum_univ_six] at hsum
  constructor
  · rintro ⟨h0, h1, h3, hz2, hz4, hz5⟩
    rw [hz2, hz4, hz5] at hgram
    have hprod : Z 0 * Z 1 * Z 3 = 0 := by linear_combination -hgram
    exact mul_ne_zero (mul_ne_zero h0 h1) h3 hprod
  · rintro ⟨h1, h2, h4, hz0, hz3, hz5⟩
    rw [hz0, hz3, hz5] at hgram hsum
    have hfac : Z 1 * Z 4 * (Z 1 - Z 2 + Z 4) = 0 := by linear_combination -hgram
    have hlin : Z 1 - Z 2 + Z 4 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h1 h4)
    have h2z : (2 : κ) * Z 2 = 0 := by linear_combination hsum - hlin
    exact mul_ne_zero (by norm_num : (2 : κ) ≠ 0) h2 h2z

/-- Potential maximal-pole cancellation (`0 sorry`):
if `s = max_e (d_e).order ≥ 1`, then the leading coefficients at order `-s` of `r_e` sum to `0`
(`∑_{ord(d_e) = s} ((d_e).coeff s)⁻¹ = 0`), so at least two edges have `(d_e).order = s`. -/
lemma sum_inv_leading_max_zero_eq_zero {s : ℤ} (hs : 1 ≤ s)
    (hmax : ∀ e : Fin 6, (C.dM (sqDistPair e).1 (sqDistPair e).2).order ≤ s) :
    (∑ e ∈ Finset.univ.filter
        (fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s),
      ((C.dM (sqDistPair e).1 (sqDistPair e).2).coeff s)⁻¹) = 0 := by
  have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) C.hr_sum
  have hrhs0 : (HahnSeries.C (algebraMap ℂ κ (C.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  rw [hrhs0] at hc
  have hlhs : (∑ e : Fin 6, C.rM (sqDistPair e).1 (sqDistPair e).2).coeff (-s) =
      ∑ e : Fin 6, (C.rM (sqDistPair e).1 (sqDistPair e).2).coeff (-s) := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six]; simp only [HahnSeries.coeff_add]
  rw [hlhs] at hc
  rw [← hc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := sqDistPair_fst_ne_snd e
  obtain ⟨hr_ord, hr_c⟩ := C.order_rM hne
  by_cases he : (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s
  · simp only [he, ↓reduceIte]
    rw [he] at hr_c
    exact hr_c.symm
  · simp only [he, ↓reduceIte]
    have hlt_s : (C.dM (sqDistPair e).1 (sqDistPair e).2).order < s :=
      lt_of_le_of_ne (hmax e) he
    have hr_ge : ((-(C.dM (sqDistPair e).1 (sqDistPair e).2).order : ℤ) :
        WithTop ℤ) ≤ (C.rM (sqDistPair e).1 (sqDistPair e).2).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.rM_ne_zero hne), hr_ord]
    refine (HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le ?_ hr_ge)).symm
    exact WithTop.coe_lt_coe.mpr (by omega)

/-- **Sundman Angular & Time-Pole Bound (`saari_equal_mass.tex:4876–4895`, `0 sorry`):**
In any leading-`-n` frame (`n ≥ 1`, `∀ k, -n ≤ (qP k).orderTop`, `∀ k, -n ≤ (qM k).orderTop`),
if there exists ANY nonzero Laurent series `W` of order `-m` (`0 ≤ m ≤ n`) and sign `ε ∈ {1, -1}`
(`i_ω' = i_ω` or `-i_ω`) whose second covariant derivative `covDeriv τ_inv i_ω' (covDeriv τ_inv i_ω' W)`
has `orderTop ≥ 2 * n`, then:
1. `C.τ_inv.order ≤ n`, and
2. `((-1 : ℤ) : WithTop ℤ) ≤ (C.i_ω * C.τ_inv⁻¹).orderTop` (the angular differential has at most
   a simple pole!). -/
theorem sundman_angular_bound_of_weak_coord
    {n m : ℤ} (hn : 1 ≤ n) (hm0 : 0 ≤ m) (hmn : m ≤ n)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop)
    {W i_ω' : LaurentSeries κ} (hW_ne : W ≠ 0) (hW_ord : W.order = -m)
    (hω_choice : i_ω' = C.i_ω ∨ i_ω' = -C.i_ω)
    (hW_weak : ((2 * n : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv i_ω' (covDeriv C.τ_inv i_ω' W)).orderTop) :
    C.τ_inv.order ≤ n ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ (C.i_ω * C.τ_inv⁻¹).orderTop := by
  have hω'_ord_eq : i_ω'.order = C.i_ω.order ∧ (i_ω' ≠ 0 ↔ C.i_ω ≠ 0) := by
    rcases hω_choice with rfl | rfl
    · exact ⟨rfl, Iff.rfl⟩
    · exact ⟨HahnSeries.order_neg, neg_ne_zero⟩
  -- Step 1: `Kz` has `orderTop ≥ -2n - 1` because `(Kz).coeff (-2n - 2) = n^2 * ∑ P_lead * M_lead = 0`!
  obtain ⟨_, _, hIn0, _, _, _⟩ := C.leading_pole_invariants hn hP hM
  have hKz_ge2 : ((-2 * n - 2 : ℤ) : WithTop ℤ) ≤ C.Kz.orderTop := by
    dsimp [Kz]
    refine orderTop_sum_ge Finset.univ _ (-2 * n - 2) fun k _ => ?_
    rw [show (-2 * n - 2 : ℤ) = (-n - 1) + (-n - 1) by omega]
    exact orderTop_mul_ge (orderTop_derivLaurent_ge _ (hP k)) (orderTop_derivLaurent_ge _ (hM k))
  have hKz_c0 : C.Kz.coeff (-2 * n - 2) = 0 := by
    dsimp [Kz]
    rw [Fin.sum_univ_four]
    simp only [HahnSeries.coeff_add]
    have hterm : ∀ k : Fin 4,
        (derivLaurent (C.qP k) * derivLaurent (C.qM k)).coeff (-2 * n - 2) =
          ((-n : ℤ) : κ) ^ 2 * ((C.qP k).coeff (-n) * (C.qM k).coeff (-n)) := fun k => by
      have hidx : (-n - 1 : ℤ) + 1 = -n := by omega
      rw [show (-2 * n - 2 : ℤ) = (-n - 1) + (-n - 1) by omega,
          coeff_mul_at_sum_orderTop (orderTop_derivLaurent_ge _ (hP k))
            (orderTop_derivLaurent_ge _ (hM k)),
          coeff_derivLaurent, coeff_derivLaurent, hidx]
      ring
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    rw [Fin.sum_univ_four] at hIn0
    linear_combination ((-n : ℤ) : κ) ^ 2 * hIn0
  have hKz_ge : ((-2 * n - 1 : ℤ) : WithTop ℤ) ≤ C.Kz.orderTop := by
    have h1 := succ_le_orderTop_of_coeff_eq_zero hKz_ge2 hKz_c0
    rwa [show (-2 * n - 2 + 1 : ℤ) = -2 * n - 1 by omega] at h1
  -- Step 2: Anytime `C.i_ω ≠ 0` and `C.i_ω.order < C.τ_inv.order - 1`, Regime 1 on `W` gives
  -- `-m + 2 * C.i_ω.order ≥ 2 * n`, i.e., `2 * C.i_ω.order ≥ 2 * n + m`!
  have hRegime1_impossible : ∀ (hω_ne : C.i_ω ≠ 0),
      C.i_ω.order < C.τ_inv.order - 1 → 2 * n + m ≤ 2 * C.i_ω.order := by
    intro hω_ne hlt
    have hω'_ne : i_ω' ≠ 0 := hω'_ord_eq.2.mpr hω_ne
    have hlt' : i_ω'.order < C.τ_inv.order - 1 := by rwa [hω'_ord_eq.1]
    obtain ⟨hg_ne, hg_ord, _⟩ := order_covDeriv_sq_of_lt C.hτ_ne hω'_ne hW_ne hlt'
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, WithTop.coe_le_coe,
        hg_ord, hW_ord, hω'_ord_eq.1] at hW_weak
    omega
  -- Step 3: Prove `C.τ_inv.order ≤ n`:
  have hk_le_n : C.τ_inv.order ≤ n := by
    by_contra hk_gt
    push Not at hk_gt
    let k := C.τ_inv.order
    have hk_ge : n + 1 ≤ k := by dsimp [k]; omega
    -- From `sundman_id`, `(Kz + (1/4) Az^2)` has order `-2k ≤ -2n - 2 < -2n - 1 ≤ Kz.orderTop`!
    have hUL_ne : algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mpr
        (Complex.ofReal_ne_zero.mpr C.hUL_pos.ne')
    have hSun := C.sundman_id
    let H := C.Kz + HahnSeries.C ((4 : κ)⁻¹) * (C.Az) ^ 2
    have hH_ne : H ≠ 0 := fun h0 => by
      dsimp [H] at h0; rw [h0, mul_zero] at hSun
      have hc := congrArg (fun s : LaurentSeries κ => s.coeff 0) hSun
      rw [HahnSeries.coeff_zero, HahnSeries.C_apply, HahnSeries.coeff_single_same] at hc
      exact hUL_ne hc.symm
    have hH_ord : H.order = -2 * k := by
      have ho := congrArg HahnSeries.orderTop hSun
      have hUL_ord :
          (HahnSeries.C (algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ)) : LaurentSeries κ).orderTop =
            0 := by
        rw [HahnSeries.C_apply, HahnSeries.orderTop_single hUL_ne]; rfl
      rw [HahnSeries.orderTop_mul, sq (C.τ_inv), HahnSeries.orderTop_mul, hUL_ord,
          ← HahnSeries.order_eq_orderTop_of_ne_zero C.hτ_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hH_ne] at ho
      have hz : k + k + H.order = 0 := by exact_mod_cast ho
      omega
    -- Extract coefficient `0` of `sundman_id` using `((1/2) * τ_inv * Az)`:
    let B : LaurentSeries κ := HahnSeries.C ((2 : κ)⁻¹) * (C.τ_inv * C.Az)
    have hτ2_Kz_ge : ((1 : ℤ) : WithTop ℤ) ≤ ((C.τ_inv) ^ 2 * C.Kz).orderTop := by
      have hτ_ge : ((k : ℤ) : WithTop ℤ) ≤ C.τ_inv.orderTop := by
        dsimp [k]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero C.hτ_ne]
      refine le_trans ?_ (orderTop_mul_ge (by
        rw [sq]; exact orderTop_mul_ge hτ_ge hτ_ge) hKz_ge)
      exact WithTop.coe_le_coe.mpr (by omega)
    have hB_sq_eq : B ^ 2 =
        HahnSeries.C (algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ)) - (C.τ_inv) ^ 2 * C.Kz := by
      have hc24 : (HahnSeries.C ((2 : κ)⁻¹) : LaurentSeries κ) ^ 2 = HahnSeries.C ((4 : κ)⁻¹) := by
        rw [← map_pow]; congr 1; norm_num
      dsimp [B]
      linear_combination hSun + ((C.τ_inv) ^ 2 * (C.Az) ^ 2) * hc24
    have hB_nn : ((0 : ℤ) : WithTop ℤ) ≤ B.orderTop := by
      have hB2_nn : ((0 : ℤ) : WithTop ℤ) ≤ (B ^ 2).orderTop := by
        rw [hB_sq_eq]
        exact orderTop_sub_ge (orderTop_C_nonneg _)
          (le_trans (WithTop.coe_le_coe.mpr (by omega)) hτ2_Kz_ge)
      by_contra hlt
      push Not at hlt
      cases hb : B.orderTop with
      | top => rw [hb] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe mb =>
        rw [hb] at hlt
        have hmb : mb < 0 := WithTop.coe_lt_coe.mp hlt
        rw [sq, HahnSeries.orderTop_mul, hb, ← WithTop.coe_add] at hB2_nn
        have : 0 ≤ mb + mb := WithTop.coe_le_coe.mp hB2_nn
        omega
    have hB_c0_sq : (B.coeff 0) ^ 2 = algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ) := by
      have hc := congrArg (fun s : LaurentSeries κ => s.coeff 0) hB_sq_eq
      have hB2_c : (B ^ 2).coeff 0 = (B.coeff 0) ^ 2 := by
        have hcm := coeff_mul_at_sum_orderTop hB_nn hB_nn
        rw [add_zero] at hcm
        rw [sq, hcm, sq]
      have hKz_0 : ((C.τ_inv) ^ 2 * C.Kz).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hτ2_Kz_ge)
      rw [hB2_c, HahnSeries.coeff_sub, hKz_0, sub_zero, HahnSeries.C_apply,
          HahnSeries.coeff_single_same] at hc
      exact hc
    -- Express `C.i_ω = B + C.i_sign * C(L0)`:
    have hω_B : C.i_ω = B + C.i_sign * HahnSeries.C (algebraMap ℂ κ (C.L0 : ℂ)) := by
      have hc2 : HahnSeries.C ((2 : κ)⁻¹) * (2 : LaurentSeries κ) = 1 := by
        have h2 : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) := (map_ofNat HahnSeries.C 2).symm
        rw [h2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : κ) ≠ 0), map_one]
      apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
      dsimp [B]
      linear_combination C.ang_rel - (C.τ_inv * C.Az) * hc2
    have hω_nn : ((0 : ℤ) : WithTop ℤ) ≤ C.i_ω.orderTop := by
      rw [hω_B]
      refine orderTop_add_ge hB_nn ?_
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge C.hi_ord (orderTop_C_nonneg _)
    -- Check `C.i_ω.coeff 0 ≠ 0` (otherwise `(C.i_ω.coeff 0) = 0` forces `U0 = 0`!):
    have hω_c0_ne : C.i_ω.coeff 0 ≠ 0 := by
      intro h0
      have his_c0 : (C.i_sign.coeff 0) ^ 2 = -1 := by
        have hc := congrArg (fun s : LaurentSeries κ => s.coeff 0) C.hi_sq
        have hcm := coeff_mul_at_sum_orderTop C.hi_ord C.hi_ord
        rw [add_zero] at hcm
        rw [sq, hcm, ← sq] at hc
        have hn1 : (-1 : LaurentSeries κ).coeff 0 = -1 := by
          change (-(HahnSeries.single (0 : ℤ) (1 : κ))).coeff 0 = -1
          rw [HahnSeries.coeff_neg, HahnSeries.coeff_single_same]
        rwa [hn1] at hc
      have hω_c0 : C.i_ω.coeff 0 = B.coeff 0 +
          C.i_sign.coeff 0 * algebraMap ℂ κ (C.L0 : ℂ) := by
        rw [hω_B, HahnSeries.coeff_add]
        congr 1
        have hcm := coeff_mul_at_sum_orderTop C.hi_ord
          (orderTop_C_nonneg (algebraMap ℂ κ (C.L0 : ℂ)))
        rw [add_zero] at hcm
        rw [hcm, HahnSeries.C_apply, HahnSeries.coeff_single_same]
      rw [h0] at hω_c0
      have hB_eq : B.coeff 0 = -(C.i_sign.coeff 0 * algebraMap ℂ κ (C.L0 : ℂ)) := by
        linear_combination -hω_c0
      have hsq : (B.coeff 0) ^ 2 = -(algebraMap ℂ κ (C.L0 : ℂ)) ^ 2 := by
        rw [hB_eq]; linear_combination (algebraMap ℂ κ (C.L0 : ℂ)) ^ 2 * his_c0
      rw [hB_c0_sq] at hsq
      have hU0_zero : algebraMap ℂ κ (C.U0 : ℂ) = 0 := by
        have hsp : algebraMap ℂ κ ((C.U0 - C.L0 ^ 2 : ℝ) : ℂ) =
            algebraMap ℂ κ (C.U0 : ℂ) - (algebraMap ℂ κ (C.L0 : ℂ)) ^ 2 := by
          simp only [Complex.ofReal_sub, Complex.ofReal_pow, map_sub, map_pow]
        rw [hsp] at hsq
        linear_combination hsq
      have hU0_r : C.U0 = 0 :=
        Complex.ofReal_eq_zero.mp ((map_eq_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mp hU0_zero)
      nlinarith [C.hU0_sq]
    obtain ⟨hω_ne, hω_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hω_nn, hω_c0_ne⟩
    have hlt : C.i_ω.order < C.τ_inv.order - 1 := by
      rw [hω_ord0]; change 0 < k - 1; omega
    have hge_2n := hRegime1_impossible hω_ne hlt
    rw [hω_ord0] at hge_2n
    omega
  -- Step 4: Now `C.τ_inv.order ≤ n`; prove `-1 ≤ (C.i_ω * C.τ_inv⁻¹).orderTop`:
  refine ⟨hk_le_n, ?_⟩
  by_cases hω0 : C.i_ω = 0
  · rw [hω0, zero_mul]; simp
  · have hge_k1 : C.τ_inv.order - 1 ≤ C.i_ω.order := by
      by_contra hlt
      push Not at hlt
      have h2 := hRegime1_impossible hω0 hlt
      omega
    obtain ⟨hinv_ord, _⟩ := order_inv_laurent C.hτ_ne
    have hprod_ne : C.i_ω * C.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero C.hτ_ne)
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hprod_ne,
        HahnSeries.order_mul hω0 (inv_ne_zero C.hτ_ne), hinv_ord, WithTop.coe_le_coe]
    omega

end CovariantCircularArc

end Saari.EqualMass
