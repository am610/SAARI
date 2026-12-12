import Saari.EqualMassDimOne.LocalBase
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Equal-Mass (`d = 1 & 2`): Formal Time-Uniformizer Normalization, Root-Time Deflation, & Complementary Half-Order Pair Classification (`0 sorry`)

Polymorphic over `{κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]` (with `[IsAlgClosed κ]` for root
extraction in `exists_normalizedTime`), providing:
1. **`FiniteInertialLaurentModel.IsNormalizedTime` & `exists_normalizedTime` (`0 sorry`):**
   Using formal power-series `m_t`-th root extraction (`expZeroPS` + `IsAlgClosed.exists_pow_nat_eq`)
   and compositional inversion (`PowerSeries.substInvOfIsUnit`, `PowerSeries.derivative_subst`,
   `IsFractionRing.algEquivOfAlgEquiv`), reparametrizes any `M : FiniteInertialLaurentModel κ` into
   `M' : FiniteInertialLaurentModel κ` with exact monomial time differential
   `M'.τ_inv = HahnSeries.single (1 - M.m_t) (((M.m_t : ℤ) : κ)⁻¹)`, preserving `U0, L0, m_t`,
   all edge orders `(d e).order`, all circular orders `(qP j - qP i).order`, `(qM j - qM i).order`,
   and all `z = 0` values `.coeff 0`.
2. **Exact Monomial Physical-Time Derivative Calculus (`coeff_Dt`, `coeff_Dt_sq`, `0 sorry`):**
   Under `M.IsNormalizedTime`, `(M.Dt f).coeff n` and `(M.Dt (M.Dt f)).coeff n` are exact one-term
   monomial shifts for every `n : ℤ`.
3. **Root-Time Divisibility & Deflation (`exists_deflatedTime`, `0 sorry`):**
   Using `HahnSeries.embDomainAlgHom`, deflates any normalized model whose coordinates vanish off
   multiples of `k ≥ 1` (`k ∣ m_t` and `k ∣ (d e).order`) by `z^k ↦ X`, dividing `m_t` and all
   `(d e).order` by `k` (`k ↦ 1`).
4. **Complementary Half-Order Pair Classification (`two_zeros_complementary_half_order`, `0 sorry`):**
   Proves `saari_equal_mass.tex` Section 4.1 (`sec:d2-transverse-divisor`) and Section 7:
   any `FiniteInertialLaurentModel κ` with `∀ e, 0 ≤ (d e).order` and `1 ≤ maskCount ≤ 2`
   has `maskCount = 2`, `S₄`-reduces to complementary nontrue edges `{0, 5}` of common order `k ≥ 1`
   with `m_t = 2 * k`, satisfies `0 ≤ (r 0 + r 5).orderTop`, and under `exists_normalizedTime` satisfies
   `(r 0 + r 5).coeff 0 = -(16 : κ) * ((3 : κ) * β ^ 4)⁻¹` (`β := (d 0).coeff k ≠ 0`) and is
   analytic in `τ = z^k = √t` (`coeff n = 0` for all `¬(k ∣ n)`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Formal Power-Series Diffeomorphisms & `LaurentSeries κ` Automorphisms (`0 sorry`) -/

lemma derivPS_eq_derivative {κ : Type*} [Field κ] (f : PowerSeries κ) :
    derivPS f = PowerSeries.derivative f := by
  ext n
  rw [coeff_derivPS, PowerSeries.coeff_derivative]
  push_cast; ring

private lemma derivPS_X_pow_pos {κ : Type*} [Field κ] {m : ℕ} (hm : 1 ≤ m) :
    derivPS ((PowerSeries.X : PowerSeries κ) ^ m) =
      PowerSeries.C ((m : ℕ) : κ) * PowerSeries.X ^ (m - 1) := by
  ext n
  rw [coeff_derivPS, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h : n + 1 = m
  · have h2 : n = m - 1 := by omega
    subst h2
    simp only [h, ↓reduceIte]
  · have h2 : n ≠ m - 1 := by omega
    simp only [h, h2, ↓reduceIte, mul_zero]

/-- `κ`-algebra automorphism `f ↦ f.subst ψ` of `PowerSeries κ` associated to `P : PowerSeries κ`
with `P.constantCoeff = 0` and `P.coeff 1 ≠ 0`, where `ψ := P.substInvOfIsUnit _`. -/
noncomputable def psSubstAlgEquiv {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0) :
    PowerSeries κ ≃ₐ[κ] PowerSeries κ :=
  let hP1u : IsUnit (PowerSeries.coeff 1 P) := isUnit_iff_ne_zero.mpr hP1
  let ψ : PowerSeries κ := P.substInvOfIsUnit hP1u
  let hP_hs : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
  let hψ_hs : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.substInvOfIsUnit P hP1u
  AlgEquiv.ofAlgHom
    (PowerSeries.substAlgHom (R := κ) hψ_hs)
    (PowerSeries.substAlgHom (R := κ) hP_hs)
    (by
      ext1 f
      simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply hP_hs hψ_hs f,
          P.subst_substInvOfIsUnit_right hP0 hP1u, PowerSeries.X_subst])
    (by
      ext1 f
      simp only [AlgHom.comp_apply, AlgHom.id_apply, PowerSeries.coe_substAlgHom]
      rw [PowerSeries.subst_comp_subst_apply hψ_hs hP_hs f,
          P.subst_substInvOfIsUnit_left hP0 hP1u, PowerSeries.X_subst])

lemma psSubstAlgEquiv_apply {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (f : PowerSeries κ) :
    psSubstAlgEquiv P hP0 hP1 f =
      f.subst (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1)) := by
  simp only [psSubstAlgEquiv, AlgEquiv.ofAlgHom_apply, PowerSeries.coe_substAlgHom]

lemma psSubstAlgEquiv_constantCoeff {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (f : PowerSeries κ) :
    (psSubstAlgEquiv P hP0 hP1 f).constantCoeff = f.constantCoeff := by
  rw [psSubstAlgEquiv_apply]
  have hψ0 : (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1)).constantCoeff = 0 :=
    P.constantCoeff_substInvOfIsUnit _
  have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := κ) hψ0 f
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hc
  exact hc

lemma derivPS_psSubstAlgEquiv {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (f : PowerSeries κ) :
    derivPS (psSubstAlgEquiv P hP0 hP1 f) =
      psSubstAlgEquiv P hP0 hP1 (derivPS f) *
        derivPS (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1)) := by
  have hψ_hs : PowerSeries.HasSubst (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1)) :=
    PowerSeries.HasSubst.substInvOfIsUnit P _
  rw [psSubstAlgEquiv_apply, psSubstAlgEquiv_apply,
      derivPS_eq_derivative, derivPS_eq_derivative f,
      derivPS_eq_derivative (P.substInvOfIsUnit _)]
  exact PowerSeries.derivative_subst hψ_hs

/-- Lift of `psSubstAlgEquiv P hP0 hP1` to `LaurentSeries κ ≃ₐ[κ] LaurentSeries κ`. -/
noncomputable def laurentSubstAlgEquiv {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0) :
    LaurentSeries κ ≃ₐ[κ] LaurentSeries κ :=
  let e := fracPSToLaurentAlgEquiv (κ := κ)
  let F : FractionRing (PowerSeries κ) ≃ₐ[κ] FractionRing (PowerSeries κ) :=
    IsFractionRing.algEquivOfAlgEquiv (psSubstAlgEquiv P hP0 hP1)
  e.symm.trans (F.trans e)

lemma laurentSubstAlgEquiv_ofPowerSeries {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (g : PowerSeries κ) :
    laurentSubstAlgEquiv P hP0 hP1 (HahnSeries.ofPowerSeries ℤ κ g) =
      HahnSeries.ofPowerSeries ℤ κ (psSubstAlgEquiv P hP0 hP1 g) := by
  dsimp [laurentSubstAlgEquiv]
  rw [← fracPSToLaurentAlgEquiv_algebraMap g, AlgEquiv.symm_apply_apply,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap, fracPSToLaurentAlgEquiv_algebraMap]

lemma laurentSubstAlgEquiv_C {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0) (c : κ) :
    laurentSubstAlgEquiv P hP0 hP1 (HahnSeries.C c) = HahnSeries.C c := by
  have hC : psSubstAlgEquiv P hP0 hP1 (PowerSeries.C c) = PowerSeries.C c :=
    AlgEquiv.commutes (psSubstAlgEquiv P hP0 hP1) c
  rw [← HahnSeries.ofPowerSeries_C (Γ := ℤ) c, laurentSubstAlgEquiv_ofPowerSeries, hC]

private lemma exists_laurentSubstAlgEquiv_spec {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0) :
    ∃ (S_PS : PowerSeries κ ≃ₐ[κ] PowerSeries κ) (Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ),
      (∀ f : PowerSeries κ,
        S_PS f = f.subst (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1))) ∧
      (∀ f : PowerSeries κ, (S_PS f).constantCoeff = f.constantCoeff) ∧
      (∀ f : PowerSeries κ,
        derivPS (S_PS f) =
          S_PS (derivPS f) * derivPS (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1))) ∧
      (∀ g : PowerSeries κ,
        Φ (HahnSeries.ofPowerSeries ℤ κ g) = HahnSeries.ofPowerSeries ℤ κ (S_PS g)) ∧
      (∀ c : κ, Φ (HahnSeries.C c) = HahnSeries.C c) :=
  ⟨psSubstAlgEquiv P hP0 hP1, laurentSubstAlgEquiv P hP0 hP1,
    psSubstAlgEquiv_apply P hP0 hP1,
    psSubstAlgEquiv_constantCoeff P hP0 hP1,
    derivPS_psSubstAlgEquiv P hP0 hP1,
    laurentSubstAlgEquiv_ofPowerSeries P hP0 hP1,
    laurentSubstAlgEquiv_C P hP0 hP1⟩

private lemma substAlgEquiv_orderTop_and_coeff_zero {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (S_PS : PowerSeries κ ≃ₐ[κ] PowerSeries κ)
    (Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hS_apply : ∀ f : PowerSeries κ,
      S_PS f = f.subst (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1)))
    (hS_c0 : ∀ f : PowerSeries κ, (S_PS f).constantCoeff = f.constantCoeff)
    (hΦ_ofPS : ∀ g : PowerSeries κ,
      Φ (HahnSeries.ofPowerSeries ℤ κ g) = HahnSeries.ofPowerSeries ℤ κ (S_PS g)) :
    (∀ f : LaurentSeries κ, (Φ f).order = f.order) ∧
    (∀ f : LaurentSeries κ, (Φ f).orderTop = f.orderTop) ∧
    (∀ f : LaurentSeries κ, ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop → (Φ f).coeff 0 = f.coeff 0) := by
  let hP1u : IsUnit (PowerSeries.coeff 1 P) := isUnit_iff_ne_zero.mpr hP1
  let ψ : PowerSeries κ := P.substInvOfIsUnit hP1u
  have hψ0 : ψ.constantCoeff = 0 := P.constantCoeff_substInvOfIsUnit hP1u
  have hψ1_ne : PowerSeries.coeff 1 ψ ≠ 0 := by
    rw [P.coeff_one_substInvOfIsUnit hP1u]
    exact Units.ne_zero _
  -- Step 1: `Φ` preserves `0 ≤ orderTop` and `.coeff 0` on holomorphic series:
  have hholo : ∀ f : LaurentSeries κ,
      ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ (Φ f).orderTop ∧ (Φ f).coeff 0 = f.coeff 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries f).mp hf
    rw [hΦ_ofPS g]
    refine ⟨(zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩, ?_⟩
    change (HahnSeries.ofPowerSeries ℤ κ (S_PS g)).coeff (0 : ℕ) =
      (HahnSeries.ofPowerSeries ℤ κ g).coeff (0 : ℕ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hS_c0 g
  -- Step 2: `(Φ (single 1 1)).order = 1`:
  have hΦ_X_ord : Φ (HahnSeries.single (1 : ℤ) (1 : κ)) ≠ 0 ∧
      (Φ (HahnSeries.single (1 : ℤ) (1 : κ))).order = 1 := by
    have hX : (HahnSeries.single (1 : ℤ) (1 : κ)) = HahnSeries.ofPowerSeries ℤ κ PowerSeries.X :=
      HahnSeries.ofPowerSeries_X.symm
    have hψ_hs : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.substInvOfIsUnit P hP1u
    have hΦX : Φ (HahnSeries.single (1 : ℤ) (1 : κ)) = HahnSeries.ofPowerSeries ℤ κ ψ := by
      rw [hX, hΦ_ofPS, hS_apply, PowerSeries.subst_X hψ_hs]
    rw [hΦX]
    have hnn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ κ ψ).orderTop :=
      (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨ψ, rfl⟩
    have hc0 : (HahnSeries.ofPowerSeries ℤ κ ψ).coeff 0 = 0 := by
      change (HahnSeries.ofPowerSeries ℤ κ ψ).coeff (0 : ℕ) = 0
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hψ0
    have hc1 : (HahnSeries.ofPowerSeries ℤ κ ψ).coeff 1 ≠ 0 := by
      change (HahnSeries.ofPowerSeries ℤ κ ψ).coeff (1 : ℕ) ≠ 0
      rw [HahnSeries.ofPowerSeries_apply_coeff]; exact hψ1_ne
    exact order_eq_iff_orderTop_and_coeff.mpr ⟨succ_le_orderTop_of_coeff_eq_zero hnn hc0, hc1⟩
  -- Step 3: `zpow` order helper for `g ≠ 0` with `g.order = 1`:
  have hzpow_ord : ∀ (g : LaurentSeries κ), g ≠ 0 → g.order = 1 → ∀ n : ℤ,
      g ^ n ≠ 0 ∧ (g ^ n).order = n := by
    intro g hg_ne hg1
    have hnat : ∀ k : ℕ, g ^ k ≠ 0 ∧ (g ^ k).order = (k : ℤ) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        refine ⟨one_ne_zero, ?_⟩
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.order_single one_ne_zero]
        rfl
      | succ k ih =>
        rw [pow_succ]
        have hne : g ^ k * g ≠ 0 := mul_ne_zero ih.1 hg_ne
        refine ⟨hne, ?_⟩
        have ho := HahnSeries.orderTop_mul (g ^ k) g
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero ih.1,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne,
            ih.2, hg1, ← WithTop.coe_add, WithTop.coe_inj] at ho
        push_cast; exact ho
    intro n
    cases n with
    | ofNat k =>
      change g ^ k ≠ 0 ∧ (g ^ k).order = (k : ℤ)
      exact hnat k
    | negSucc k =>
      rw [zpow_negSucc]
      obtain ⟨hk_ne, hk_ord⟩ := hnat (k + 1)
      refine ⟨inv_ne_zero hk_ne, ?_⟩
      rw [(order_inv_laurent hk_ne).1, hk_ord]
      rfl
  have hX_ord : (HahnSeries.single (1 : ℤ) (1 : κ)) ≠ 0 ∧
      (HahnSeries.single (1 : ℤ) (1 : κ)).order = 1 :=
    ⟨HahnSeries.single_ne_zero one_ne_zero, HahnSeries.order_single one_ne_zero⟩
  have hord_eq : ∀ f : LaurentSeries κ, (Φ f).order = f.order := by
    intro f
    by_cases hf : f = 0
    · rw [hf, map_zero]
    · let n := f.order
      let X1 : LaurentSeries κ := HahnSeries.single (1 : ℤ) (1 : κ)
      let u : LaurentSeries κ := X1 ^ (-n) * f
      obtain ⟨hXn_ne, hXn_ord⟩ := hzpow_ord X1 hX_ord.1 hX_ord.2 n
      obtain ⟨hXmn_ne, hXmn_ord⟩ := hzpow_ord X1 hX_ord.1 hX_ord.2 (-n)
      have hu_ne : u ≠ 0 := mul_ne_zero hXmn_ne hf
      have hu_ord0 : u.order = 0 := by
        have ho := HahnSeries.orderTop_mul (X1 ^ (-n)) f
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hXmn_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
            hXmn_ord, ← WithTop.coe_add, WithTop.coe_inj] at ho
        dsimp only [u]; rw [ho]; dsimp only [n]; omega
      have hu_inv_ord0 : (u⁻¹).order = 0 := by
        rw [(order_inv_laurent hu_ne).1, hu_ord0, neg_zero]
      have hu_nn : ((0 : ℤ) : WithTop ℤ) ≤ u.orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hu_ne, hu_ord0]
      have hu_inv_nn : ((0 : ℤ) : WithTop ℤ) ≤ (u⁻¹).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hu_ne), hu_inv_ord0]
      have hΦu_ne : Φ u ≠ 0 := fun h0 => hu_ne (Φ.injective (h0.trans (map_zero Φ).symm))
      have hΦu_nn : ((0 : ℤ) : WithTop ℤ) ≤ (Φ u).orderTop := (hholo u hu_nn).1
      have hΦu_inv_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((Φ u)⁻¹).orderTop := by
        have hmap_inv : (Φ u)⁻¹ = Φ (u⁻¹) := by
          symm
          apply eq_inv_of_mul_eq_one_right
          rw [← map_mul, mul_inv_cancel₀ hu_ne, map_one]
        rw [hmap_inv]; exact (hholo (u⁻¹) hu_inv_nn).1
      have hΦu_ord0 : (Φ u).order = 0 := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦu_ne, WithTop.coe_le_coe] at hΦu_nn
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hΦu_ne),
            (order_inv_laurent hΦu_ne).1, WithTop.coe_le_coe] at hΦu_inv_nn
        omega
      have hf_decomp : f = X1 ^ n * u := by
        dsimp only [u]
        rw [← mul_assoc, ← zpow_add₀ hX_ord.1, add_neg_cancel, zpow_zero, one_mul]
      have hmap_zpow : Φ (X1 ^ n) = (Φ X1) ^ n := map_zpow₀ Φ.toRingHom X1 n
      obtain ⟨hΦXn_ne, hΦXn_ord⟩ := hzpow_ord (Φ X1) hΦ_X_ord.1 hΦ_X_ord.2 n
      have hΦf_eq : Φ f = (Φ X1) ^ n * Φ u := by
        conv_lhs => rw [hf_decomp]
        rw [map_mul, hmap_zpow]
      have hΦf_ne : Φ f ≠ 0 := by rw [hΦf_eq]; exact mul_ne_zero hΦXn_ne hΦu_ne
      have ho := HahnSeries.orderTop_mul ((Φ X1) ^ n) (Φ u)
      rw [← hΦf_eq, ← HahnSeries.order_eq_orderTop_of_ne_zero hΦf_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hΦXn_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero hΦu_ne,
          hΦXn_ord, hΦu_ord0, ← WithTop.coe_add, add_zero, WithTop.coe_inj] at ho
      exact ho
  refine ⟨hord_eq, fun f => ?_, fun f hf => (hholo f hf).2⟩
  by_cases hf : f = 0
  · rw [hf, map_zero]
  · have hΦf : Φ f ≠ 0 := fun h0 => hf (Φ.injective (h0.trans (map_zero Φ).symm))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hΦf,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hf, hord_eq f]

lemma laurentSubstAlgEquiv_orderTop_and_coeff_zero {κ : Type*} [Field κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0) :
    (∀ f : LaurentSeries κ, (laurentSubstAlgEquiv P hP0 hP1 f).order = f.order) ∧
    (∀ f : LaurentSeries κ, (laurentSubstAlgEquiv P hP0 hP1 f).orderTop = f.orderTop) ∧
    (∀ f : LaurentSeries κ, ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop →
      (laurentSubstAlgEquiv P hP0 hP1 f).coeff 0 = f.coeff 0) :=
  substAlgEquiv_orderTop_and_coeff_zero P hP1
    (psSubstAlgEquiv P hP0 hP1) (laurentSubstAlgEquiv P hP0 hP1)
    (psSubstAlgEquiv_apply P hP0 hP1)
    (psSubstAlgEquiv_constantCoeff P hP0 hP1)
    (laurentSubstAlgEquiv_ofPowerSeries P hP0 hP1)

private lemma derivLaurent_substAlgEquiv {κ : Type*} [Field κ] [CharZero κ]
    (ψ : PowerSeries κ)
    (S_PS : PowerSeries κ ≃ₐ[κ] PowerSeries κ)
    (Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ)
    (hS_deriv : ∀ g : PowerSeries κ, derivPS (S_PS g) = S_PS (derivPS g) * derivPS ψ)
    (hΦ_ofPS : ∀ g : PowerSeries κ,
      Φ (HahnSeries.ofPowerSeries ℤ κ g) = HahnSeries.ofPowerSeries ℤ κ (S_PS g))
    (f : LaurentSeries κ) :
    derivLaurent (Φ f) =
      Φ (derivLaurent f) * HahnSeries.ofPowerSeries ℤ κ (derivPS ψ) := by
  have hofPS : ∀ g : PowerSeries κ,
      derivLaurent (Φ (HahnSeries.ofPowerSeries ℤ κ g)) =
        Φ (derivLaurent (HahnSeries.ofPowerSeries ℤ κ g)) *
          HahnSeries.ofPowerSeries ℤ κ (derivPS ψ) := by
    intro g
    rw [hΦ_ofPS, derivLaurent_ofPowerSeries, hS_deriv, map_mul, ← hΦ_ofPS,
        derivLaurent_ofPowerSeries]
  obtain ⟨⟨g, ⟨_, k, rfl⟩⟩, hfk⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries κ)) f
  dsimp only [LaurentSeries.coe_algebraMap] at hfk
  have hXk_ne : HahnSeries.ofPowerSeries ℤ κ ((PowerSeries.X : PowerSeries κ) ^ k) ≠ 0 := by
    rw [map_pow, HahnSeries.ofPowerSeries_X]
    exact pow_ne_zero k (HahnSeries.single_ne_zero one_ne_zero)
  have hΦXk_ne : Φ (HahnSeries.ofPowerSeries ℤ κ ((PowerSeries.X : PowerSeries κ) ^ k)) ≠ 0 :=
    fun h0 => hXk_ne (Φ.injective (h0.trans (map_zero Φ).symm))
  have h1 := congrArg (fun s => derivLaurent (Φ s)) hfk
  rw [map_mul, derivLaurent.leibniz, smul_eq_mul, smul_eq_mul,
      hofPS ((PowerSeries.X : PowerSeries κ) ^ k), hofPS g] at h1
  have h2 := congrArg Φ (congrArg derivLaurent hfk)
  rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h2
  have hcancel : Φ (HahnSeries.ofPowerSeries ℤ κ ((PowerSeries.X : PowerSeries κ) ^ k)) *
      (derivLaurent (Φ f) -
        Φ (derivLaurent f) * HahnSeries.ofPowerSeries ℤ κ (derivPS ψ)) = 0 := by
    linear_combination h1 - h2 * HahnSeries.ofPowerSeries ℤ κ (derivPS ψ)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hΦXk_ne)

lemma derivLaurent_laurentSubstAlgEquiv {κ : Type*} [Field κ] [CharZero κ]
    (P : PowerSeries κ) (hP0 : P.constantCoeff = 0) (hP1 : PowerSeries.coeff 1 P ≠ 0)
    (f : LaurentSeries κ) :
    derivLaurent (laurentSubstAlgEquiv P hP0 hP1 f) =
      laurentSubstAlgEquiv P hP0 hP1 (derivLaurent f) *
        HahnSeries.ofPowerSeries ℤ κ
          (derivPS (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1))) :=
  derivLaurent_substAlgEquiv
    (P.substInvOfIsUnit (isUnit_iff_ne_zero.mpr hP1))
    (psSubstAlgEquiv P hP0 hP1) (laurentSubstAlgEquiv P hP0 hP1)
    (derivPS_psSubstAlgEquiv P hP0 hP1)
    (laurentSubstAlgEquiv_ofPowerSeries P hP0 hP1) f

/-- Over `[IsAlgClosed κ]`, any `t_PS : PowerSeries κ` with `(ofPowerSeries t_PS).order = m` (`1 ≤ m`)
and nonzero `m`-th coefficient admits `P : PowerSeries κ` with `P.constantCoeff = 0`,
`P.coeff 1 ≠ 0`, and `P ^ m = t_PS` (`0 sorry`). -/
lemma exists_mth_root_powerSeries {κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ]
    (t_PS : PowerSeries κ) {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ j < m, PowerSeries.coeff j t_PS = 0)
    (hcm : PowerSeries.coeff m t_PS ≠ 0) :
    ∃ P : PowerSeries κ,
      P.constantCoeff = 0 ∧ PowerSeries.coeff 1 P ≠ 0 ∧ P ^ m = t_PS := by
  let g : PowerSeries κ := PowerSeries.mk fun n => PowerSeries.coeff (n + m) t_PS
  have ht_eq : t_PS = PowerSeries.X ^ m * g := by
    ext k
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hk : m ≤ k
    · simp only [hk, ↓reduceIte]
      dsimp only [g]
      rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
    · simp only [hk, ↓reduceIte]
      exact hvan k (not_le.mp hk)
  have hg_c0 : g.constantCoeff = PowerSeries.coeff m t_PS := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [g]; rw [PowerSeries.coeff_mk, zero_add]
  let c_m : κ := PowerSeries.coeff m t_PS
  let g1 : PowerSeries κ := PowerSeries.C (c_m⁻¹) * g
  have hg1_c0 : g1.constantCoeff = 1 := by
    dsimp only [g1]; rw [map_mul, PowerSeries.constantCoeff_C, hg_c0, inv_mul_cancel₀ hcm]
  have hg1_inv : g1 * g1⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel g1 (by rw [hg1_c0]; exact one_ne_zero)
  let L_g : PowerSeries κ := intPS (derivPS g1 * g1⁻¹)
  have hL_c0 : L_g.constantCoeff = 0 := constantCoeff_intPS _
  have hnegL_c0 : (-L_g).constantCoeff = 0 := by rw [map_neg, hL_c0, neg_zero]
  have hL_deriv : derivPS L_g = derivPS g1 * g1⁻¹ := derivPS_intPS _
  -- `g1 * expZeroPS (-L_g)` has zero derivative and constant term `1`:
  have hg1_exp : g1 = expZeroPS L_g := by
    have hd0 : derivPS (g1 * expZeroPS (-L_g)) = 0 := by
      rw [derivPS.leibniz, smul_eq_mul, smul_eq_mul,
          derivPS_expZeroPS hnegL_c0, map_neg, hL_deriv]
      calc g1 * (-(derivPS g1 * g1⁻¹) * expZeroPS (-L_g)) + expZeroPS (-L_g) * derivPS g1
          = (-(g1 * g1⁻¹) * derivPS g1 + derivPS g1) * expZeroPS (-L_g) := by ring
        _ = 0 := by rw [hg1_inv]; ring
    have hc1 := eq_C_of_derivPS_eq_zero hd0
    rw [map_mul, hg1_c0, constantCoeff_expZeroPS, mul_one, map_one] at hc1
    calc g1 = g1 * (expZeroPS (-L_g) * expZeroPS L_g) := by
          rw [mul_comm (expZeroPS (-L_g)), expZeroPS_mul_neg hL_c0, mul_one]
      _ = (g1 * expZeroPS (-L_g)) * expZeroPS L_g := by ring
      _ = expZeroPS L_g := by rw [hc1, one_mul]
  -- `u1 := expZeroPS (C (m⁻¹) * L_g)` satisfies `u1 ^ m = g1`:
  let h_scaled : PowerSeries κ := PowerSeries.C (((m : ℕ) : κ)⁻¹) * L_g
  have hhs_c0 : h_scaled.constantCoeff = 0 := by
    dsimp only [h_scaled]; rw [map_mul, hL_c0, mul_zero]
  let u1 : PowerSeries κ := expZeroPS h_scaled
  have hderiv_pow : ∀ k : ℕ,
      derivPS (u1 ^ k) = PowerSeries.C ((k : ℕ) : κ) * derivPS u1 * u1 ^ (k - 1) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, map_zero, zero_mul, zero_mul]
      exact derivPS.map_one_eq_zero
    | succ k ih =>
      cases k with
      | zero =>
        rw [zero_add, pow_one, Nat.sub_self, pow_zero, Nat.cast_one, map_one, one_mul, mul_one]
      | succ j =>
        have hsplit : u1 ^ (j + 2) = u1 * u1 ^ (j + 1) := by ring
        rw [hsplit, derivPS.leibniz, smul_eq_mul, smul_eq_mul, ih]
        simp only [Nat.add_sub_cancel]
        have hcast : PowerSeries.C (((j + 2 : ℕ) : κ)) =
            PowerSeries.C (((j + 1 : ℕ) : κ)) + 1 := by
          rw [← map_one PowerSeries.C, ← map_add]; congr 1; push_cast; ring
        rw [hcast]; ring
  have hu1_deriv : derivPS u1 = PowerSeries.C (((m : ℕ) : κ)⁻¹) * derivPS L_g * u1 := by
    dsimp only [u1]
    rw [derivPS_expZeroPS hhs_c0]
    dsimp only [h_scaled]
    rw [derivPS.leibniz, smul_eq_mul, smul_eq_mul]
    have hdC : derivPS (PowerSeries.C (((m : ℕ) : κ)⁻¹)) = 0 := by
      ext n; rw [coeff_derivPS, PowerSeries.coeff_C]; simp
    rw [hdC, mul_zero, add_zero]
  have hm_ne : ((m : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu1_pow_deriv : derivPS (u1 ^ m) = derivPS L_g * u1 ^ m := by
    rw [hderiv_pow m, hu1_deriv]
    have hpow_join : u1 * u1 ^ (m - 1) = u1 ^ m := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hCm : PowerSeries.C ((m : ℕ) : κ) * PowerSeries.C (((m : ℕ) : κ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm_ne, map_one]
    calc PowerSeries.C ((m : ℕ) : κ) *
            (PowerSeries.C (((m : ℕ) : κ)⁻¹) * derivPS L_g * u1) * u1 ^ (m - 1)
        = (PowerSeries.C ((m : ℕ) : κ) * PowerSeries.C (((m : ℕ) : κ)⁻¹)) *
            derivPS L_g * (u1 * u1 ^ (m - 1)) := by ring
      _ = derivPS L_g * u1 ^ m := by rw [hCm, hpow_join, one_mul]
  have hu1_pow_eq : u1 ^ m = g1 := by
    have hd0 : derivPS (u1 ^ m * expZeroPS (-L_g)) = 0 := by
      rw [derivPS.leibniz, smul_eq_mul, smul_eq_mul, hu1_pow_deriv,
          derivPS_expZeroPS hnegL_c0, map_neg]
      ring
    have hc1 := eq_C_of_derivPS_eq_zero hd0
    rw [map_mul, map_pow, constantCoeff_expZeroPS, one_pow, constantCoeff_expZeroPS,
        mul_one, map_one] at hc1
    rw [hg1_exp]
    calc u1 ^ m = u1 ^ m * (expZeroPS (-L_g) * expZeroPS L_g) := by
          rw [mul_comm (expZeroPS (-L_g)), expZeroPS_mul_neg hL_c0, mul_one]
      _ = (u1 ^ m * expZeroPS (-L_g)) * expZeroPS L_g := by ring
      _ = expZeroPS L_g := by rw [hc1, one_mul]
  obtain ⟨α, hα_pow⟩ := IsAlgClosed.exists_pow_nat_eq c_m (by omega : 0 < m)
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hα_pow; exact hcm hα_pow.symm
  let P : PowerSeries κ := PowerSeries.C α * PowerSeries.X * u1
  have hP0 : P.constantCoeff = 0 := by
    dsimp only [P]; simp
  have hP1 : PowerSeries.coeff 1 P ≠ 0 := by
    have hrew : P = PowerSeries.X ^ 1 * (PowerSeries.C α * u1) := by dsimp only [P]; ring
    rw [hrew, PowerSeries.coeff_X_pow_mul']
    dsimp only [u1]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_C, constantCoeff_expZeroPS, mul_one]
    exact hα_ne
  have hPm : P ^ m = t_PS := by
    have h1 : P ^ m = PowerSeries.C (α ^ m) * PowerSeries.X ^ m * u1 ^ m := by
      dsimp only [P]; rw [map_pow]; ring
    rw [h1, hα_pow, hu1_pow_eq, ht_eq]
    dsimp only [g1]
    have hCc : PowerSeries.C c_m * PowerSeries.C (c_m⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hcm, map_one]
    calc PowerSeries.C c_m * PowerSeries.X ^ m * (PowerSeries.C c_m⁻¹ * g)
        = (PowerSeries.C c_m * PowerSeries.C c_m⁻¹) * (PowerSeries.X ^ m * g) := by ring
      _ = PowerSeries.X ^ m * g := by rw [hCc, one_mul]
  exact ⟨P, hP0, hP1, hPm⟩

/-! ## 2. `FiniteInertialLaurentModel.IsNormalizedTime` & `exists_normalizedTime` (`0 sorry`) -/

namespace FiniteInertialLaurentModel

section NormalizedCalculus

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- A finite inertial Laurent model has normalized monomial time (`t = z^{m_t}`) when
`τ_inv = single (1 - m_t) (m_t⁻¹)`. -/
def IsNormalizedTime (M : FiniteInertialLaurentModel κ) : Prop :=
  M.τ_inv = HahnSeries.single (1 - M.m_t) (((M.m_t : ℤ) : κ)⁻¹)

lemma IsNormalizedTime.perm {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime)
    (σ : Equiv.Perm (Fin 4)) : (M.perm σ).IsNormalizedTime := h

lemma IsNormalizedTime.chiralSwap {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime) :
    M.chiralSwap.IsNormalizedTime := h

lemma IsNormalizedTime.T_0_eq {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime) :
    M.T_0 = (((M.m_t : ℤ) : κ)⁻¹) := by
  dsimp [T_0]; rw [h, HahnSeries.coeff_single_same]

lemma IsNormalizedTime.coeff_Dt {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime)
    (f : LaurentSeries κ) (n : ℤ) :
    (M.Dt f).coeff n =
      ((((M.m_t : ℤ) : κ)⁻¹) * ((n + M.m_t : ℤ) : κ)) * f.coeff (n + M.m_t) := by
  dsimp [Dt]
  rw [h, HahnSeries.coeff_single_mul, coeff_derivLaurent,
      show (n - (1 - M.m_t) + 1 : ℤ) = n + M.m_t by omega]
  ring

lemma IsNormalizedTime.coeff_Dt_sq {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime)
    (f : LaurentSeries κ) (n : ℤ) :
    (M.Dt (M.Dt f)).coeff n =
      (((((M.m_t : ℤ) : κ)⁻¹) ^ 2) * ((n + 2 * M.m_t : ℤ) : κ) * ((n + M.m_t : ℤ) : κ)) *
        f.coeff (n + 2 * M.m_t) := by
  rw [h.coeff_Dt, h.coeff_Dt, show (n + M.m_t + M.m_t : ℤ) = n + 2 * M.m_t by omega]
  ring

lemma IsNormalizedTime.t_L_eq {M : FiniteInertialLaurentModel κ} (h : M.IsNormalizedTime) :
    M.t_L = HahnSeries.single M.m_t 1 := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    have hc0 : M.t_L.coeff 0 = 0 := by
      dsimp [t_L]
      change (HahnSeries.ofPowerSeries ℤ κ (intPS M.dt_dz)).coeff (0 : ℕ) = 0
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff,
          constantCoeff_intPS]
    rw [hc0, HahnSeries.coeff_single_of_ne (by have := M.m_t_ge_one; omega)]
  · have hm_ne : ((M.m_t : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega)
    have hn_ne : ((n : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hDt_c := h.coeff_Dt M.t_L (n - M.m_t)
    rw [show (n - M.m_t + M.m_t : ℤ) = n by omega, M.Dt_t_L,
        ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply] at hDt_c
    by_cases hnm : n = M.m_t
    · subst hnm
      rw [sub_self, HahnSeries.coeff_single_same, inv_mul_cancel₀ hm_ne, one_mul] at hDt_c
      rw [HahnSeries.coeff_single_same, ← hDt_c]
    · rw [HahnSeries.coeff_single_of_ne (by omega)] at hDt_c
      rw [HahnSeries.coeff_single_of_ne hnm]
      exact (mul_eq_zero.mp hDt_c.symm).resolve_left (mul_ne_zero (inv_ne_zero hm_ne) hn_ne)

private lemma ofPowerSeries_C_mul_X_pow {κ : Type*} [Field κ] (c : κ) (k : ℕ) :
    HahnSeries.ofPowerSeries ℤ κ (PowerSeries.C c * PowerSeries.X ^ k) =
      HahnSeries.single (k : ℤ) c := by
  rw [map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X,
      HahnSeries.C_apply, HahnSeries.single_pow, nsmul_one, one_pow,
      HahnSeries.single_mul_single, zero_add, mul_one]

set_option maxHeartbeats 400000 in
/-- **Uniformizer Time-Normalization Theorem (`0 sorry`):**
Over `[IsAlgClosed κ]`, any `M : FiniteInertialLaurentModel κ` admits a `κ`-algebra Laurent
automorphism `Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ` and a reparametrized model
`M' : FiniteInertialLaurentModel κ` satisfying `M'.IsNormalizedTime` and preserving `(U0, L0, m_t)`,
all valuations, and all `z = 0` values. -/
theorem exists_normalizedTime [IsAlgClosed κ] (M : FiniteInertialLaurentModel κ) :
    ∃ (M' : FiniteInertialLaurentModel κ) (Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ),
      M'.IsNormalizedTime ∧
      M'.U0 = M.U0 ∧
      M'.L0 = M.L0 ∧
      M'.m_t = M.m_t ∧
      (∀ f : LaurentSeries κ, (Φ f).order = f.order) ∧
      (∀ f : LaurentSeries κ, (Φ f).orderTop = f.orderTop) ∧
      (∀ f : LaurentSeries κ, ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop → (Φ f).coeff 0 = f.coeff 0) ∧
      (∀ i : Fin 4, M'.qP i = Φ (M.qP i) ∧ M'.qM i = Φ (M.qM i)) ∧
      (∀ e : Fin 6, M'.ZL e = Φ (M.ZL e) ∧ M'.r e = Φ (M.r e) ∧ M'.d e = Φ (M.d e)) := by
  let m : ℕ := M.m_t.toNat
  have hmt_ge1 : 1 ≤ M.m_t := M.m_t_ge_one
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_cast : ((m : ℕ) : ℤ) = M.m_t := Int.toNat_of_nonneg (by omega)
  let t_PS : PowerSeries κ := intPS M.dt_dz
  obtain ⟨ht_ne, ht_ord, ht_bal⟩ := M.order_t_L
  have ht_ge : ((M.m_t : ℤ) : WithTop ℤ) ≤ M.t_L.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ht_ne, ht_ord]
  have hvan : ∀ j < m, PowerSeries.coeff j t_PS = 0 := by
    intro j hj
    have hc : M.t_L.coeff (j : ℤ) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (j : ℤ) < M.m_t)).trans_le ht_ge)
    rwa [show M.t_L = HahnSeries.ofPowerSeries ℤ κ t_PS from rfl,
         HahnSeries.ofPowerSeries_apply_coeff] at hc
  have hcm : PowerSeries.coeff m t_PS ≠ 0 := by
    have hc_ne : M.t_L.coeff M.m_t ≠ 0 := by
      rw [← ht_ord]; exact HahnSeries.coeff_order_eq_zero.not.mpr ht_ne
    rwa [← hm_cast, show M.t_L = HahnSeries.ofPowerSeries ℤ κ t_PS from rfl,
         HahnSeries.ofPowerSeries_apply_coeff] at hc_ne
  obtain ⟨P, hP0, hP1, hPm⟩ := exists_mth_root_powerSeries t_PS hm_pos hvan hcm
  let hP1u : IsUnit (PowerSeries.coeff 1 P) := isUnit_iff_ne_zero.mpr hP1
  let ψ : PowerSeries κ := P.substInvOfIsUnit hP1u
  obtain ⟨S_PS, Φ, hS_apply, hS_c0, hS_deriv, hΦ_ofPS, hΦ_C⟩ :=
    exists_laurentSubstAlgEquiv_spec P hP0 hP1
  obtain ⟨hΦ_ord, hΦ_ordTop, hΦ_c0⟩ :=
    substAlgEquiv_orderTop_and_coeff_zero P hP1 S_PS Φ hS_apply hS_c0 hΦ_ofPS
  -- Compute `(M.dt_dz.subst ψ) * derivPS ψ = C m * X ^ (m - 1)`:
  let dt_dz' : PowerSeries κ := PowerSeries.C ((m : ℕ) : κ) * PowerSeries.X ^ (m - 1)
  have ht_subst : S_PS t_PS = (PowerSeries.X : PowerSeries κ) ^ m := by
    rw [← hPm, map_pow, hS_apply, P.subst_substInvOfIsUnit_right hP0 hP1u]
  have hdt_chain : S_PS M.dt_dz * derivPS ψ = dt_dz' := by
    have hd := congrArg derivPS ht_subst
    rw [hS_deriv t_PS, derivPS_intPS, derivPS_X_pow_pos hm_pos] at hd
    exact hd
  have hm_ne_κ : ((m : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt'_L : HahnSeries.ofPowerSeries ℤ κ dt_dz' =
      HahnSeries.single (((m - 1 : ℕ) : ℤ)) ((m : ℕ) : κ) :=
    ofPowerSeries_C_mul_X_pow ((m : ℕ) : κ) (m - 1)
  have hdt'_ne : dt_dz' ≠ 0 := fun h0 => by
    have hL := hdt'_L
    rw [h0, map_zero] at hL
    exact HahnSeries.single_ne_zero hm_ne_κ hL.symm
  have hτ'_eq : (HahnSeries.ofPowerSeries ℤ κ dt_dz')⁻¹ =
      HahnSeries.single (1 - M.m_t) (((M.m_t : ℤ) : κ)⁻¹) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [hdt'_L, HahnSeries.single_mul_single,
        show (((m - 1 : ℕ) : ℤ) + (1 - M.m_t) : ℤ) = 0 by omega,
        show ((m : ℕ) : κ) = ((M.m_t : ℤ) : κ) by exact_mod_cast hm_cast,
        mul_inv_cancel₀ (Int.cast_ne_zero.mpr (by omega)), HahnSeries.single_zero_one]
  -- Physical-time derivative covariance `(ofPowerSeries dt_dz')⁻¹ * derivLaurent (Φ f) = Φ (M.Dt f)`:
  have hdψ_L_ne : HahnSeries.ofPowerSeries ℤ κ (derivPS ψ) ≠ 0 := fun h0 => by
    have hL := congrArg (HahnSeries.ofPowerSeries ℤ κ) hdt_chain
    rw [map_mul, h0, mul_zero, hdt'_L] at hL
    exact HahnSeries.single_ne_zero hm_ne_κ hL.symm
  have hDt_cov : ∀ f : LaurentSeries κ,
      (HahnSeries.ofPowerSeries ℤ κ dt_dz')⁻¹ * derivLaurent (Φ f) = Φ (M.Dt f) := by
    intro f
    have hdt_L : HahnSeries.ofPowerSeries ℤ κ dt_dz' =
        Φ (HahnSeries.ofPowerSeries ℤ κ M.dt_dz) * HahnSeries.ofPowerSeries ℤ κ (derivPS ψ) := by
      rw [← hdt_chain, map_mul, hΦ_ofPS]
    have hdt_orig_ne : HahnSeries.ofPowerSeries ℤ κ M.dt_dz ≠ 0 := fun h0 =>
      M.hdt_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
    have hΦdt_inv : (Φ (HahnSeries.ofPowerSeries ℤ κ M.dt_dz))⁻¹ = Φ M.τ_inv := by
      symm
      apply eq_inv_of_mul_eq_one_left
      dsimp [τ_inv]
      rw [← map_mul, inv_mul_cancel₀ hdt_orig_ne, map_one]
    rw [derivLaurent_substAlgEquiv ψ S_PS Φ hS_deriv hΦ_ofPS f, hdt_L, mul_inv,
        hΦdt_inv]
    dsimp [Dt]
    calc (Φ M.τ_inv * (HahnSeries.ofPowerSeries ℤ κ (derivPS ψ))⁻¹) *
            (Φ (derivLaurent f) * HahnSeries.ofPowerSeries ℤ κ (derivPS ψ))
        = (Φ M.τ_inv * Φ (derivLaurent f)) *
            ((HahnSeries.ofPowerSeries ℤ κ (derivPS ψ))⁻¹ *
              HahnSeries.ofPowerSeries ℤ κ (derivPS ψ)) := by ring
      _ = Φ (M.τ_inv * derivLaurent f) := by rw [inv_mul_cancel₀ hdψ_L_ne, mul_one, map_mul]
  let M' : FiniteInertialLaurentModel κ :=
    { U0 := M.U0
      L0 := M.L0
      hU0_sq := M.hU0_sq
      hUL_pos := M.hUL_pos
      dt_dz := dt_dz'
      hdt_ne := hdt'_ne
      qPlusPS := fun i => S_PS (M.qPlusPS i)
      qMinusPS := fun i => S_PS (M.qMinusPS i)
      Z_PS := fun e => S_PS (M.Z_PS e)
      r := fun e => Φ (M.r e)
      d := fun e => Φ (M.d e)
      hsum_qPlus := by rw [← map_sum, M.hsum_qPlus, map_zero]
      hsum_qMinus := by rw [← map_sum, M.hsum_qMinus, map_zero]
      hZ_PS_eq := fun e => by rw [M.hZ_PS_eq e]; simp only [map_mul, map_sub]
      hZ_sum := by rw [← map_sum, M.hZ_sum, map_ofNat]
      hZ_gram := by
        have haeval :
            MvPolynomial.aeval (fun e => S_PS (M.Z_PS e))
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) =
            S_PS (MvPolynomial.aeval M.Z_PS
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6)) := by
          have hcomp :
              (MvPolynomial.aeval (fun e => S_PS (M.Z_PS e)) :
                MvPolynomial (Fin 6) κ →ₐ[κ] PowerSeries κ) =
              S_PS.toAlgHom.comp (MvPolynomial.aeval M.Z_PS) := by
            ext e; simp
          exact AlgHom.congr_fun hcomp _
        rw [haeval, M.hZ_gram, map_zero]
      hinertia := by
        have hsum : (∑ i : Fin 4, S_PS (M.qPlusPS i) * S_PS (M.qMinusPS i)) =
            S_PS (∑ i : Fin 4, M.qPlusPS i * M.qMinusPS i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
        rw [hsum, M.hinertia, map_one]
      hZr_inv := fun e => by
        rw [← hΦ_ofPS (M.Z_PS e), ← map_pow, ← map_mul,
            M.hZr_inv e, map_one]
      hd_def := fun e => by
        rw [← hΦ_ofPS (M.Z_PS e), ← map_mul, ← M.hd_def e]
      hr_sum := by
        rw [← map_sum, M.hr_sum, hΦ_C]
      hNewton_plus := fun i => by
        have h1 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qPlusPS k)) = Φ (M.qP k) :=
          fun k => (hΦ_ofPS (M.qPlusPS k)).symm
        simp only [h1]
        have hNi : M.Dt (M.Dt (M.qP i)) =
            ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qP j - M.qP i) :=
          M.hNewton_plus i
        rw [hDt_cov (M.qP i), hDt_cov (M.Dt (M.qP i)), hNi, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_sub]
      hNewton_minus := fun i => by
        have h1 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qMinusPS k)) = Φ (M.qM k) :=
          fun k => (hΦ_ofPS (M.qMinusPS k)).symm
        simp only [h1]
        have hNi : M.Dt (M.Dt (M.qM i)) =
            ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qM j - M.qM i) :=
          M.hNewton_minus i
        rw [hDt_cov (M.qM i), hDt_cov (M.Dt (M.qM i)), hNi, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_sub]
      hVirial := by
        have h1 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qPlusPS k)) = Φ (M.qP k) :=
          fun k => (hΦ_ofPS (M.qPlusPS k)).symm
        have h2 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qMinusPS k)) = Φ (M.qM k) :=
          fun k => (hΦ_ofPS (M.qMinusPS k)).symm
        simp only [h1, h2, hDt_cov]
        have hsum : (∑ i : Fin 4, Φ (M.Dt (M.qP i)) * Φ (M.Dt (M.qM i))) =
            Φ (∑ i : Fin 4, M.Dt (M.qP i) * M.Dt (M.qM i)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
        rw [hsum]
        have hv : (∑ i : Fin 4, M.Dt (M.qP i) * M.Dt (M.qM i)) =
            HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) := M.hVirial
        rw [hv, hΦ_C]
      hAngMom := by
        have h1 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qPlusPS k)) = Φ (M.qP k) :=
          fun k => (hΦ_ofPS (M.qPlusPS k)).symm
        have h2 : ∀ k : Fin 4,
            HahnSeries.ofPowerSeries ℤ κ (S_PS (M.qMinusPS k)) = Φ (M.qM k) :=
          fun k => (hΦ_ofPS (M.qMinusPS k)).symm
        simp only [h1, h2, hDt_cov]
        have hsum : (∑ i : Fin 4, (Φ (M.qP i) * Φ (M.Dt (M.qM i)) -
            Φ (M.qM i) * Φ (M.Dt (M.qP i)))) =
            Φ (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sub, map_mul, map_mul]
        rw [hsum]
        have ha : (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))) =
            -2 * HahnSeries.C (algebraMap ℂ κ Complex.I) *
              HahnSeries.C (algebraMap ℂ κ (M.L0 : ℂ)) := M.hAngMom
        rw [ha, map_mul, map_mul, map_neg, map_ofNat, hΦ_C, hΦ_C] }
  have hmt_eq : M'.m_t = M.m_t := by
    change (HahnSeries.ofPowerSeries ℤ κ dt_dz').order + 1 = M.m_t
    rw [hdt'_L, HahnSeries.order_single hm_ne_κ]
    omega
  have hnorm : M'.IsNormalizedTime := by
    dsimp [IsNormalizedTime, τ_inv, M']
    rw [hmt_eq, hτ'_eq]
  refine ⟨M', Φ, hnorm, rfl, rfl, hmt_eq, hΦ_ord, hΦ_ordTop, hΦ_c0, ?_, ?_⟩
  · intro i
    exact ⟨(hΦ_ofPS (M.qPlusPS i)).symm, (hΦ_ofPS (M.qMinusPS i)).symm⟩
  · intro e
    exact ⟨(hΦ_ofPS (M.Z_PS e)).symm, rfl, rfl⟩

end NormalizedCalculus

end FiniteInertialLaurentModel

/-! ## 3. Root-Time Divisibility Closure & Deflation (`exists_deflatedTime`, `0 sorry`) -/

/-- If two holomorphic Laurent series `A, B` (`0 ≤ orderTop`) vanish at all exponents `< N` not
divisible by `k`, then so does `A * B` (`0 sorry`). -/
lemma coeff_mul_eq_zero_of_not_dvd_below {κ : Type*} [Field κ]
    {A B : LaurentSeries κ} {k N : ℤ}
    (hA0 : ((0 : ℤ) : WithTop ℤ) ≤ A.orderTop)
    (hB0 : ((0 : ℤ) : WithTop ℤ) ≤ B.orderTop)
    (hA : ∀ j : ℤ, j < N → ¬(k ∣ j) → A.coeff j = 0)
    (hB : ∀ j : ℤ, j < N → ¬(k ∣ j) → B.coeff j = 0) :
    ∀ j : ℤ, j < N → ¬(k ∣ j) → (A * B).coeff j = 0 := by
  obtain ⟨gA, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries A).mp hA0
  obtain ⟨gB, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries B).mp hB0
  intro j hj hndvd
  by_cases hj0 : j < 0
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr hj0).trans_le (orderTop_mul_ge hA0 hB0))
  · push Not at hj0
    let n : ℕ := j.toNat
    have hn_eq : (n : ℤ) = j := Int.toNat_of_nonneg hj0
    rw [← hn_eq, ← map_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hnot_both : ¬(k ∣ (p.1 : ℤ) ∧ k ∣ (p.2 : ℤ)) := by
      rintro ⟨h1, h2⟩
      apply hndvd
      rw [← hn_eq, ← hp_sum, Nat.cast_add]
      exact dvd_add h1 h2
    by_cases h1 : k ∣ (p.1 : ℤ)
    · have h2 : ¬(k ∣ (p.2 : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
      have hc2 := hB (p.2 : ℤ) (by omega) h2
      rw [HahnSeries.ofPowerSeries_apply_coeff] at hc2
      rw [hc2, mul_zero]
    · have hc1 := hA (p.1 : ℤ) (by omega) h1
      rw [HahnSeries.ofPowerSeries_apply_coeff] at hc1
      rw [hc1, zero_mul]

/-- If `(1 + δ) * (1 + ρ) ^ 2 = 1` with `1 ≤ δ.orderTop`, `1 ≤ ρ.orderTop`, and `δ` vanishes at
all exponents `< N` not divisible by `k`, then `ρ` and `(1 + ρ) ^ 3` also vanish at all exponents
`< N` not divisible by `k` (`0 sorry`). -/
lemma coeff_inv_sqrt_eq_zero_of_not_dvd_below {κ : Type*} [Field κ] [CharZero κ]
    {δ ρ : LaurentSeries κ} {k N : ℤ}
    (hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δ.orderTop)
    (hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρ.orderTop)
    (hrel : (1 + δ) * (1 + ρ) ^ 2 = 1)
    (hδ : ∀ j : ℤ, j < N → ¬(k ∣ j) → δ.coeff j = 0) :
    (∀ j : ℤ, j < N → ¬(k ∣ j) → ρ.coeff j = 0) ∧
    (∀ j : ℤ, j < N → ¬(k ∣ j) → ((1 + ρ) ^ 3).coeff j = 0) := by
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
  have hδ_nn : ((0 : ℤ) : WithTop ℤ) ≤ δ.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hδ1
  have hρ_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρ.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρ1
  have h1_van : ∀ (M0 : ℤ) (j : ℤ), j < M0 → ¬(k ∣ j) → (1 : LaurentSeries κ).coeff j = 0 := by
    intro _ j _ hnd
    have hj_ne : j ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero k)
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne hj_ne]
  have hρ_van : ∀ j : ℤ, j < N → ¬(k ∣ j) → ρ.coeff j = 0 := by
    classical
    by_contra hnot
    push Not at hnot
    obtain ⟨j0, hj0_lt, hj0_nd, hj0_ne⟩ := hnot
    have hj0_pos : 1 ≤ j0 := by
      by_contra hle
      exact hj0_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : j0 < 1)).trans_le hρ1))
    have hex : ∃ n : ℕ, (n : ℤ) < N ∧ ¬(k ∣ (n : ℤ)) ∧ ρ.coeff (n : ℤ) ≠ 0 :=
      ⟨j0.toNat, by rw [Int.toNat_of_nonneg (by omega)]; exact ⟨hj0_lt, hj0_nd, hj0_ne⟩⟩
    let n : ℕ := Nat.find hex
    obtain ⟨hn_lt, hn_nd, hn_ne⟩ := Nat.find_spec hex
    change (n : ℤ) < N at hn_lt
    change ¬(k ∣ (n : ℤ)) at hn_nd
    change ρ.coeff (n : ℤ) ≠ 0 at hn_ne
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero] at hn_nd
      exact hn_nd (dvd_zero k)
    have hmin : ∀ j : ℤ, j < (n : ℤ) → ¬(k ∣ j) → ρ.coeff j = 0 := by
      intro j hj hnd
      by_cases hj1 : j < 1
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr hj1).trans_le hρ1)
      · push Not at hj1
        let m : ℕ := j.toNat
        have hm_eq : (m : ℤ) = j := Int.toNat_of_nonneg (by omega)
        have hm_lt : m < n := by omega
        have hnot_m := Nat.find_min hex hm_lt
        rw [hm_eq] at hnot_m
        by_contra hne
        exact hnot_m ⟨hj.trans hn_lt, hnd, hne⟩
    -- Use `(2 + ρ) * ρ = -δ * (1 + ρ)^2` at index `n`:
    have hprod : (2 + ρ) * ρ = -δ * (1 + ρ) ^ 2 := by linear_combination hrel
    obtain ⟨gδ, hgδ⟩ := (zero_le_orderTop_iff_exists_powerSeries δ).mp hδ_nn
    obtain ⟨gρ, hgρ⟩ := (zero_le_orderTop_iff_exists_powerSeries ρ).mp hρ_nn
    have hgδ0 : PowerSeries.coeff 0 gδ = 0 := by
      have hc : δ.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hδ1)
      rw [hgδ] at hc
      change (HahnSeries.ofPowerSeries ℤ κ gδ).coeff (0 : ℕ) = 0 at hc
      rwa [HahnSeries.ofPowerSeries_apply_coeff] at hc
    have hgρ0 : PowerSeries.coeff 0 gρ = 0 := by
      have hc : ρ.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρ1)
      rw [hgρ] at hc
      change (HahnSeries.ofPowerSeries ℤ κ gρ).coeff (0 : ℕ) = 0 at hc
      rwa [HahnSeries.ofPowerSeries_apply_coeff] at hc
    have h1p2_van : ∀ j : ℤ, j < (n : ℤ) → ¬(k ∣ j) → ((1 + ρ) ^ 2).coeff j = 0 := by
      have h1p_van : ∀ j : ℤ, j < (n : ℤ) → ¬(k ∣ j) → (1 + ρ).coeff j = 0 := by
        intro j hj hnd
        rw [HahnSeries.coeff_add, h1_van n j hj hnd, hmin j hj hnd, add_zero]
      rw [sq]
      exact coeff_mul_eq_zero_of_not_dvd_below
        (orderTop_add_ge h1_nn hρ_nn) (orderTop_add_ge h1_nn hρ_nn) h1p_van h1p_van
    -- RHS `(-δ * (1 + ρ)^2).coeff n = 0`:
    have hrhs0 : (-δ * (1 + ρ) ^ 2).coeff (n : ℤ) = 0 := by
      have hrew : -δ * (1 + ρ) ^ 2 =
          HahnSeries.ofPowerSeries ℤ κ (-gδ * (1 + gρ) ^ 2) := by
        rw [hgδ, hgρ]; simp only [map_mul, map_neg, map_pow, map_add, map_one]
      rw [hrew, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp10 : p.1 = 0
      · rw [hp10, map_neg, hgδ0, neg_zero, zero_mul]
      · have hp2_lt : (p.2 : ℤ) < (n : ℤ) := by omega
        by_cases hd1 : k ∣ (p.1 : ℤ)
        · have hd2 : ¬(k ∣ (p.2 : ℤ)) := fun hd2 =>
            hn_nd (by rw [← hp_sum, Nat.cast_add]; exact dvd_add hd1 hd2)
          have hc2 := h1p2_van (p.2 : ℤ) hp2_lt hd2
          have hrew2 : (1 + ρ) ^ 2 = HahnSeries.ofPowerSeries ℤ κ ((1 + gρ) ^ 2) := by
            rw [hgρ]; simp only [map_pow, map_add, map_one]
          rw [hrew2, HahnSeries.ofPowerSeries_apply_coeff] at hc2
          rw [hc2, mul_zero]
        · have hc1 := hδ (p.1 : ℤ) (by omega) hd1
          rw [hgδ, HahnSeries.ofPowerSeries_apply_coeff] at hc1
          rw [map_neg, hc1, neg_zero, zero_mul]
    -- LHS `((2 + ρ) * ρ).coeff n = 2 * ρ.coeff n`:
    have hlhs : ((2 + ρ) * ρ).coeff (n : ℤ) = (2 : κ) * ρ.coeff (n : ℤ) := by
      have hrew : (2 + ρ) * ρ = HahnSeries.ofPowerSeries ℤ κ ((2 + gρ) * gρ) := by
        rw [hgρ]; simp only [map_mul, map_add, map_ofNat]
      rw [hrew, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul,
          Finset.sum_eq_single ((0 : ℕ), n)]
      · dsimp only
        rw [map_add, hgρ0, add_zero,
            show (2 : PowerSeries κ) = PowerSeries.C (2 : κ) by rw [map_ofNat],
            PowerSeries.coeff_C]
        simp only [↓reduceIte]
        rw [hgρ, HahnSeries.ofPowerSeries_apply_coeff]
      · intro p hp hp_ne
        have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp1_pos : 1 ≤ p.1 := by
          by_contra h0
          have hp10 : p.1 = 0 := by omega
          exact hp_ne (Prod.ext hp10 (by omega))
        by_cases hp20 : p.2 = 0
        · rw [hp20, hgρ0, mul_zero]
        · have hnot_both : ¬(k ∣ (p.1 : ℤ) ∧ k ∣ (p.2 : ℤ)) := by
            rintro ⟨h1, h2⟩; exact hn_nd (by rw [← hp_sum, Nat.cast_add]; exact dvd_add h1 h2)
          have hc2_eq : PowerSeries.coeff p.1 (2 + gρ) = PowerSeries.coeff p.1 gρ := by
            rw [map_add, show (2 : PowerSeries κ) = PowerSeries.C (2 : κ) by rw [map_ofNat],
                PowerSeries.coeff_C]
            have hne0 : p.1 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte, zero_add]
          rw [hc2_eq]
          by_cases h1 : k ∣ (p.1 : ℤ)
          · have h2 : ¬(k ∣ (p.2 : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
            have hc := hmin (p.2 : ℤ) (by omega) h2
            rw [hgρ, HahnSeries.ofPowerSeries_apply_coeff] at hc
            rw [hc, mul_zero]
          · have hc := hmin (p.1 : ℤ) (by omega) h1
            rw [hgρ, HahnSeries.ofPowerSeries_apply_coeff] at hc
            rw [hc, zero_mul]
      · intro hnot_mem
        exfalso; apply hnot_mem
        rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    have h20 := congrArg (fun s : LaurentSeries κ => s.coeff (n : ℤ)) hprod
    rw [hlhs, hrhs0] at h20
    exact mul_ne_zero (by norm_num : (2 : κ) ≠ 0) hn_ne h20
  refine ⟨hρ_van, ?_⟩
  have h1p_van : ∀ j : ℤ, j < N → ¬(k ∣ j) → (1 + ρ).coeff j = 0 := by
    intro j hj hnd
    rw [HahnSeries.coeff_add, h1_van N j hj hnd, hρ_van j hj hnd, add_zero]
  have h1p_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρ).orderTop := orderTop_add_ge h1_nn hρ_nn
  have h1p2_van := coeff_mul_eq_zero_of_not_dvd_below h1p_nn h1p_nn h1p_van h1p_van
  rw [show (1 + ρ) ^ 3 = (1 + ρ * 1) * (1 + ρ) * (1 + ρ) by ring]
  simp only [mul_one]
  exact coeff_mul_eq_zero_of_not_dvd_below
    (orderTop_mul_ge h1p_nn h1p_nn) h1p_nn h1p2_van h1p_van

private def scaleAddHom (k : ℕ) : ℤ →+ ℤ :=
  { toFun := fun n : ℤ => (k : ℤ) * n
    map_zero' := mul_zero _
    map_add' := mul_add _ }

private def scaleOrderEmb (k : ℕ) (hk : 1 ≤ k) : ℤ ↪o ℤ :=
  { toFun := ⇑(scaleAddHom k)
    inj' := fun _ _ h => mul_left_cancel₀ (by omega : (k : ℤ) ≠ 0) h
    map_rel_iff' := fun {_ _} =>
      ⟨fun h => le_of_mul_le_mul_left h (by omega : (0 : ℤ) < (k : ℤ)),
       fun h => mul_le_mul_of_nonneg_left h (by omega : (0 : ℤ) ≤ (k : ℤ))⟩ }

/-- Ring embedding `LaurentSeries κ →+* LaurentSeries κ` scaling all exponents by `k ≥ 1`
(`n ↦ k * n`, `0 sorry`). -/
noncomputable def scaleExpRingHom {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k) :
    LaurentSeries κ →+* LaurentSeries κ :=
  HahnSeries.embDomainRingHom (scaleAddHom k)
    (fun _ _ h => mul_left_cancel₀ (by omega : (k : ℤ) ≠ 0) h)
    (fun _ _ => ⟨fun h => le_of_mul_le_mul_left h (by omega : (0 : ℤ) < (k : ℤ)),
      fun h => mul_le_mul_of_nonneg_left h (by omega : (0 : ℤ) ≤ (k : ℤ))⟩)

lemma scaleExpRingHom_C {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k) (c : κ) :
    scaleExpRingHom k hk (HahnSeries.C c) = HahnSeries.C c :=
  HahnSeries.embDomainRingHom_C

lemma scaleExpRingHom_coeff_mul {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k)
    (s : LaurentSeries κ) (n : ℤ) :
    (scaleExpRingHom k hk s).coeff ((k : ℤ) * n) = s.coeff n :=
  HahnSeries.embDomain_coeff (f := scaleOrderEmb k hk) (x := s) (a := n)

lemma scaleExpRingHom_coeff_of_not_dvd {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k)
    (s : LaurentSeries κ) (m : ℤ) (hnd : ¬((k : ℤ) ∣ m)) :
    (scaleExpRingHom k hk s).coeff m = 0 := by
  refine HahnSeries.embDomain_of_notMem_range (f := scaleOrderEmb k hk) (x := s) (b := m) ?_
  rintro ⟨a, ha⟩
  exact hnd ⟨a, ha.symm⟩

lemma scaleExpRingHom_injective {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (scaleExpRingHom (κ := κ) k hk) := by
  intro a b hab
  ext n
  have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((k : ℤ) * n)) hab
  rwa [scaleExpRingHom_coeff_mul, scaleExpRingHom_coeff_mul] at hc

/-- Explicit preimage under `scaleExpRingHom k hk` of any `s : LaurentSeries κ` whose coefficients
vanish off multiples of `k` (`0 sorry`). -/
lemma exists_preimage_scaleExpRingHom {κ : Type*} [Field κ] (k : ℕ) (hk : 1 ≤ k)
    (s : LaurentSeries κ) {B : ℤ}
    (hB : (((k : ℤ) * B : ℤ) : WithTop ℤ) ≤ s.orderTop)
    (hvan : ∀ m : ℤ, ¬((k : ℤ) ∣ m) → s.coeff m = 0) :
    ∃ s0 : LaurentSeries κ,
      scaleExpRingHom k hk s0 = s ∧
      ∀ n : ℤ, s0.coeff n = s.coeff ((k : ℤ) * n) := by
  let g : PowerSeries κ := PowerSeries.mk fun n : ℕ => s.coeff ((k : ℤ) * ((n : ℤ) + B))
  let s0 : LaurentSeries κ := HahnSeries.single B 1 * HahnSeries.ofPowerSeries ℤ κ g
  have hs0_c : ∀ n : ℤ, s0.coeff n = s.coeff ((k : ℤ) * n) := by
    intro n
    dsimp only [s0]
    rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases hge : B ≤ n
    · let m : ℕ := (n - B).toNat
      have hm_eq : (m : ℤ) = n - B := Int.toNat_of_nonneg (by omega)
      rw [← hm_eq, HahnSeries.ofPowerSeries_apply_coeff]
      dsimp only [g]
      rw [PowerSeries.coeff_mk, show ((m : ℤ) + B : ℤ) = n by omega]
    · have hlt : n - B < 0 := by omega
      have hnn : ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ κ g).orderTop :=
        (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨g, rfl⟩
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hlt).trans_le hnn)]
      symm
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr
          (mul_lt_mul_of_pos_left (not_le.mp hge) (by omega : (0 : ℤ) < (k : ℤ)))).trans_le hB)
  refine ⟨s0, ?_, hs0_c⟩
  ext m
  by_cases hdvd : (k : ℤ) ∣ m
  · obtain ⟨n, rfl⟩ := hdvd
    rw [scaleExpRingHom_coeff_mul, hs0_c]
  · rw [scaleExpRingHom_coeff_of_not_dvd k hk s0 m hdvd, hvan m hdvd]

namespace FiniteInertialLaurentModel

section Deflation

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

set_option maxHeartbeats 400000 in
/-- **Root-Time Deflation Theorem (`0 sorry`):**
Given `M : FiniteInertialLaurentModel κ` with `M.IsNormalizedTime`, `1 ≤ k`, `M.m_t = k * m'`
(`1 ≤ m'`), `∀ e, (k : ℤ) ∣ (M.d e).order`, and `∀ i m, ¬(k ∣ m) → (M.qP i).coeff m = 0 ∧
(M.qM i).coeff m = 0`, all `M.ZL e, M.d e, M.r e` also vanish off multiples of `k`, and deflating
`z^k ↦ X` produces `M0 : FiniteInertialLaurentModel κ` with `M0.IsNormalizedTime`,
`M0.m_t = m'`, and `∀ e, (k : ℤ) * (M0.d e).order = (M.d e).order`. -/
theorem exists_deflatedTime (M : FiniteInertialLaurentModel κ) (hnorm : M.IsNormalizedTime)
    {k m' : ℕ} (hk : 1 ≤ k) (hm' : 1 ≤ m')
    (hmt_eq : M.m_t = (k : ℤ) * (m' : ℤ))
    (hd_dvd : ∀ e : Fin 6, (k : ℤ) ∣ (M.d e).order)
    (hq_van : ∀ (i : Fin 4) (m : ℤ), ¬((k : ℤ) ∣ m) →
      (M.qP i).coeff m = 0 ∧ (M.qM i).coeff m = 0) :
    (∀ (e : Fin 6) (m : ℤ), ¬((k : ℤ) ∣ m) →
      (M.ZL e).coeff m = 0 ∧ (M.r e).coeff m = 0 ∧ (M.d e).coeff m = 0) ∧
    ∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      M0.L0 = M.L0 ∧
      M0.m_t = (m' : ℤ) ∧
      (∀ i : Fin 4, ∀ n : ℤ,
        (M0.qP i).coeff n = (M.qP i).coeff ((k : ℤ) * n) ∧
        (M0.qM i).coeff n = (M.qM i).coeff ((k : ℤ) * n)) ∧
      (∀ e : Fin 6, (k : ℤ) * (M0.d e).order = (M.d e).order) ∧
      (∀ e : Fin 6, ∀ n : ℤ,
        (M0.r e).coeff n = (M.r e).coeff ((k : ℤ) * n) ∧
        (M0.d e).coeff n = (M.d e).coeff ((k : ℤ) * n)) := by
  -- 1. Deduce `ZL e, r e, d e` vanish off multiples of `k`:
  have hZ_van : ∀ (e : Fin 6) (m : ℤ), ¬((k : ℤ) ∣ m) → (M.ZL e).coeff m = 0 := by
    intro e m hnd
    rw [M.ZL_eq_qP_sub_mul_qM_sub e]
    let i := (sqDistPair e).1; let j := (sqDistPair e).2
    exact coeff_mul_eq_zero_of_not_dvd_below (N := m + 1)
      (orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i))
      (orderTop_sub_ge (M.qM_orderTop_nonneg j) (M.qM_orderTop_nonneg i))
      (fun l _ hl => by rw [HahnSeries.coeff_sub, (hq_van j l hl).1, (hq_van i l hl).1, sub_zero])
      (fun l _ hl => by rw [HahnSeries.coeff_sub, (hq_van j l hl).2, (hq_van i l hl).2, sub_zero])
      m (by omega) hnd
  have hrd_van : ∀ (e : Fin 6) (m : ℤ), ¬((k : ℤ) ∣ m) →
      (M.r e).coeff m = 0 ∧ (M.d e).coeff m = 0 := by
    intro e
    obtain ⟨se0, hse⟩ := hd_dvd e
    let se := (M.d e).order
    let κe := (M.r e).coeff (-se)
    have hκe_ne : κe ≠ 0 := by
      dsimp [κe, se]; rw [← (M.order_r_and_coeff e).1]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
    let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e - 1
    let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e - 1
    have hZe_ge : ((2 * se : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
    have hre_ge : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have hδe_1 : ((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * se) + 2 * se)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hZe_ge)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - -2 * se : ℤ) = 2 * se by omega, one_mul,
          (M.order_ZL_and_coeff e).2]
      change κe ^ 2 * (κe⁻¹) ^ 2 - (1 : LaurentSeries κ).coeff 0 = 0
      rw [← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
          ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_same, sub_self]
    have hρe_1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + se) + -se)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - se : ℤ) = -se by omega, one_mul]
      change κe⁻¹ * κe - (1 : LaurentSeries κ).coeff 0 = 0
      rw [inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have hrel_e : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
      dsimp only [δe, ρe]
      have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
      have h2 : (HahnSeries.single (-2 * se) (1 : κ)) * (HahnSeries.single se 1) ^ 2 = 1 := by
        rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
            show (-2 * se + (se + se) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
      have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
      calc (1 + (HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e - 1)) *
              (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e - 1)) ^ 2
          = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
              (HahnSeries.single (-2 * se) 1 * HahnSeries.single se 1 ^ 2) *
              (M.ZL e * (M.r e) ^ 2) := by ring
        _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
    have hδe_van : ∀ l : ℤ, ¬((k : ℤ) ∣ l) → δe.coeff l = 0 := by
      intro l hnd
      have hl_ne0 : l ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero _)
      have h2se_dvd : (k : ℤ) ∣ 2 * se := by
        change (k : ℤ) ∣ 2 * (M.d e).order; rw [hse]; exact ⟨2 * se0, by ring⟩
      have hl2_nd : ¬((k : ℤ) ∣ (l + 2 * se)) := fun hd =>
        hnd (by have hsub := dvd_sub hd h2se_dvd; rwa [add_sub_cancel_right] at hsub)
      dsimp only [δe]
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (l - -2 * se : ℤ) = l + 2 * se by omega, one_mul,
          hZ_van e (l + 2 * se) hl2_nd, mul_zero,
          ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne hl_ne0, sub_zero]
    intro m hnd
    have hρ_m : ∀ l : ℤ, l < m + se.natAbs + 1 → ¬((k : ℤ) ∣ l) → ρe.coeff l = 0 :=
      (coeff_inv_sqrt_eq_zero_of_not_dvd_below hδe_1 hρe_1 hrel_e (fun l _ hl => hδe_van l hl)).1
    have hse_dvd : (k : ℤ) ∣ se := ⟨se0, hse⟩
    have hm_se_nd : ¬((k : ℤ) ∣ (m + se)) := fun hd =>
      hnd (by have hsub := dvd_sub hd hse_dvd; rwa [add_sub_cancel_right] at hsub)
    have hr_rew : M.r e = HahnSeries.C κe * (HahnSeries.single (-se) 1 * (1 + ρe)) := by
      dsimp only [ρe]
      rw [add_sub_cancel]
      have hC1 : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C (κe⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
      have hS1 : (HahnSeries.single (-se) (1 : κ)) * HahnSeries.single se 1 = 1 := by
        rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
      calc M.r e = (HahnSeries.C κe * HahnSeries.C κe⁻¹) *
              (HahnSeries.single (-se) 1 * HahnSeries.single se 1) * M.r e := by
            rw [hC1, hS1, one_mul, one_mul]
        _ = HahnSeries.C κe *
              (HahnSeries.single (-se) 1 * (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e)) := by
            ring
    have hr_m0 : (M.r e).coeff m = 0 := by
      have hms_ne0 : m + se ≠ 0 := fun h0 => hm_se_nd (by rw [h0]; exact dvd_zero _)
      rw [hr_rew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, sub_neg_eq_add, one_mul, HahnSeries.coeff_add,
          ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
          HahnSeries.coeff_single_of_ne hms_ne0, zero_add,
          hρ_m (m + se) (by omega) hm_se_nd, mul_zero]
    -- And `d e = ZL e * r e`:
    have hd_m0 : (M.d e).coeff m = 0 := by
      have hd_shift : HahnSeries.single se 1 * M.d e =
          M.ZL e * (HahnSeries.single se 1 * M.r e) := by
        have hd_eq : M.d e = M.ZL e * M.r e := M.hd_def e
        rw [hd_eq]; ring
      have hc := congrArg (fun s : LaurentSeries κ => s.coeff (m + se)) hd_shift
      rw [HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul] at hc
      rw [hc]
      exact coeff_mul_eq_zero_of_not_dvd_below (N := m + se + 1)
        (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
            exact WithTop.coe_le_coe.mpr (by have := M.qP_orderTop_nonneg (sqDistPair e).1
                                             have hZ_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop :=
                                               (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨M.Z_PS e, rfl⟩
                                             rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e),
                                                 (M.order_ZL_and_coeff e).1, WithTop.coe_le_coe] at hZ_nn
                                             omega))
        (by refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ se + -se)).trans
              (orderTop_mul_ge ?_ hre_ge)
            rw [HahnSeries.orderTop_single one_ne_zero])
        (fun l _ hl => hZ_van e l hl)
        (fun l hl_lt hnd_l => by
          rw [HahnSeries.coeff_single_mul, one_mul]
          have hsub_nd : ¬((k : ℤ) ∣ (l - se)) := fun hd =>
            hnd_l (by have hadd := dvd_add hd hse_dvd; rwa [sub_add_cancel] at hadd)
          have hls_ne0 : l ≠ 0 := fun h0 => hnd_l (by rw [h0]; exact dvd_zero _)
          rw [hr_rew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul, sub_neg_eq_add, sub_add_cancel, one_mul,
              HahnSeries.coeff_add, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
              HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hls_ne0, zero_add,
              hρ_m l (by omega) hnd_l, mul_zero])
        (m + se) (by omega) hm_se_nd
    exact ⟨hr_m0, hd_m0⟩
  refine ⟨fun e m hnd => ⟨hZ_van e m hnd, (hrd_van e m hnd).1, (hrd_van e m hnd).2⟩, ?_⟩
  -- 2. Construct the deflated model `M0` via `Ψ := scaleExpRingHom k hk`:
  let Ψ := scaleExpRingHom (κ := κ) k hk
  have hΨ_inj := scaleExpRingHom_injective (κ := κ) k hk
  let qPlusPS0 : Fin 4 → PowerSeries κ := fun i =>
    PowerSeries.mk fun n => PowerSeries.coeff (k * n) (M.qPlusPS i)
  let qMinusPS0 : Fin 4 → PowerSeries κ := fun i =>
    PowerSeries.mk fun n => PowerSeries.coeff (k * n) (M.qMinusPS i)
  let Z_PS0 : Fin 6 → PowerSeries κ := fun e =>
    (qPlusPS0 (sqDistPair e).2 - qPlusPS0 (sqDistPair e).1) *
      (qMinusPS0 (sqDistPair e).2 - qMinusPS0 (sqDistPair e).1)
  have hΨ_qP : ∀ i : Fin 4,
      Ψ (HahnSeries.ofPowerSeries ℤ κ (qPlusPS0 i)) = M.qP i := by
    intro i; ext m
    by_cases hdvd : (k : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hdvd
      rw [scaleExpRingHom_coeff_mul]
      by_cases hn0 : 0 ≤ n
      · let j : ℕ := n.toNat
        have hj : (j : ℤ) = n := Int.toNat_of_nonneg hn0
        rw [← hj, HahnSeries.ofPowerSeries_apply_coeff]
        dsimp only [qPlusPS0]; rw [PowerSeries.coeff_mk]
        change PowerSeries.coeff (k * j) (M.qPlusPS i) =
          (HahnSeries.ofPowerSeries ℤ κ (M.qPlusPS i)).coeff (((k * j : ℕ) : ℤ))
        rw [HahnSeries.ofPowerSeries_apply_coeff]
      · have hnn1 : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.ofPowerSeries ℤ κ (qPlusPS0 i)).orderTop :=
          (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩
        rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (not_le.mp hn0)).trans_le hnn1),
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr
                (mul_neg_of_pos_of_neg (by omega : (0 : ℤ) < (k : ℤ)) (not_le.mp hn0))).trans_le
                (M.qP_orderTop_nonneg i))]
    · rw [scaleExpRingHom_coeff_of_not_dvd k hk _ m hdvd, (hq_van i m hdvd).1]
  have hΨ_qM : ∀ i : Fin 4,
      Ψ (HahnSeries.ofPowerSeries ℤ κ (qMinusPS0 i)) = M.qM i := by
    intro i; ext m
    by_cases hdvd : (k : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hdvd
      rw [scaleExpRingHom_coeff_mul]
      by_cases hn0 : 0 ≤ n
      · let j : ℕ := n.toNat
        have hj : (j : ℤ) = n := Int.toNat_of_nonneg hn0
        rw [← hj, HahnSeries.ofPowerSeries_apply_coeff]
        dsimp only [qMinusPS0]; rw [PowerSeries.coeff_mk]
        change PowerSeries.coeff (k * j) (M.qMinusPS i) =
          (HahnSeries.ofPowerSeries ℤ κ (M.qMinusPS i)).coeff (((k * j : ℕ) : ℤ))
        rw [HahnSeries.ofPowerSeries_apply_coeff]
      · have hnn1 : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.ofPowerSeries ℤ κ (qMinusPS0 i)).orderTop :=
          (zero_le_orderTop_iff_exists_powerSeries _).mpr ⟨_, rfl⟩
        rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (not_le.mp hn0)).trans_le hnn1),
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr
                (mul_neg_of_pos_of_neg (by omega : (0 : ℤ) < (k : ℤ)) (not_le.mp hn0))).trans_le
                (M.qM_orderTop_nonneg i))]
    · rw [scaleExpRingHom_coeff_of_not_dvd k hk _ m hdvd, (hq_van i m hdvd).2]
  have hΨ_Z : ∀ e : Fin 6,
      Ψ (HahnSeries.ofPowerSeries ℤ κ (Z_PS0 e)) = M.ZL e := by
    intro e
    dsimp only [Z_PS0]
    simp only [map_mul, map_sub, hΨ_qP, hΨ_qM]
    exact (M.ZL_eq_qP_sub_mul_qM_sub e).symm
  -- Preimages `r0 e, d0 e`:
  have hex_r0 : ∀ e : Fin 6, ∃ r0 : LaurentSeries κ,
      Ψ r0 = M.r e ∧ ∀ n : ℤ, r0.coeff n = (M.r e).coeff ((k : ℤ) * n) := by
    intro e
    obtain ⟨se0, hse⟩ := hd_dvd e
    have hge : (((k : ℤ) * (-se0) : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [mul_neg, ← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1]
    exact exists_preimage_scaleExpRingHom k hk (M.r e) hge (fun m hm => (hrd_van e m hm).1)
  have hex_d0 : ∀ e : Fin 6, ∃ d0 : LaurentSeries κ,
      Ψ d0 = M.d e ∧ ∀ n : ℤ, d0.coeff n = (M.d e).coeff ((k : ℤ) * n) := by
    intro e
    obtain ⟨se0, hse⟩ := hd_dvd e
    have hge : (((k : ℤ) * se0 : ℤ) : WithTop ℤ) ≤ (M.d e).orderTop := by
      rw [← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.d_ne_zero e)]
    exact exists_preimage_scaleExpRingHom k hk (M.d e) hge (fun m hm => (hrd_van e m hm).2)
  let r0 : Fin 6 → LaurentSeries κ := fun e => Classical.choose (hex_r0 e)
  let d0 : Fin 6 → LaurentSeries κ := fun e => Classical.choose (hex_d0 e)
  have hΨ_r : ∀ e : Fin 6, Ψ (r0 e) = M.r e := fun e => (Classical.choose_spec (hex_r0 e)).1
  have hr0_c : ∀ e : Fin 6, ∀ n : ℤ, (r0 e).coeff n = (M.r e).coeff ((k : ℤ) * n) :=
    fun e => (Classical.choose_spec (hex_r0 e)).2
  have hΨ_d : ∀ e : Fin 6, Ψ (d0 e) = M.d e := fun e => (Classical.choose_spec (hex_d0 e)).1
  have hd0_c : ∀ e : Fin 6, ∀ n : ℤ, (d0 e).coeff n = (M.d e).coeff ((k : ℤ) * n) :=
    fun e => (Classical.choose_spec (hex_d0 e)).2
  let dt_dz0 : PowerSeries κ := PowerSeries.C ((m' : ℕ) : κ) * PowerSeries.X ^ (m' - 1)
  have hm'_ne_κ : ((m' : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt0_L : HahnSeries.ofPowerSeries ℤ κ dt_dz0 =
      HahnSeries.single (((m' - 1 : ℕ) : ℤ)) ((m' : ℕ) : κ) :=
    ofPowerSeries_C_mul_X_pow ((m' : ℕ) : κ) (m' - 1)
  have hdt0_ne : dt_dz0 ≠ 0 := fun h0 => by
    have hL := hdt0_L; rw [h0, map_zero] at hL
    exact HahnSeries.single_ne_zero hm'_ne_κ hL.symm
  have hτ0_eq : (HahnSeries.ofPowerSeries ℤ κ dt_dz0)⁻¹ =
      HahnSeries.single (1 - (m' : ℤ)) (((m' : ℕ) : κ)⁻¹) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [hdt0_L, HahnSeries.single_mul_single,
        show (((m' - 1 : ℕ) : ℤ) + (1 - (m' : ℤ)) : ℤ) = 0 by omega,
        mul_inv_cancel₀ hm'_ne_κ, HahnSeries.single_zero_one]
  -- `Ψ` intertwines `Dt0` with `M.Dt`:
  have hΨ_Dt : ∀ f : LaurentSeries κ,
      Ψ ((HahnSeries.ofPowerSeries ℤ κ dt_dz0)⁻¹ * derivLaurent f) = M.Dt (Ψ f) := by
    intro f
    ext j
    by_cases hdvd : (k : ℤ) ∣ j
    · obtain ⟨n, rfl⟩ := hdvd
      rw [scaleExpRingHom_coeff_mul, hτ0_eq, HahnSeries.coeff_single_mul, coeff_derivLaurent,
          show (n - (1 - (m' : ℤ)) + 1 : ℤ) = n + (m' : ℤ) by omega,
          hnorm.coeff_Dt (Ψ f) ((k : ℤ) * n), hmt_eq,
          show ((k : ℤ) * n + (k : ℤ) * (m' : ℤ) : ℤ) = (k : ℤ) * (n + (m' : ℤ)) by ring,
          scaleExpRingHom_coeff_mul]
      have hk_ne_κ : ((k : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hk_ne_κ, hm'_ne_κ]
    · rw [scaleExpRingHom_coeff_of_not_dvd k hk _ j hdvd, hnorm.coeff_Dt (Ψ f) j, hmt_eq]
      have hj_nd : ¬((k : ℤ) ∣ (j + (k : ℤ) * (m' : ℤ))) := fun hd =>
        hdvd (by have hsub := dvd_sub hd ⟨(m' : ℤ), rfl⟩; rwa [add_sub_cancel_right] at hsub)
      rw [scaleExpRingHom_coeff_of_not_dvd k hk f _ hj_nd, mul_zero]
  have hΨ_C : ∀ c : κ, Ψ (HahnSeries.C c) = HahnSeries.C c := fun c =>
    scaleExpRingHom_C k hk c
  have hofPS_Ψ_inj : ∀ g1 g2 : PowerSeries κ,
      Ψ (HahnSeries.ofPowerSeries ℤ κ g1) = Ψ (HahnSeries.ofPowerSeries ℤ κ g2) → g1 = g2 :=
    fun _ _ h => HahnSeries.ofPowerSeries_injective (hΨ_inj h)
  let M0 : FiniteInertialLaurentModel κ :=
    { U0 := M.U0
      L0 := M.L0
      hU0_sq := M.hU0_sq
      hUL_pos := M.hUL_pos
      dt_dz := dt_dz0
      hdt_ne := hdt0_ne
      qPlusPS := qPlusPS0
      qMinusPS := qMinusPS0
      Z_PS := Z_PS0
      r := r0
      d := d0
      hsum_qPlus := hofPS_Ψ_inj _ _ (by
        simp only [map_sum, map_zero, hΨ_qP]; exact M.sum_qP_eq_zero)
      hsum_qMinus := hofPS_Ψ_inj _ _ (by
        simp only [map_sum, map_zero, hΨ_qM]; exact M.sum_qM_eq_zero)
      hZ_PS_eq := fun _ => rfl
      hZ_sum := hofPS_Ψ_inj _ _ (by
        simp only [map_sum, map_ofNat, hΨ_Z]; exact M.sum_ZL_eq_four)
      hZ_gram := hofPS_Ψ_inj _ _ (by
        rw [map_zero, map_zero]
        have haeval :
            Ψ (HahnSeries.ofPowerSeries ℤ κ
              (MvPolynomial.aeval Z_PS0
                (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6))) =
            MvPolynomial.aeval M.ZL
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) := by
          have hcomp :
              Ψ.comp ((HahnSeries.ofPowerSeries ℤ κ).comp
                (MvPolynomial.aeval (R := κ) Z_PS0).toRingHom) =
              (MvPolynomial.aeval (R := κ) M.ZL).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c
              simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.aeval_C]
              change Ψ (HahnSeries.ofPowerSeries ℤ κ ((algebraMap κ (PowerSeries κ)) c)) =
                HahnSeries.ofPowerSeries ℤ κ ((algebraMap κ (PowerSeries κ)) c)
              rw [← PowerSeries.C_eq_algebraMap, HahnSeries.ofPowerSeries_C, hΨ_C]
            · intro e
              simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.aeval_X, hΨ_Z]
          exact RingHom.congr_fun hcomp _
        have hMZ :
            MvPolynomial.aeval M.ZL
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) =
            HahnSeries.ofPowerSeries ℤ κ
              (MvPolynomial.aeval M.Z_PS
                (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6)) := by
          have hcomp :
              (MvPolynomial.aeval (R := κ) M.ZL).toRingHom =
              (HahnSeries.ofPowerSeries ℤ κ).comp (MvPolynomial.aeval (R := κ) M.Z_PS).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro c
              simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.aeval_C]
              rfl
            · intro e
              simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
                RingHom.coe_coe, MvPolynomial.aeval_X, ZL]
          exact RingHom.congr_fun hcomp _
        rw [haeval, hMZ, M.hZ_gram, map_zero])
      hinertia := hofPS_Ψ_inj _ _ (by
        simp only [map_sum, map_mul, map_one, hΨ_qP, hΨ_qM]
        exact M.sum_qP_mul_qM_eq_one)
      hZr_inv := fun e => hΨ_inj (by
        rw [map_mul, map_pow, map_one, hΨ_Z, hΨ_r]; exact M.hZr_inv e)
      hd_def := fun e => hΨ_inj (by
        rw [map_mul, hΨ_d, hΨ_Z, hΨ_r]; exact M.hd_def e)
      hr_sum := hΨ_inj (by
        rw [map_sum, hΨ_C, ← M.hr_sum]
        exact Finset.sum_congr rfl fun e _ => hΨ_r e)
      hNewton_plus := fun i => hΨ_inj (by
        have hNi : M.Dt (M.Dt (M.qP i)) =
            ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qP j - M.qP i) :=
          M.hNewton_plus i
        rw [hΨ_Dt, hΨ_Dt, hΨ_qP i, hNi, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_sub, hΨ_r, hΨ_qP, hΨ_qP])
      hNewton_minus := fun i => hΨ_inj (by
        have hNi : M.Dt (M.Dt (M.qM i)) =
            ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (M.qM j - M.qM i) :=
          M.hNewton_minus i
        rw [hΨ_Dt, hΨ_Dt, hΨ_qM i, hNi, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, map_sub, hΨ_r, hΨ_qM, hΨ_qM])
      hVirial := hΨ_inj (by
        rw [map_sum, hΨ_C]
        have hv : (∑ i : Fin 4, M.Dt (M.qP i) * M.Dt (M.qM i)) =
            HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) := M.hVirial
        rw [← hv]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hΨ_Dt, hΨ_Dt, hΨ_qP, hΨ_qM])
      hAngMom := hΨ_inj (by
        rw [map_sum Ψ, map_mul Ψ, map_mul Ψ, map_neg Ψ, map_ofNat Ψ, hΨ_C, hΨ_C]
        have ha : (∑ i : Fin 4, (M.qP i * M.Dt (M.qM i) - M.qM i * M.Dt (M.qP i))) =
            -2 * HahnSeries.C (algebraMap ℂ κ Complex.I) *
              HahnSeries.C (algebraMap ℂ κ (M.L0 : ℂ)) := M.hAngMom
        rw [← ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub Ψ, map_mul Ψ (HahnSeries.ofPowerSeries ℤ κ (qPlusPS0 i)),
            map_mul Ψ (HahnSeries.ofPowerSeries ℤ κ (qMinusPS0 i)),
            hΨ_Dt, hΨ_Dt, hΨ_qP, hΨ_qM]) }
  have hm0_eq : M0.m_t = (m' : ℤ) := by
    dsimp [m_t, M0]
    rw [hdt0_L, HahnSeries.order_single hm'_ne_κ]
    omega
  have hnorm0 : M0.IsNormalizedTime := by
    dsimp [IsNormalizedTime, τ_inv, M0]
    rw [hm0_eq, hτ0_eq]; push_cast; rfl
  refine ⟨M0, hnorm0, rfl, rfl, hm0_eq, ?_, ?_, fun e n => ⟨hr0_c e n, hd0_c e n⟩⟩
  · intro i n
    exact ⟨by change (HahnSeries.ofPowerSeries ℤ κ (qPlusPS0 i)).coeff n = _; rw [← scaleExpRingHom_coeff_mul k hk, hΨ_qP],
      by change (HahnSeries.ofPowerSeries ℤ κ (qMinusPS0 i)).coeff n = _; rw [← scaleExpRingHom_coeff_mul k hk, hΨ_qM]⟩
  · intro e
    obtain ⟨se0, hse⟩ := hd_dvd e
    have hd0_ge : ((se0 : ℤ) : WithTop ℤ) ≤ (M0.d e).orderTop := by
      rw [le_orderTop_iff_coeff_eq_zero]
      intro l hl
      change (d0 e).coeff l = 0
      rw [hd0_c e l]
      have hde_ge : (((k : ℤ) * se0 : ℤ) : WithTop ℤ) ≤ (M.d e).orderTop := by
        rw [← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.d_ne_zero e)]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr
          (mul_lt_mul_of_pos_left hl (by omega : (0 : ℤ) < (k : ℤ)))).trans_le hde_ge)
    have hd0_c_ne : (M0.d e).coeff se0 ≠ 0 := by
      change (d0 e).coeff se0 ≠ 0
      rw [hd0_c e se0, ← hse]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (M.d_ne_zero e)
    rw [(order_eq_iff_orderTop_and_coeff.mpr ⟨hd0_ge, hd0_c_ne⟩).2, hse]

end Deflation

/-! ## 4. Complementary Half-Order Pair Classification (`saari_equal_mass.tex` Sections `sec:d2-transverse-divisor`, `sec:degree-eight-coincidence`, `0 sorry`) -/

section TwoZeros

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Adjacent `2`-zero configuration (`{0, 1}` vanish, `{2, 3, 4, 5}` order `0`) is impossible (`0 sorry`). -/
lemma no_canonical_two_adj (M : FiniteInertialLaurentModel κ)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hn3 : (M.d 3).order = 0) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0) : False := by
  have hs01 : (M.d 0).order = (M.d 1).order := by
    rcases lt_trichotomy (M.d 0).order (M.d 1).order with hlt | heq | hgt
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz1 rfl
      intro e he
      fin_cases e
      · exact hlt
      · exact absurd rfl he
      · change (M.d 2).order < (M.d 1).order; omega
      · change (M.d 3).order < (M.d 1).order; omega
      · change (M.d 4).order < (M.d 1).order; omega
      · change (M.d 5).order < (M.d 1).order; omega
    · exact heq
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz0 rfl
      intro e he
      fin_cases e
      · exact absurd rfl he
      · exact hgt
      · change (M.d 2).order < (M.d 0).order; omega
      · change (M.d 3).order < (M.d 0).order; omega
      · change (M.d 4).order < (M.d 0).order; omega
      · change (M.d 5).order < (M.d 0).order; omega
  obtain ⟨_, _, _, hiff⟩ := M.limiting_circular_invariants
  dsimp only at hiff
  have hz0' := (hiff 0 (by omega)).mp hz0
  have hz1' := (hiff 1 (by omega)).mp hz1
  have hn3' := (hiff 3 (by omega)).not.mp (by omega)
  dsimp [sqDistPair, Matrix.cons_val] at hz0' hz1' hn3'
  push Not at hn3'
  have hopp :
      ((M.qP 1 - M.qP 0).coeff 0 ≠ 0 ∧ (M.qM 2 - M.qM 0).coeff 0 ≠ 0) ∨
      ((M.qM 1 - M.qM 0).coeff 0 ≠ 0 ∧ (M.qP 2 - M.qP 0).coeff 0 ≠ 0) := by
    simp only [HahnSeries.coeff_sub]
    rcases hz0' with hP01 | hM01
    · refine Or.inr ⟨fun hM01 => ?_, fun hP02 => hn3'.1 (by linear_combination hP02 - hP01)⟩
      rcases hz1' with hP02 | hM02
      · exact hn3'.1 (by linear_combination hP02 - hP01)
      · exact hn3'.2 (by linear_combination hM02 - hM01)
    · refine Or.inl ⟨fun hP01 => ?_, fun hM02 => hn3'.2 (by linear_combination hM02 - hM01)⟩
      rcases hz1' with hP02 | hM02
      · exact hn3'.1 (by linear_combination hP02 - hP01)
      · exact hn3'.2 (by linear_combination hM02 - hM01)
  refine M.no_canonical_adj_maximal_opposite hz0 rfl hs01.symm ?_ hopp
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · omega
  · rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · rcases Finset.mem_insert.mp he with rfl | he
      · omega
      · rcases Finset.mem_singleton.mp he with rfl; omega

set_option maxHeartbeats 800000 in
/-- Core complementary `2`-zero analysis (`edges 0 = (0,1)` and `5 = (2,3)` vanish,
`{1, 2, 3, 4}` have order `0`) under `M.IsNormalizedTime` (`0 sorry`). -/
lemma canonical_complementary_two_zeros_normalized (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hn1 : (M.d 1).order = 0) (hn2 : (M.d 2).order = 0)
    (hn3 : (M.d 3).order = 0) (hn4 : (M.d 4).order = 0) (hz5 : 1 ≤ (M.d 5).order) :
    let k := (M.d 0).order
    let β := (M.d 0).coeff k
    (M.d 5).order = k ∧
    M.m_t = 2 * k ∧
    β ≠ 0 ∧
    (M.d 5).coeff k = -β ∧
    ((M.qP 1 - M.qP 0).coeff 0 ≠ 0 ∨ (M.qM 1 - M.qM 0).coeff 0 ≠ 0) ∧
    ((M.qP 3 - M.qP 2).coeff 0 ≠ 0 ∨ (M.qM 3 - M.qM 2).coeff 0 ≠ 0) ∧
    (((0 : ℤ) : WithTop ℤ) ≤ (M.r 0 + M.r 5).orderTop) ∧
    (M.r 0 + M.r 5).coeff 0 = -(16 : κ) * ((3 : κ) * β ^ 4)⁻¹ ∧
    (∀ (i : Fin 4) (m : ℤ), ¬(k ∣ m) → (M.qP i).coeff m = 0 ∧ (M.qM i).coeff m = 0) ∧
    (∀ (e : Fin 6) (m : ℤ), ¬(k ∣ m) →
      (M.ZL e).coeff m = 0 ∧ (M.r e).coeff m = 0 ∧ (M.d e).coeff m = 0) := by
  intro k β
  have hk_pos : 1 ≤ k := hz0
  have hd5_eq_k : (M.d 5).order = k := by
    rcases lt_trichotomy k (M.d 5).order with hlt | heq | hgt
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz5 rfl
      intro e he
      fin_cases e
      · exact hlt
      · change (M.d 1).order < (M.d 5).order; omega
      · change (M.d 2).order < (M.d 5).order; omega
      · change (M.d 3).order < (M.d 5).order; omega
      · change (M.d 4).order < (M.d 5).order; omega
      · exact absurd rfl he
    · exact heq.symm
    · exfalso
      apply M.no_unique_maximal_vanishing_edge hz0 (rfl : (M.d 0).order = k)
      intro e he
      fin_cases e
      · exact absurd rfl he
      · change (M.d 1).order < k; omega
      · change (M.d 2).order < k; omega
      · change (M.d 3).order < k; omega
      · change (M.d 4).order < k; omega
      · exact hgt
  have hβ_ne : β ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr (M.d_ne_zero 0)
  have hr_nn : ∀ e ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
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
        · rcases Finset.mem_insert.mp he with rfl | he
          · omega
          · rcases Finset.mem_singleton.mp he with rfl; omega
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    refine ⟨?_, hr1⟩
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  let κ0 : κ := (M.r 0).coeff (-k)
  let κ5 : κ := (M.r 5).coeff (-k)
  have hκ0_eq : κ0 = β⁻¹ := (M.order_r_and_coeff 0).2
  have hκ0_ne : κ0 ≠ 0 := by rw [hκ0_eq]; exact inv_ne_zero hβ_ne
  have hpot_k : κ0 + κ5 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-k)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-k) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ e ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (M.r e).coeff (-k) = 0 := fun e he =>
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -k < 0)).trans_le (hr_nn e he).2)
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
      ho 4 (by decide), add_zero, hrhs] at hc
    exact hc
  have hκ5_eq : κ5 = -κ0 := by linear_combination hpot_k
  have hd5_c : (M.d 5).coeff k = -β := by
    have h5c := (M.order_r_and_coeff 5).2
    rw [hd5_eq_k] at h5c
    change κ5 = ((M.d 5).coeff k)⁻¹ at h5c
    have hd5_ne : (M.d 5).coeff k ≠ 0 := by
      rw [← hd5_eq_k]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.d_ne_zero 5)
    have h1 := congrArg Inv.inv h5c
    rw [inv_inv, hκ5_eq, hκ0_eq, ← neg_one_mul (β⁻¹), mul_inv,
        show (-1 : κ)⁻¹ = -1 by norm_num, inv_inv, neg_one_mul] at h1
    exact h1.symm
  -- Newton difference equations for pair `0 = (0,1)` and pair `5 = (2,3)`:
  have hNewt_pairs : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ E0 E5 : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ E0.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ E5.orderTop) ∧
        M.Dt (M.Dt (q 1 - q 0)) = -2 * (M.r 0) ^ 3 * (q 1 - q 0) + E0 ∧
        M.Dt (M.Dt (q 3 - q 2)) = -2 * (M.r 5) ^ 3 * (q 3 - q 2) + E5 ∧
        M.Dt (M.Dt (q 0 + q 1)) =
          (M.r 1) ^ 3 * (q 2 - q 0) + (M.r 2) ^ 3 * (q 3 - q 0) +
            (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) ∧
        E0 = (M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
          (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 2) ^ 3 * (q 3 - q 0) ∧
        E5 = (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) -
          (M.r 1) ^ 3 * (q 0 - q 2) - (M.r 3) ^ 3 * (q 1 - q 2) := by
    intro q hq hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2; have h3 := hN 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero] at h0 h1 h2 h3
    have he01 : edgeOfPair 0 1 = 0 := rfl; have he10 : edgeOfPair 1 0 = 0 := rfl
    have he02 : edgeOfPair 0 2 = 1 := rfl; have he20 : edgeOfPair 2 0 = 1 := rfl
    have he03 : edgeOfPair 0 3 = 2 := rfl; have he30 : edgeOfPair 3 0 = 2 := rfl
    have he12 : edgeOfPair 1 2 = 3 := rfl; have he21 : edgeOfPair 2 1 = 3 := rfl
    have he13 : edgeOfPair 1 3 = 4 := rfl; have he31 : edgeOfPair 3 1 = 4 := rfl
    have he23 : edgeOfPair 2 3 = 5 := rfl; have he32 : edgeOfPair 3 2 = 5 := rfl
    simp only [he01, he10, he02, he20, he03, he30, he12, he21, he13, he31, he23, he32] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    have hterm : ∀ (e : Fin 6), e ∈ ({1, 2, 3, 4} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_nn e he).1 (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
        (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 2) ^ 3 * (q 3 - q 0),
      (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) -
        (M.r 1) ^ 3 * (q 0 - q 2) - (M.r 3) ^ 3 * (q 1 - q 2),
      orderTop_sub_ge (orderTop_sub_ge
        (orderTop_add_ge (hterm 3 (by decide) 2 1) (hterm 4 (by decide) 3 1))
        (hterm 1 (by decide) 2 0)) (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (orderTop_sub_ge
        (orderTop_add_ge (hterm 2 (by decide) 0 3) (hterm 4 (by decide) 1 3))
        (hterm 1 (by decide) 0 2)) (hterm 3 (by decide) 1 2),
      by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h3, h2]; ring,
      by rw [M.Dt_add, M.Dt_add, h0, h1]; ring,
      rfl, rfl⟩
  obtain ⟨E0P, E5P, hE0P, hE5P, hN0P, hN5P, hSP_Dt_eq, hE0P_def, hE5P_def⟩ :=
    hNewt_pairs M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨E0M, E5M, hE0M, hE5M, hN0M, hN5M, hSM_Dt_eq, hE0M_def, hE5M_def⟩ :=
    hNewt_pairs M.qM M.qM_orderTop_nonneg M.hNewton_minus
  have hr_pow3 : ∀ (e : Fin 6) (se : ℤ), (M.d e).order = se →
      (((-3 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * se) = ((M.r e).coeff (-se)) ^ 3 := by
    intro e se hse
    have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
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
  have hr0_3 := hr_pow3 0 k rfl
  have hr5_3 := hr_pow3 5 k hd5_eq_k
  -- Universal binary pair ODE analyzer for `(uP, uM)` with `uP * uM = ZL e` (`(d e).order = k`):
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  have hbinary : ∀ (e : Fin 6) (uP uM EP EM : LaurentSeries κ) (κe : κ),
      (M.d e).order = k →
      (M.r e).coeff (-k) = κe →
      κe ≠ 0 →
      ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ EP.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ EM.orderTop →
      uP * uM = M.ZL e →
      M.Dt (M.Dt uP) = -2 * (M.r e) ^ 3 * uP + EP →
      M.Dt (M.Dt uM) = -2 * (M.r e) ^ 3 * uM + EM →
      (M.m_t = 2 * k ∧ (uP.coeff 0 ≠ 0 ∨ uM.coeff 0 ≠ 0)) ∨
      (2 * M.m_t = 3 * k ∧ uP.order = k ∧ uM.order = k ∧
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((k : ℤ) : κ) * (((k - M.m_t : ℤ) : κ))) = -2 * κe ^ 3) := by
    intro e uP uM EP EM κe hde hκe hκe_ne huP_nn huM_nn hEP hEM hprod hNP hNM
    have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact M.ZL_ne_zero e hprod.symm
    have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact M.ZL_ne_zero e hprod.symm
    let a := uP.order; let b := uM.order
    have ha_nn : 0 ≤ a := by
      dsimp [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at huP_nn
    have hb_nn : 0 ≤ b := by
      dsimp [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at huM_nn
    have hab : a + b = 2 * k := by
      have ho := congrArg HahnSeries.orderTop hprod
      rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e),
          (M.order_ZL_and_coeff e).1, hde, ← WithTop.coe_add, WithTop.coe_inj] at ho
      exact ho
    have hre3 := hr_pow3 e k hde
    have huP_ge : ((a : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
      dsimp [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
    have huM_ge : ((b : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
      dsimp [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
    have hdom_eq : ∀ (w Ew : LaurentSeries κ) (w_ord : ℤ),
        w ≠ 0 → w.order = w_ord → w_ord ≤ 2 * k →
        ((0 : ℤ) : WithTop ℤ) ≤ Ew.orderTop →
        M.Dt (M.Dt w) = -2 * (M.r e) ^ 3 * w + Ew →
        (M.Dt (M.Dt w)).coeff (-3 * k + w_ord) = -2 * κe ^ 3 * w.coeff w_ord := by
      intro w Ew wo hw_ne hwo hwo_le hEw hNw
      have hw_ge : ((wo : ℤ) : WithTop ℤ) ≤ w.orderTop := by
        rw [← hwo, ← HahnSeries.order_eq_orderTop_of_ne_zero hw_ne]
      have hcm := coeff_mul_at_sum_orderTop hre3.1 hw_ge
      rw [hre3.2, hκe] at hcm
      rw [hNw, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * k + wo < 0)).trans_le hEw), add_zero,
          show -2 * (M.r e) ^ 3 * w = HahnSeries.C (-2 : κ) * ((M.r e) ^ 3 * w) by
            rw [← hneg2]; ring,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
      ring
    have hcP := hdom_eq uP EP a huP_ne rfl (by omega) hEP hNP
    have hcM := hdom_eq uM EM b huM_ne rfl (by omega) hEM hNM
    rw [hnorm.coeff_Dt_sq uP (-3 * k + a)] at hcP
    rw [hnorm.coeff_Dt_sq uM (-3 * k + b)] at hcM
    by_cases ha0 : a = 0
    · -- Nontrue (`a = 0, b = 2 * k`):
      have hb2k : b = 2 * k := by omega
      have huP0 : uP.coeff 0 ≠ 0 := by
        rw [← ha0]; exact HahnSeries.coeff_order_eq_zero.not.mpr huP_ne
      -- Check `2 * k = M.m_t` (`b = M.m_t`), else `-3 * k + 2 * k + 2 * m_t = 2 * k` fails!
      by_cases hmt : M.m_t = 2 * k
      · exact Or.inl ⟨hmt, Or.inl huP0⟩
      · exfalso
        -- In `hcM`, if `-3 * k + b + 2 * M.m_t ≠ b`, `uM.coeff (-3 * k + b + 2 * M.m_t)` with `-3 * k + 2 * M.m_t < 0`?
        -- Wait: check `-3 * k + 2 * M.m_t`: from `hcP` (`a = 0`), `uP.coeff (-3 * k + 2 * M.m_t) ≠ 0`, so `0 ≤ -3 * k + 2 * M.m_t`,
        -- and `(-3 * k + 2 * M.m_t) ≠ 0` (else LHS of `hcP` has factor `(-3 * k + 2 * M.m_t : κ) = 0` while RHS `-2 * κe^3 * uP.coeff 0 ≠ 0`!)!
        -- Thus `1 ≤ 2 * M.m_t - 3 * k`, so `2 * M.m_t > 3 * k`, meaning `-3 * k + b + 2 * M.m_t > b`!
        -- Better yet, examine `(M.Dt (M.Dt uM)).coeff (b - 2 * M.m_t)` directly:
        have hlhs_ne : (M.Dt (M.Dt uM)).coeff (b - 2 * M.m_t) ≠ 0 := by
          rw [hnorm.coeff_Dt_sq uM (b - 2 * M.m_t),
              show (b - 2 * M.m_t + 2 * M.m_t : ℤ) = b by omega,
              show (b - 2 * M.m_t + M.m_t : ℤ) = b - M.m_t by omega]
          exact mul_ne_zero
            (mul_ne_zero
              (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega))))
                (Int.cast_ne_zero.mpr (by omega)))
              (Int.cast_ne_zero.mpr (by omega)))
            (HahnSeries.coeff_order_eq_zero.not.mpr huM_ne)
        have hrhs_ge : ((-k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
          rw [hNM]
          refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -k ≤ 0)).trans hEM)
          rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by omega : -k ≤ (0 + -3 * k) + b)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) huM_ge)
        have h2m_le_3k : 2 * M.m_t ≤ 3 * k := by
          by_contra hgt
          exact hlhs_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : b - 2 * M.m_t < -k)).trans_le hrhs_ge))
        -- Meanwhile `hcP` at `a = 0` forces `1 ≤ 2 * M.m_t - 3 * k`:
        rw [ha0, add_zero] at hcP
        have hrhsP_ne : -2 * κe ^ 3 * uP.coeff 0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκe_ne)) huP0
        by_cases h3k : 2 * M.m_t = 3 * k
        · rw [show (-3 * k + 2 * M.m_t : ℤ) = 0 by omega, Int.cast_zero, mul_zero, zero_mul,
              zero_mul] at hcP
          exact hrhsP_ne hcP.symm
        · have hneg_idx : -3 * k + 2 * M.m_t < 0 := by omega
          rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr hneg_idx).trans_le huP_nn), mul_zero] at hcP
          exact hrhsP_ne hcP.symm
    · by_cases hb0 : b = 0
      · -- Nontrue (`b = 0, a = 2 * k`): symmetric!
        have ha2k : a = 2 * k := by omega
        have huM0 : uM.coeff 0 ≠ 0 := by
          rw [← hb0]; exact HahnSeries.coeff_order_eq_zero.not.mpr huM_ne
        by_cases hmt : M.m_t = 2 * k
        · exact Or.inl ⟨hmt, Or.inr huM0⟩
        · exfalso
          have hlhs_ne : (M.Dt (M.Dt uP)).coeff (a - 2 * M.m_t) ≠ 0 := by
            rw [hnorm.coeff_Dt_sq uP (a - 2 * M.m_t),
                show (a - 2 * M.m_t + 2 * M.m_t : ℤ) = a by omega,
                show (a - 2 * M.m_t + M.m_t : ℤ) = a - M.m_t by omega]
            exact mul_ne_zero
              (mul_ne_zero
                (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega))))
                  (Int.cast_ne_zero.mpr (by omega)))
                (Int.cast_ne_zero.mpr (by omega)))
              (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne)
          have hrhs_ge : ((-k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
            rw [hNP]
            refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -k ≤ 0)).trans hEP)
            rw [hneg2]
            exact (WithTop.coe_le_coe.mpr (by omega : -k ≤ (0 + -3 * k) + a)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) huP_ge)
          have h2m_le_3k : 2 * M.m_t ≤ 3 * k := by
            by_contra hgt
            exact hlhs_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : a - 2 * M.m_t < -k)).trans_le hrhs_ge))
          rw [hb0, add_zero] at hcM
          have hrhsM_ne : -2 * κe ^ 3 * uM.coeff 0 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκe_ne)) huM0
          by_cases h3k : 2 * M.m_t = 3 * k
          · rw [show (-3 * k + 2 * M.m_t : ℤ) = 0 by omega, Int.cast_zero, mul_zero, zero_mul,
                zero_mul] at hcM
            exact hrhsM_ne hcM.symm
          · have hneg_idx : -3 * k + 2 * M.m_t < 0 := by omega
            rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
                  ((WithTop.coe_lt_coe.mpr hneg_idx).trans_le huM_nn), mul_zero] at hcM
            exact hrhsM_ne hcM.symm
      · -- True pair (`1 ≤ a`, `1 ≤ b`, `a + b = 2 * k`):
        have ha_pos : 1 ≤ a := by omega
        have hb_pos : 1 ≤ b := by omega
        -- `hcP` requires `-3 * k + a + 2 * M.m_t ≥ a`, i.e., `2 * M.m_t ≥ 3 * k`:
        have h2m_ge_3k : 3 * k ≤ 2 * M.m_t := by
          by_contra hlt
          rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : -3 * k + a + 2 * M.m_t < a)).trans_le huP_ge),
              mul_zero] at hcP
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκe_ne))
            (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne) hcP.symm
        -- And either `a ≠ M.m_t` or `b ≠ M.m_t` (if `a = M.m_t` and `b = M.m_t`, `2 * M.m_t = 2 * k < 3 * k`, impossible!):
        have h2m_le_3k : 2 * M.m_t ≤ 3 * k := by
          by_contra hgt
          by_cases ham : a = M.m_t
          · have hbm : b ≠ M.m_t := by omega
            have hlhs_ne : (M.Dt (M.Dt uM)).coeff (b - 2 * M.m_t) ≠ 0 := by
              rw [hnorm.coeff_Dt_sq uM (b - 2 * M.m_t),
                  show (b - 2 * M.m_t + 2 * M.m_t : ℤ) = b by omega,
                  show (b - 2 * M.m_t + M.m_t : ℤ) = b - M.m_t by omega]
              exact mul_ne_zero
                (mul_ne_zero
                  (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega))))
                    (Int.cast_ne_zero.mpr (by omega)))
                  (Int.cast_ne_zero.mpr (by omega)))
                (HahnSeries.coeff_order_eq_zero.not.mpr huM_ne)
            have hrhs_ge : ((-3 * k + b : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
              rw [hNM]
              refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -3 * k + b ≤ 0)).trans hEM)
              rw [hneg2]
              exact (WithTop.coe_le_coe.mpr (by omega : -3 * k + b ≤ (0 + -3 * k) + b)).trans
                (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) huM_ge)
            exact hlhs_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : b - 2 * M.m_t < -3 * k + b)).trans_le hrhs_ge))
          · have hlhs_ne : (M.Dt (M.Dt uP)).coeff (a - 2 * M.m_t) ≠ 0 := by
              rw [hnorm.coeff_Dt_sq uP (a - 2 * M.m_t),
                  show (a - 2 * M.m_t + 2 * M.m_t : ℤ) = a by omega,
                  show (a - 2 * M.m_t + M.m_t : ℤ) = a - M.m_t by omega]
              exact mul_ne_zero
                (mul_ne_zero
                  (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega))))
                    (Int.cast_ne_zero.mpr (by omega)))
                  (Int.cast_ne_zero.mpr (by omega)))
                (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne)
            have hrhs_ge : ((-3 * k + a : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
              rw [hNP]
              refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -3 * k + a ≤ 0)).trans hEP)
              rw [hneg2]
              exact (WithTop.coe_le_coe.mpr (by omega : -3 * k + a ≤ (0 + -3 * k) + a)).trans
                (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) huP_ge)
            exact hlhs_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : a - 2 * M.m_t < -3 * k + a)).trans_le hrhs_ge))
        have h3k_eq : 2 * M.m_t = 3 * k := by omega
        rw [show (-3 * k + a + 2 * M.m_t : ℤ) = a by omega,
            show (-3 * k + a + M.m_t : ℤ) = a - M.m_t by omega] at hcP
        rw [show (-3 * k + b + 2 * M.m_t : ℤ) = b by omega,
            show (-3 * k + b + M.m_t : ℤ) = b - M.m_t by omega] at hcM
        have hcP' := mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne) hcP
        have hcM' := mul_right_cancel₀ (HahnSeries.coeff_order_eq_zero.not.mpr huM_ne) hcM
        have hab_eq : a = b := by
          have hdiff : ((((M.m_t : ℤ) : κ)⁻¹) ^ 2) *
              ((((a - b) * (a + b - M.m_t) : ℤ) : κ)) = 0 := by
            push_cast
            have h1 := hcP'.trans hcM'.symm
            push_cast at h1
            linear_combination h1
          have h0 : ((a - b) * (a + b - M.m_t) : ℤ) = 0 :=
            Int.cast_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
              (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega)))))
          have hsum_ne : a + b - M.m_t ≠ 0 := by omega
          have hsub0 : a - b = 0 := (mul_eq_zero.mp h0).resolve_right hsum_ne
          omega
        have hak : a = k := by omega
        have hbk : b = k := by omega
        rw [hak] at hcP'
        exact Or.inr ⟨h3k_eq, hak, hbk, hcP'⟩
  -- Apply `hbinary` to both pairs `0 = (0,1)` and `5 = (2,3)`:
  have hbin0 := hbinary 0 (M.qP 1 - M.qP 0) (M.qM 1 - M.qM 0) E0P E0M κ0
    rfl rfl hκ0_ne
    (orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0))
    (orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0))
    hE0P hE0M (M.ZL_eq_qP_sub_mul_qM_sub 0).symm hN0P hN0M
  have hbin5 := hbinary 5 (M.qP 3 - M.qP 2) (M.qM 3 - M.qM 2) E5P E5M κ5
    hd5_eq_k rfl (by rw [hκ5_eq]; exact neg_ne_zero.mpr hκ0_ne)
    (orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2))
    (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2))
    hE5P hE5M (M.ZL_eq_qP_sub_mul_qM_sub 5).symm hN5P hN5M
  have hboth_nontrue : M.m_t = 2 * k ∧
      ((M.qP 1 - M.qP 0).coeff 0 ≠ 0 ∨ (M.qM 1 - M.qM 0).coeff 0 ≠ 0) ∧
      ((M.qP 3 - M.qP 2).coeff 0 ≠ 0 ∨ (M.qM 3 - M.qM 2).coeff 0 ≠ 0) := by
    rcases hbin0 with ⟨hmt, hnt0⟩ | ⟨h3k, _, _, hbal0⟩
    · rcases hbin5 with ⟨_, hnt5⟩ | ⟨h3k5, _, _, _⟩
      · exact ⟨hmt, hnt0, hnt5⟩
      · omega
    · rcases hbin5 with ⟨hmt5, _⟩ | ⟨_, _, _, hbal5⟩
      · omega
      · exfalso
        rw [hκ5_eq] at hbal5
        have h4 : (4 : κ) * κ0 ^ 3 = 0 := by linear_combination hbal0 - hbal5
        exact mul_ne_zero (by norm_num : (4 : κ) ≠ 0) (pow_ne_zero 3 hκ0_ne) h4
  obtain ⟨hmt_2k, hnt0, hnt5⟩ := hboth_nontrue
  -- Second-order reciprocal residue for each nontrue binary pair (`r e - single (-k) κe` has orderTop `≥ 0`
  -- and `.coeff 0 = -(8/3) * κe^4`):
  have hpair_second : ∀ (e : Fin 6) (w_nz w_z Enz Ez : LaurentSeries κ) (κe : κ),
      (M.d e).order = k →
      (M.r e).coeff (-k) = κe →
      κe ≠ 0 →
      ((0 : ℤ) : WithTop ℤ) ≤ w_nz.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ w_z.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ Enz.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ Ez.orderTop →
      w_nz.coeff 0 ≠ 0 →
      w_nz * w_z = M.ZL e →
      M.Dt (M.Dt w_nz) = -2 * (M.r e) ^ 3 * w_nz + Enz →
      M.Dt (M.Dt w_z) = -2 * (M.r e) ^ 3 * w_z + Ez →
      (((0 : ℤ) : WithTop ℤ) ≤ (M.r e - HahnSeries.single (-k) κe).orderTop) ∧
      (M.r e - HahnSeries.single (-k) κe).coeff 0 = -(8 : κ) * ((3 : κ)⁻¹) * κe ^ 4 := by
    intro e w_nz w_z Enz Ez κe hde hκe hκe_ne hnz_nn hz_nn hEnz hEz hA_ne hprod hNnz hNz
    let A := w_nz.coeff 0
    obtain ⟨hnz_ne, hnz_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hnz_nn, hA_ne⟩
    have hZe_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1, hde]
    obtain ⟨hz_ge, hz_c⟩ := orderTop_and_coeff_of_mul_eq hnz_ne hnz_ord0 hZe_ge hprod
    rw [sub_zero] at hz_ge hz_c
    have hZc : (M.ZL e).coeff (2 * k) = (κe⁻¹) ^ 2 := by
      rw [← hde, (M.order_ZL_and_coeff e).2, hde, hκe]
    rw [hZc] at hz_c
    let a := w_z.coeff (2 * k)
    have ha_eq : a = (κe⁻¹) ^ 2 * A⁻¹ := hz_c
    have ha_ne : a ≠ 0 := by
      rw [ha_eq]; exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκe_ne)) (inv_ne_zero hA_ne)
    have hre3 := hr_pow3 e k hde
    -- `Dt^2 w_nz` has orderTop `≥ -3 * k` and `.coeff (-3 * k) = -2 * κe^3 * A`:
    have hDt_nz_ge : ((-3 * k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt w_nz)).orderTop := by
      rw [hNnz]
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -3 * k ≤ 0)).trans hEnz)
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -3 * k ≤ (0 + -3 * k) + 0)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) hnz_nn)
    have hDt_nz_c : (M.Dt (M.Dt w_nz)).coeff (-3 * k) = -2 * κe ^ 3 * A := by
      have hcm := coeff_mul_at_sum_orderTop hre3.1 hnz_nn
      rw [add_zero, hre3.2, hκe] at hcm
      rw [hNnz, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -3 * k < 0)).trans_le hEnz), add_zero,
          show -2 * (M.r e) ^ 3 * w_nz = HahnSeries.C (-2 : κ) * ((M.r e) ^ 3 * w_nz) by
            rw [← hneg2]; ring,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
      dsimp only [A]; ring
    -- `Dt^2 w_z` has orderTop `≥ -k` and `.coeff (-k) = -2 * κe^3 * a`:
    have hDt_z_ge : ((-k : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt w_z)).orderTop := by
      rw [hNz]
      refine orderTop_add_ge ?_ ((WithTop.coe_le_coe.mpr (by omega : -k ≤ 0)).trans hEz)
      rw [hneg2]
      exact (WithTop.coe_le_coe.mpr (by omega : -k ≤ (0 + -3 * k) + 2 * k)).trans
        (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hre3.1) hz_ge)
    have hDt_z_c : (M.Dt (M.Dt w_z)).coeff (-k) = -2 * κe ^ 3 * a := by
      have hcm := coeff_mul_at_sum_orderTop hre3.1 hz_ge
      rw [show (-3 * k + 2 * k : ℤ) = -k by omega, hre3.2, hκe] at hcm
      rw [hNz, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : -k < 0)).trans_le hEz), add_zero,
          show -2 * (M.r e) ^ 3 * w_z = HahnSeries.C (-2 : κ) * ((M.r e) ^ 3 * w_z) by
            rw [← hneg2]; ring,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hcm]
      dsimp only [a]; ring
    -- Deduce `k ≤ w_nz_rel.orderTop` with `w_nz_rel.coeff k = 8 * κe^3`,
    -- and `k ≤ w_z_rel.orderTop` with `w_z_rel.coeff k = -(8/3) * κe^3`:
    let w_nz_rel : LaurentSeries κ := HahnSeries.C (A⁻¹) * w_nz - 1
    let w_z_rel : LaurentSeries κ := HahnSeries.C (a⁻¹) * HahnSeries.single (-2 * k) 1 * w_z - 1
    have hk_ne_κ : ((k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h2k_ne_κ : ((2 * k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hnz_rel_k : ((k : ℤ) : WithTop ℤ) ≤ w_nz_rel.orderTop ∧
        w_nz_rel.coeff k = (8 : κ) * κe ^ 3 := by
      refine ⟨(le_orderTop_iff_coeff_eq_zero _ _).mpr fun j hj => ?_, ?_⟩
      · by_cases hj0 : j ≤ 0
        · by_cases hjeq : j = 0
          · subst hjeq
            dsimp only [w_nz_rel]
            rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
                inv_mul_cancel₀ hA_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
                HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
          · have hjneg : j < 0 := by omega
            have h0 : ((0 : ℤ) : WithTop ℤ) ≤ w_nz_rel.orderTop :=
              orderTop_sub_ge
                (by rw [show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge (orderTop_C_nonneg _) hnz_nn)
                (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le h0)
        · -- `1 ≤ j < k`: `(Dt^2 w_nz).coeff (j - 4 * k) = 0`:
          have hc0 : (M.Dt (M.Dt w_nz)).coeff (j - 4 * k) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : j - 4 * k < -3 * k)).trans_le hDt_nz_ge)
          rw [hnorm.coeff_Dt_sq w_nz (j - 4 * k), hmt_2k,
              show (j - 4 * k + 2 * (2 * k) : ℤ) = j by omega,
              show (j - 4 * k + 2 * k : ℤ) = j - 2 * k by omega] at hc0
          have hwj0 : w_nz.coeff j = 0 :=
            (mul_eq_zero.mp hc0).resolve_left
              (mul_ne_zero
                (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
                  (Int.cast_ne_zero.mpr (by omega)))
                (Int.cast_ne_zero.mpr (by omega)))
          dsimp only [w_nz_rel]
          rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              hwj0, mul_zero, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
              HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · -- `j = k`:
        have hck := hDt_nz_c
        rw [hnorm.coeff_Dt_sq w_nz (-3 * k), hmt_2k,
            show (-3 * k + 2 * (2 * k) : ℤ) = k by omega,
            show (-3 * k + 2 * k : ℤ) = -k by omega] at hck
        dsimp only [w_nz_rel]
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
        have hfac : ((((2 * k : ℤ) : κ)⁻¹) ^ 2 * ((k : ℤ) : κ) * ((-k : ℤ) : κ)) = -(4 : κ)⁻¹ := by
          push_cast at h2k_ne_κ ⊢; field_simp [hk_ne_κ]; ring
        rw [hfac] at hck
        have hA_inv : A⁻¹ * A = 1 := inv_mul_cancel₀ hA_ne
        linear_combination -(4 : κ) * A⁻¹ * hck + (8 : κ) * κe ^ 3 * hA_inv
    have hz_rel_k : ((k : ℤ) : WithTop ℤ) ≤ w_z_rel.orderTop ∧
        w_z_rel.coeff k = -(8 : κ) * ((3 : κ)⁻¹) * κe ^ 3 := by
      refine ⟨(le_orderTop_iff_coeff_eq_zero _ _).mpr fun j hj => ?_, ?_⟩
      · by_cases hj0 : j ≤ 0
        · by_cases hjeq : j = 0
          · subst hjeq
            dsimp only [w_z_rel]
            rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
                HahnSeries.coeff_single_mul, show (0 - -2 * k : ℤ) = 2 * k by omega, one_mul,
                inv_mul_cancel₀ ha_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
                HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
          · have hjneg : j < 0 := by omega
            have h0 : ((0 : ℤ) : WithTop ℤ) ≤
                (HahnSeries.C (a⁻¹) * HahnSeries.single (-2 * k) 1 * w_z).orderTop := by
              refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * k) + 2 * k)).trans
                (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hz_ge)
              rw [HahnSeries.orderTop_single one_ne_zero]
            have h0' : ((0 : ℤ) : WithTop ℤ) ≤ w_z_rel.orderTop :=
              orderTop_sub_ge h0
                (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)
            exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le h0')
        · -- `1 ≤ j < k`: `(Dt^2 w_z).coeff (j - 2 * k) = 0`:
          have hc0 : (M.Dt (M.Dt w_z)).coeff (j - 2 * k) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : j - 2 * k < -k)).trans_le hDt_z_ge)
          rw [hnorm.coeff_Dt_sq w_z (j - 2 * k), hmt_2k,
              show (j - 2 * k + 2 * (2 * k) : ℤ) = j + 2 * k by omega,
              show (j - 2 * k + 2 * k : ℤ) = j by omega] at hc0
          have hwj0 : w_z.coeff (j + 2 * k) = 0 :=
            (mul_eq_zero.mp hc0).resolve_left
              (mul_ne_zero
                (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
                  (Int.cast_ne_zero.mpr (by omega)))
                (Int.cast_ne_zero.mpr (by omega)))
          dsimp only [w_z_rel]
          rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul, show (j - -2 * k : ℤ) = j + 2 * k by omega, one_mul,
              hwj0, mul_zero, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
              HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · -- `j = k`:
        have hck := hDt_z_c
        rw [hnorm.coeff_Dt_sq w_z (-k), hmt_2k,
            show (-k + 2 * (2 * k) : ℤ) = 3 * k by omega,
            show (-k + 2 * k : ℤ) = k by omega] at hck
        dsimp only [w_z_rel]
        rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, show (k - -2 * k : ℤ) = 3 * k by omega, one_mul,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne (by omega), sub_zero]
        have hfac : ((((2 * k : ℤ) : κ)⁻¹) ^ 2 * ((3 * k : ℤ) : κ) * ((k : ℤ) : κ)) =
            (3 : κ) * (4 : κ)⁻¹ := by
          push_cast at h2k_ne_κ ⊢; field_simp [hk_ne_κ]; ring
        rw [hfac] at hck
        have ha_inv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_ne
        apply mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
        calc (3 : κ) * (a⁻¹ * w_z.coeff (3 * k))
            = (4 : κ) * a⁻¹ * ((3 : κ) * (4 : κ)⁻¹ * w_z.coeff (3 * k)) := by norm_num; ring
          _ = (4 : κ) * a⁻¹ * (-2 * κe ^ 3 * a) := by rw [hck]
          _ = -(8 : κ) * κe ^ 3 * (a⁻¹ * a) := by ring
          _ = (3 : κ) * (-(8 : κ) * (3 : κ)⁻¹ * κe ^ 3) := by rw [ha_inv]; norm_num; ring
    -- Apply `rel_inv_sqrt_taylor` to `(1 + δe) * (1 + ρe)^2 = 1`:
    let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * k) 1 * M.ZL e - 1
    let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single k 1 * M.r e - 1
    have hδe_prod : 1 + δe = (1 + w_nz_rel) * (1 + w_z_rel) := by
      dsimp only [δe, w_nz_rel, w_z_rel]
      rw [← hprod]
      have hc_id : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) =
          HahnSeries.C (A⁻¹) * HahnSeries.C (a⁻¹) := by
        rw [← map_mul]; congr 1
        have h1 : A⁻¹ * a⁻¹ * (A * a) = (A⁻¹ * A) * (a⁻¹ * a) := by ring
        rw [inv_mul_cancel₀ hA_ne, inv_mul_cancel₀ ha_ne, one_mul] at h1
        apply mul_right_cancel₀ (mul_ne_zero hA_ne ha_ne)
        rw [h1, ha_eq]
        calc κe ^ 2 * (A * ((κe⁻¹) ^ 2 * A⁻¹))
            = (A * A⁻¹) * (κe * κe⁻¹) ^ 2 := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hκe_ne]; ring
      rw [hc_id]; ring
    have hδe_eq : δe = w_nz_rel + w_z_rel + w_nz_rel * w_z_rel := by
      linear_combination hδe_prod
    have hδe_k : ((k : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
      rw [hδe_eq]
      refine orderTop_add_ge (orderTop_add_ge hnz_rel_k.1 hz_rel_k.1) ?_
      exact (WithTop.coe_le_coe.mpr (by omega : k ≤ k + k)).trans
        (orderTop_mul_ge hnz_rel_k.1 hz_rel_k.1)
    have hδe_c : δe.coeff k = (16 : κ) * ((3 : κ)⁻¹) * κe ^ 3 := by
      have hquad : ((2 * k : ℤ) : WithTop ℤ) ≤ (w_nz_rel * w_z_rel).orderTop := by
        rw [show (2 * k : ℤ) = k + k by omega]; exact orderTop_mul_ge hnz_rel_k.1 hz_rel_k.1
      rw [hδe_eq, HahnSeries.coeff_add, HahnSeries.coeff_add,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : k < 2 * k)).trans_le hquad),
          add_zero, hnz_rel_k.2, hz_rel_k.2]
      norm_num; ring
    have hre_ge : ((-k : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← hde, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have hρe_1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤
          (HahnSeries.C (κe⁻¹) * HahnSeries.single k 1 * M.r e).orderTop := by
        refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + k) + -k)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
        rw [HahnSeries.orderTop_single one_ne_zero]
      refine succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
      rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, show (0 - k : ℤ) = -k by omega, one_mul, hκe,
          inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
          HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    have hrel_e : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
      dsimp only [δe, ρe]
      have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
        rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
      have h2 : (HahnSeries.single (-2 * k) (1 : κ)) * (HahnSeries.single k 1) ^ 2 = 1 := by
        rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
            show (-2 * k + (k + k) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
      have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
      calc (1 + (HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * k) 1 * M.ZL e - 1)) *
              (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single k 1 * M.r e - 1)) ^ 2
          = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
              (HahnSeries.single (-2 * k) 1 * HahnSeries.single k 1 ^ 2) *
              (M.ZL e * (M.r e) ^ 2) := by ring
        _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
    obtain ⟨hρe_k, hρδ_2k, _, _⟩ := rel_inv_sqrt_taylor hk_pos hδe_k hρe_1 hrel_e
    have hρe_c : ρe.coeff k = -(8 : κ) * ((3 : κ)⁻¹) * κe ^ 3 := by
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : k < 2 * k)).trans_le hρδ_2k)
      rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hδe_c] at hc0
      linear_combination hc0
    have hr_sub_eq : M.r e - HahnSeries.single (-k) κe =
        HahnSeries.C κe * (HahnSeries.single (-k) 1 * ρe) := by
      dsimp only [ρe]
      have hC1 : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C (κe⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
      have hS1 : (HahnSeries.single (-k) (1 : κ)) * HahnSeries.single k 1 = 1 := by
        rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
      have hS_κ : HahnSeries.single (-k) κe =
          HahnSeries.C κe * HahnSeries.single (-k) 1 := by
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rw [hS_κ]
      calc M.r e - HahnSeries.C κe * HahnSeries.single (-k) 1
          = (HahnSeries.C κe * HahnSeries.C κe⁻¹) *
              (HahnSeries.single (-k) 1 * HahnSeries.single k 1) * M.r e -
              HahnSeries.C κe * HahnSeries.single (-k) 1 := by
            rw [hC1, hS1, one_mul, one_mul]
        _ = HahnSeries.C κe * (HahnSeries.single (-k) 1 *
              (HahnSeries.C κe⁻¹ * HahnSeries.single k 1 * M.r e - 1)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hr_sub_eq]
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + (-k + k))).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge ?_ hρe_k))
      rw [HahnSeries.orderTop_single one_ne_zero]
    · rw [hr_sub_eq, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
          HahnSeries.coeff_single_mul, sub_neg_eq_add, zero_add, one_mul, hρe_c]
      ring
  have hr0_sec : (((0 : ℤ) : WithTop ℤ) ≤ (M.r 0 - HahnSeries.single (-k) κ0).orderTop) ∧
      (M.r 0 - HahnSeries.single (-k) κ0).coeff 0 = -(8 : κ) * ((3 : κ)⁻¹) * κ0 ^ 4 := by
    rcases hnt0 with huP0 | huM0
    · exact hpair_second 0 (M.qP 1 - M.qP 0) (M.qM 1 - M.qM 0) E0P E0M κ0
        rfl rfl hκ0_ne
        (orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0))
        (orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0))
        hE0P hE0M huP0 (M.ZL_eq_qP_sub_mul_qM_sub 0).symm hN0P hN0M
    · exact hpair_second 0 (M.qM 1 - M.qM 0) (M.qP 1 - M.qP 0) E0M E0P κ0
        rfl rfl hκ0_ne
        (orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0))
        (orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0))
        hE0M hE0P huM0 (by rw [mul_comm]; exact (M.ZL_eq_qP_sub_mul_qM_sub 0).symm) hN0M hN0P
  have hr5_sec : (((0 : ℤ) : WithTop ℤ) ≤ (M.r 5 - HahnSeries.single (-k) κ5).orderTop) ∧
      (M.r 5 - HahnSeries.single (-k) κ5).coeff 0 = -(8 : κ) * ((3 : κ)⁻¹) * κ5 ^ 4 := by
    rcases hnt5 with hwP0 | hwM0
    · exact hpair_second 5 (M.qP 3 - M.qP 2) (M.qM 3 - M.qM 2) E5P E5M κ5
        hd5_eq_k rfl (by rw [hκ5_eq]; exact neg_ne_zero.mpr hκ0_ne)
        (orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2))
        (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2))
        hE5P hE5M hwP0 (M.ZL_eq_qP_sub_mul_qM_sub 5).symm hN5P hN5M
    · exact hpair_second 5 (M.qM 3 - M.qM 2) (M.qP 3 - M.qP 2) E5M E5P κ5
        hd5_eq_k rfl (by rw [hκ5_eq]; exact neg_ne_zero.mpr hκ0_ne)
        (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2))
        (orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2))
        hE5M hE5P hwM0 (by rw [mul_comm]; exact (M.ZL_eq_qP_sub_mul_qM_sub 5).symm) hN5M hN5P
  have hr05_sum_eq : M.r 0 + M.r 5 =
      (M.r 0 - HahnSeries.single (-k) κ0) + (M.r 5 - HahnSeries.single (-k) κ5) := by
    have hS0 : HahnSeries.single (-k) κ0 + HahnSeries.single (-k) κ5 = 0 := by
      rw [← HahnSeries.single_add, hpot_k]; simp
    linear_combination hS0
  have hr05_nn : ((0 : ℤ) : WithTop ℤ) ≤ (M.r 0 + M.r 5).orderTop := by
    rw [hr05_sum_eq]; exact orderTop_add_ge hr0_sec.1 hr5_sec.1
  have hr05_c0 : (M.r 0 + M.r 5).coeff 0 = -(16 : κ) * ((3 : κ) * β ^ 4)⁻¹ := by
    rw [hr05_sum_eq, HahnSeries.coeff_add, hr0_sec.2, hr5_sec.2, hκ5_eq, hκ0_eq,
        mul_inv, inv_pow]
    ring
  -- Finally, prove analyticity in `τ = z^k` (`(qP i).coeff m = 0 ∧ (qM i).coeff m = 0` for `¬(k ∣ m)`):
  have hq_van : ∀ (i : Fin 4) (m : ℤ), ¬(k ∣ m) →
      (M.qP i).coeff m = 0 ∧ (M.qM i).coeff m = 0 := by
    have hmem1 : (1 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hmem2 : (2 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hmem3 : (3 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hmem4 : (4 : Fin 6) ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hS_pos_neg : (HahnSeries.single (2 * k) (1 : κ)) * HahnSeries.single (-2 * k) 1 = 1 := by
      rw [HahnSeries.single_mul_single, mul_one, show (2 * k + -2 * k : ℤ) = 0 by omega,
          HahnSeries.single_zero_one]
    have hS_neg_pos : (HahnSeries.single (-2 * k) (1 : κ)) * HahnSeries.single (2 * k) 1 = 1 := by
      rw [HahnSeries.single_mul_single, mul_one, show (-2 * k + 2 * k : ℤ) = 0 by omega,
          HahnSeries.single_zero_one]
    -- Choose `(X0, Y0)` and `(X5, Y5)` without `if` / `classical`:
    have hex0 : ∃ X0 Y0 : LaurentSeries κ,
        ((0 : ℤ) : WithTop ℤ) ≤ X0.orderTop ∧
        X0.coeff 0 ≠ 0 ∧
        X0 * (HahnSeries.single (2 * k) 1 * Y0) = M.ZL 0 ∧
        ((X0 = M.qP 1 - M.qP 0 ∧ HahnSeries.single (2 * k) 1 * Y0 = M.qM 1 - M.qM 0) ∨
         (X0 = M.qM 1 - M.qM 0 ∧ HahnSeries.single (2 * k) 1 * Y0 = M.qP 1 - M.qP 0)) := by
      rcases hnt0 with h0P | h0M
      · refine ⟨M.qP 1 - M.qP 0, HahnSeries.single (-2 * k) 1 * (M.qM 1 - M.qM 0),
          orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0), h0P, ?_,
          Or.inl ⟨rfl, by rw [← mul_assoc, hS_pos_neg, one_mul]⟩⟩
        rw [← mul_assoc (HahnSeries.single (2 * k) 1), hS_pos_neg, one_mul]
        exact (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
      · refine ⟨M.qM 1 - M.qM 0, HahnSeries.single (-2 * k) 1 * (M.qP 1 - M.qP 0),
          orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0), h0M, ?_,
          Or.inr ⟨rfl, by rw [← mul_assoc, hS_pos_neg, one_mul]⟩⟩
        rw [← mul_assoc (HahnSeries.single (2 * k) 1), hS_pos_neg, one_mul, mul_comm]
        exact (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
    obtain ⟨X0, Y0, hX0_nn, hX0_c0_ne, hX0Y0_prod, h0_cases⟩ := hex0
    have hex5 : ∃ X5 Y5 : LaurentSeries κ,
        ((0 : ℤ) : WithTop ℤ) ≤ X5.orderTop ∧
        X5.coeff 0 ≠ 0 ∧
        X5 * (HahnSeries.single (2 * k) 1 * Y5) = M.ZL 5 ∧
        ((X5 = M.qP 3 - M.qP 2 ∧ HahnSeries.single (2 * k) 1 * Y5 = M.qM 3 - M.qM 2) ∨
         (X5 = M.qM 3 - M.qM 2 ∧ HahnSeries.single (2 * k) 1 * Y5 = M.qP 3 - M.qP 2)) := by
      rcases hnt5 with h5P | h5M
      · refine ⟨M.qP 3 - M.qP 2, HahnSeries.single (-2 * k) 1 * (M.qM 3 - M.qM 2),
          orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 2), h5P, ?_,
          Or.inl ⟨rfl, by rw [← mul_assoc, hS_pos_neg, one_mul]⟩⟩
        rw [← mul_assoc (HahnSeries.single (2 * k) 1), hS_pos_neg, one_mul]
        exact (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
      · refine ⟨M.qM 3 - M.qM 2, HahnSeries.single (-2 * k) 1 * (M.qP 3 - M.qP 2),
          orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2), h5M, ?_,
          Or.inr ⟨rfl, by rw [← mul_assoc, hS_pos_neg, one_mul]⟩⟩
        rw [← mul_assoc (HahnSeries.single (2 * k) 1), hS_pos_neg, one_mul, mul_comm]
        exact (M.ZL_eq_qP_sub_mul_qM_sub 5).symm
    obtain ⟨X5, Y5, hX5_nn, hX5_c0_ne, hX5Y5_prod, h5_cases⟩ := hex5
    let SP : LaurentSeries κ := M.qP 0 + M.qP 1
    let SM : LaurentSeries κ := M.qM 0 + M.qM 1
    have hY0_nn : ((0 : ℤ) : WithTop ℤ) ≤ Y0.orderTop := by
      obtain ⟨hX0_ne, hX0_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hX0_nn, hX0_c0_ne⟩
      have hZ0_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (M.ZL 0).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0), (M.order_ZL_and_coeff 0).1]
      obtain ⟨hge, _⟩ := orderTop_and_coeff_of_mul_eq hX0_ne hX0_ord0 hZ0_ge hX0Y0_prod
      rw [sub_zero] at hge
      have hY_eq : Y0 = HahnSeries.single (-2 * k) 1 * (HahnSeries.single (2 * k) 1 * Y0) := by
        rw [← mul_assoc, hS_neg_pos, one_mul]
      rw [hY_eq]
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + 2 * k)).trans
        (orderTop_mul_ge ?_ hge)
      rw [HahnSeries.orderTop_single one_ne_zero]
    have hY5_nn : ((0 : ℤ) : WithTop ℤ) ≤ Y5.orderTop := by
      obtain ⟨hX5_ne, hX5_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hX5_nn, hX5_c0_ne⟩
      have hZ5_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ (M.ZL 5).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 5),
            (M.order_ZL_and_coeff 5).1, hd5_eq_k]
      obtain ⟨hge, _⟩ := orderTop_and_coeff_of_mul_eq hX5_ne hX5_ord0 hZ5_ge hX5Y5_prod
      rw [sub_zero] at hge
      have hY_eq : Y5 = HahnSeries.single (-2 * k) 1 * (HahnSeries.single (2 * k) 1 * Y5) := by
        rw [← mul_assoc, hS_neg_pos, one_mul]
      rw [hY_eq]
      refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + 2 * k)).trans
        (orderTop_mul_ge ?_ hge)
      rw [HahnSeries.orderTop_single one_ne_zero]
    have hSP_nn : ((0 : ℤ) : WithTop ℤ) ≤ SP.orderTop :=
      orderTop_add_ge (M.qP_orderTop_nonneg 0) (M.qP_orderTop_nonneg 1)
    have hSM_nn : ((0 : ℤ) : WithTop ℤ) ≤ SM.orderTop :=
      orderTop_add_ge (M.qM_orderTop_nonneg 0) (M.qM_orderTop_nonneg 1)
    -- Every `qP i, qM i` reconstructs linearly from `SP, SM, X0, single (2*k) 1 * Y0, X5, single (2*k) 1 * Y5`:
    have hq_from_6 : ∀ (N0 : ℤ),
        (∀ j < N0, ¬(k ∣ j) →
          SP.coeff j = 0 ∧ SM.coeff j = 0 ∧
          X0.coeff j = 0 ∧ Y0.coeff j = 0 ∧
          X5.coeff j = 0 ∧ Y5.coeff j = 0) →
        ∀ (i : Fin 4) (j : ℤ), j < N0 → ¬(k ∣ j) →
          (M.qP i).coeff j = 0 ∧ (M.qM i).coeff j = 0 := by
      intro N0 h6 i j hj hnd
      have hshift_van : ∀ (Y : LaurentSeries κ),
          (∀ l < N0, ¬(k ∣ l) → Y.coeff l = 0) →
          (HahnSeries.single (2 * k) 1 * Y).coeff j = 0 := by
        intro Y hY
        rw [HahnSeries.coeff_single_mul, one_mul]
        have hnd' : ¬(k ∣ (j - 2 * k)) := fun hd =>
          hnd (by have hadd := dvd_add hd (⟨2, by ring⟩ : k ∣ 2 * k); rwa [sub_add_cancel] at hadd)
        exact hY (j - 2 * k) (by omega) hnd'
      have hu_j : (M.qP 1 - M.qP 0).coeff j = 0 ∧ (M.qM 1 - M.qM 0).coeff j = 0 := by
        rcases h0_cases with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · exact ⟨by rw [← hX]; exact (h6 j hj hnd).2.2.1,
            by rw [← hY]; exact hshift_van Y0 fun l hl hndl => (h6 l hl hndl).2.2.2.1⟩
        · exact ⟨by rw [← hY]; exact hshift_van Y0 fun l hl hndl => (h6 l hl hndl).2.2.2.1,
            by rw [← hX]; exact (h6 j hj hnd).2.2.1⟩
      have hw_j : (M.qP 3 - M.qP 2).coeff j = 0 ∧ (M.qM 3 - M.qM 2).coeff j = 0 := by
        rcases h5_cases with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · exact ⟨by rw [← hX]; exact (h6 j hj hnd).2.2.2.2.1,
            by rw [← hY]; exact hshift_van Y5 fun l hl hndl => (h6 l hl hndl).2.2.2.2.2⟩
        · exact ⟨by rw [← hY]; exact hshift_van Y5 fun l hl hndl => (h6 l hl hndl).2.2.2.2.2,
            by rw [← hX]; exact (h6 j hj hnd).2.2.2.2.1⟩
      obtain ⟨huP_j, huM_j⟩ := hu_j
      obtain ⟨hwP_j, hwM_j⟩ := hw_j
      have hSP_j : (M.qP 0 + M.qP 1).coeff j = 0 := (h6 j hj hnd).1
      have hSM_j : (M.qM 0 + M.qM 1).coeff j = 0 := (h6 j hj hnd).2.1
      have hsumP_j : (M.qP 0 + M.qP 1 + M.qP 2 + M.qP 3).coeff j = 0 := by
        have hs := M.sum_qP_eq_zero; rw [Fin.sum_univ_four] at hs
        rw [hs, HahnSeries.coeff_zero]
      have hsumM_j : (M.qM 0 + M.qM 1 + M.qM 2 + M.qM 3).coeff j = 0 := by
        have hs := M.sum_qM_eq_zero; rw [Fin.sum_univ_four] at hs
        rw [hs, HahnSeries.coeff_zero]
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub] at huP_j huM_j hwP_j hwM_j hSP_j hSM_j hsumP_j hsumM_j
      fin_cases i
      · change (M.qP 0).coeff j = 0 ∧ (M.qM 0).coeff j = 0
        exact ⟨mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hSP_j - huP_j),
          mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hSM_j - huM_j)⟩
      · change (M.qP 1).coeff j = 0 ∧ (M.qM 1).coeff j = 0
        exact ⟨mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hSP_j + huP_j),
          mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hSM_j + huM_j)⟩
      · change (M.qP 2).coeff j = 0 ∧ (M.qM 2).coeff j = 0
        exact ⟨mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hsumP_j - hSP_j - hwP_j),
          mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hsumM_j - hSM_j - hwM_j)⟩
      · change (M.qP 3).coeff j = 0 ∧ (M.qM 3).coeff j = 0
        exact ⟨mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hsumP_j - hSP_j + hwP_j),
          mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0) (by linear_combination hsumM_j - hSM_j + hwM_j)⟩
    -- Prove all 6 series `(SP, SM, X0, Y0, X5, Y5)` vanish off multiples of `k` by minimal counterexample:
    have h6_all : ∀ (j : ℤ), ¬(k ∣ j) →
        SP.coeff j = 0 ∧ SM.coeff j = 0 ∧
        X0.coeff j = 0 ∧ Y0.coeff j = 0 ∧
        X5.coeff j = 0 ∧ Y5.coeff j = 0 := by
      by_contra hnot
      -- Extract minimal `N ≥ 1` inside an isolated `by classical` block so `DecidableEq (Fin _)` stays computable!
      have hex_min : ∃ N : ℕ, 1 ≤ N ∧ ¬(k ∣ (N : ℤ)) ∧
          ¬(SP.coeff (N : ℤ) = 0 ∧ SM.coeff (N : ℤ) = 0 ∧
            X0.coeff (N : ℤ) = 0 ∧ Y0.coeff (N : ℤ) = 0 ∧
            X5.coeff (N : ℤ) = 0 ∧ Y5.coeff (N : ℤ) = 0) ∧
          (∀ j < (N : ℤ), ¬(k ∣ j) →
            SP.coeff j = 0 ∧ SM.coeff j = 0 ∧
            X0.coeff j = 0 ∧ Y0.coeff j = 0 ∧
            X5.coeff j = 0 ∧ Y5.coeff j = 0) := by
        classical
        push Not at hnot
        obtain ⟨j0, hj0_nd, hj0_bad⟩ := hnot
        have hj0_pos : 1 ≤ j0 := by
          by_contra hle
          have hj0_neg : j0 < 0 := by
            have hj_ne0 : j0 ≠ 0 := fun h0 => hj0_nd (by rw [h0]; exact dvd_zero k)
            omega
          exact hj0_bad
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hSP_nn))
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hSM_nn))
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hX0_nn))
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hY0_nn))
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hX5_nn))
            (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj0_neg).trans_le hY5_nn))
        let bad (n : ℕ) : Prop :=
          ¬(k ∣ (n : ℤ)) ∧
          ¬(SP.coeff (n : ℤ) = 0 ∧ SM.coeff (n : ℤ) = 0 ∧
            X0.coeff (n : ℤ) = 0 ∧ Y0.coeff (n : ℤ) = 0 ∧
            X5.coeff (n : ℤ) = 0 ∧ Y5.coeff (n : ℤ) = 0)
        have hex : ∃ n : ℕ, bad n := by
          refine ⟨j0.toNat, ?_⟩
          dsimp [bad]
          rw [Int.toNat_of_nonneg (by omega)]
          exact ⟨hj0_nd, fun h => hj0_bad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
        let N : ℕ := Nat.find hex
        obtain ⟨hN_nd, hN_bad⟩ := Nat.find_spec hex
        change ¬(k ∣ (N : ℤ)) at hN_nd
        change ¬(SP.coeff (N : ℤ) = 0 ∧ SM.coeff (N : ℤ) = 0 ∧
          X0.coeff (N : ℤ) = 0 ∧ Y0.coeff (N : ℤ) = 0 ∧
          X5.coeff (N : ℤ) = 0 ∧ Y5.coeff (N : ℤ) = 0) at hN_bad
        have hN_pos : 1 ≤ N := by
          by_contra h0
          have hN0 : N = 0 := by omega
          rw [hN0, Nat.cast_zero] at hN_nd
          exact hN_nd (dvd_zero k)
        refine ⟨N, hN_pos, hN_nd, hN_bad, fun j hj hnd => ?_⟩
        by_cases hjneg : j < 0
        · exact ⟨HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hSP_nn),
            HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hSM_nn),
            HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hX0_nn),
            HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hY0_nn),
            HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hX5_nn),
            HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hjneg).trans_le hY5_nn)⟩
        · push Not at hjneg
          let m : ℕ := j.toNat
          have hm_eq : (m : ℤ) = j := Int.toNat_of_nonneg hjneg
          have hnm := Nat.find_min hex (by omega : m < N)
          dsimp [bad] at hnm
          rw [hm_eq] at hnm
          by_contra hnot6
          exact hnm ⟨hnd, hnot6⟩
      obtain ⟨N, hN_pos, hN_nd, hN_bad, hbelow6⟩ := hex_min
      have hq_below := hq_from_6 (N : ℤ) hbelow6
      -- Exterior `(r e)^3` (`e ∈ {1, 2, 3, 4}`) and shifted internal `single (3*k) 1 * (r e)^3` (`e ∈ {0, 5}`)
      -- vanish at all `j < N` with `¬(k ∣ j)`:
      have hr3_below : ∀ (e : Fin 6),
          let se := (M.d e).order
          (∀ j < (N : ℤ), ¬(k ∣ j) →
            (HahnSeries.single (3 * se) 1 * (M.r e) ^ 3).coeff j = 0) := by
        intro e se
        have hse_cases : se = 0 ∨ se = k := by
          fin_cases e
          · exact Or.inr rfl
          · exact Or.inl hn1
          · exact Or.inl hn2
          · exact Or.inl hn3
          · exact Or.inl hn4
          · exact Or.inr hd5_eq_k
        let κe := (M.r e).coeff (-se)
        have hκe_ne : κe ≠ 0 := by
          dsimp [κe, se]; rw [← (M.order_r_and_coeff e).1]
          exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
        let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e - 1
        let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e - 1
        have hZe_ge : ((2 * se : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
        have hre_ge : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
        have hδe_1 : ((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
          have h0 : ((0 : ℤ) : WithTop ℤ) ≤
              (HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e).orderTop := by
            refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + -2 * se) + 2 * se)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hZe_ge)
            rw [HahnSeries.orderTop_single one_ne_zero]
          refine succ_le_orderTop_of_coeff_eq_zero
            (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
          rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul, show (0 - -2 * se : ℤ) = 2 * se by omega, one_mul,
              (M.order_ZL_and_coeff e).2]
          change κe ^ 2 * (κe⁻¹) ^ 2 - (1 : LaurentSeries κ).coeff 0 = 0
          rw [← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
              ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
              HahnSeries.coeff_single_same, sub_self]
        have hρe_1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
          have h0 : ((0 : ℤ) : WithTop ℤ) ≤
              (HahnSeries.C (κe⁻¹) * HahnSeries.single se 1 * M.r e).orderTop := by
            refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + se) + -se)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
            rw [HahnSeries.orderTop_single one_ne_zero]
          refine succ_le_orderTop_of_coeff_eq_zero
            (orderTop_sub_ge h0 (by rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1)) ?_
          rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul, show (0 - se : ℤ) = -se by omega, one_mul]
          change κe⁻¹ * κe - (1 : LaurentSeries κ).coeff 0 = 0
          rw [inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
              HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
        have hrel_e : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
          dsimp only [δe, ρe]
          have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
            rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
          have h2 : (HahnSeries.single (-2 * se) (1 : κ)) * (HahnSeries.single se 1) ^ 2 = 1 := by
            rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
                show (-2 * se + (se + se) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
          have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
          calc (1 + (HahnSeries.C (κe ^ 2) * HahnSeries.single (-2 * se) 1 * M.ZL e - 1)) *
                  (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e - 1)) ^ 2
              = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
                  (HahnSeries.single (-2 * se) 1 * HahnSeries.single se 1 ^ 2) *
                  (M.ZL e * (M.r e) ^ 2) := by ring
            _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
        have hδe_below : ∀ j < (N : ℤ), ¬(k ∣ j) → δe.coeff j = 0 := by
          intro j hj hnd
          have hj_ne0 : j ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero k)
          have h1j : (1 : LaurentSeries κ).coeff j = 0 := by
            rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
                HahnSeries.coeff_single_of_ne hj_ne0]
          dsimp only [δe]
          rw [HahnSeries.coeff_sub, h1j, sub_zero]
          rcases hse_cases with hse0 | hsek
          · -- Nonvanishing edge (`se = 0`): `ZL e = ΔqP * ΔqM`:
            rw [hse0, mul_zero, HahnSeries.single_zero_one, mul_one,
                HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
                M.ZL_eq_qP_sub_mul_qM_sub e]
            let i1 := (sqDistPair e).1; let i2 := (sqDistPair e).2
            rw [coeff_mul_eq_zero_of_not_dvd_below (N := (N : ℤ))
              (orderTop_sub_ge (M.qP_orderTop_nonneg i2) (M.qP_orderTop_nonneg i1))
              (orderTop_sub_ge (M.qM_orderTop_nonneg i2) (M.qM_orderTop_nonneg i1))
              (fun l hl hndl => by rw [HahnSeries.coeff_sub, (hq_below i2 l hl hndl).1, (hq_below i1 l hl hndl).1, sub_zero])
              (fun l hl hndl => by rw [HahnSeries.coeff_sub, (hq_below i2 l hl hndl).2, (hq_below i1 l hl hndl).2, sub_zero])
              j hj hnd, mul_zero]
          · -- Vanishing edge (`e ∈ {0, 5}`, `se = k`): `single (-2*k) 1 * ZL e = X_e * Y_e`!
            have hXY : ∃ X Y : LaurentSeries κ,
                ((0 : ℤ) : WithTop ℤ) ≤ X.orderTop ∧
                ((0 : ℤ) : WithTop ℤ) ≤ Y.orderTop ∧
                (∀ l < (N : ℤ), ¬(k ∣ l) → X.coeff l = 0) ∧
                (∀ l < (N : ℤ), ¬(k ∣ l) → Y.coeff l = 0) ∧
                HahnSeries.single (-2 * k) 1 * M.ZL e = X * Y := by
              fin_cases e
              · refine ⟨X0, Y0, hX0_nn, hY0_nn,
                  fun l hl hndl => (hbelow6 l hl hndl).2.2.1,
                  fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1, ?_⟩
                change HahnSeries.single (-2 * k) 1 * M.ZL 0 = X0 * Y0
                rw [← hX0Y0_prod]
                calc HahnSeries.single (-2 * k) 1 * (X0 * (HahnSeries.single (2 * k) 1 * Y0))
                    = (HahnSeries.single (-2 * k) 1 * HahnSeries.single (2 * k) 1) * (X0 * Y0) := by ring
                  _ = X0 * Y0 := by rw [hS_neg_pos, one_mul]
              · change (M.d 1).order = k at hsek; exact absurd hn1 (by omega)
              · change (M.d 2).order = k at hsek; exact absurd hn2 (by omega)
              · change (M.d 3).order = k at hsek; exact absurd hn3 (by omega)
              · change (M.d 4).order = k at hsek; exact absurd hn4 (by omega)
              · refine ⟨X5, Y5, hX5_nn, hY5_nn,
                  fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1,
                  fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2, ?_⟩
                change HahnSeries.single (-2 * k) 1 * M.ZL 5 = X5 * Y5
                rw [← hX5Y5_prod]
                calc HahnSeries.single (-2 * k) 1 * (X5 * (HahnSeries.single (2 * k) 1 * Y5))
                    = (HahnSeries.single (-2 * k) 1 * HahnSeries.single (2 * k) 1) * (X5 * Y5) := by ring
                  _ = X5 * Y5 := by rw [hS_neg_pos, one_mul]
            obtain ⟨X, Y, hX0, hY0, hXv, hYv, hZXY⟩ := hXY
            rw [hsek, mul_assoc, hZXY, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
                coeff_mul_eq_zero_of_not_dvd_below hX0 hY0 hXv hYv j hj hnd, mul_zero]
        have h1p3_below := (coeff_inv_sqrt_eq_zero_of_not_dvd_below hδe_1 hρe_1 hrel_e hδe_below).2
        have hr3_rew : HahnSeries.single (3 * se) 1 * (M.r e) ^ 3 =
            HahnSeries.C (κe ^ 3) * (1 + ρe) ^ 3 := by
          have hr1 : HahnSeries.single se 1 * M.r e = HahnSeries.C κe * (1 + ρe) := by
            dsimp only [ρe]
            rw [add_sub_cancel]
            have hCk : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C (κe⁻¹) = 1 := by
              rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
            calc HahnSeries.single se 1 * M.r e
                = (HahnSeries.C κe * HahnSeries.C κe⁻¹) * (HahnSeries.single se 1 * M.r e) := by
                  rw [hCk, one_mul]
              _ = HahnSeries.C κe * (HahnSeries.C κe⁻¹ * HahnSeries.single se 1 * M.r e) := by ring
          have hr3_pow := congrArg (fun s : LaurentSeries κ => s ^ 3) hr1
          rw [mul_pow, HahnSeries.single_pow, one_pow,
              show (3 • se : ℤ) = 3 * se by rw [nsmul_eq_mul]; push_cast; ring,
              mul_pow, ← map_pow] at hr3_pow
          exact hr3_pow
        intro j hj hnd
        rw [hr3_rew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            h1p3_below j hj hnd, mul_zero]
      -- Consequently every exterior force `E0P, E0M, E5P, E5M` and `Dt^2 SP, Dt^2 SM` vanishes at all `j < N` with `¬(k ∣ j)`:
      have hext_term_van : ∀ (e : Fin 6), e ∈ ({1, 2, 3, 4} : Finset (Fin 6)) →
          ∀ (q : Fin 4 → LaurentSeries κ),
          (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
          (∀ i : Fin 4, ∀ l < (N : ℤ), ¬(k ∣ l) → (q i).coeff l = 0) →
          ∀ (a b : Fin 4) (j : ℤ), j < (N : ℤ) → ¬(k ∣ j) →
          ((M.r e) ^ 3 * (q a - q b)).coeff j = 0 := by
        intro e he q hq_nn hq_v a b j hj hnd
        have hse0 : (M.d e).order = 0 := by
          rcases Finset.mem_insert.mp he with rfl | he
          · exact hn1
          · rcases Finset.mem_insert.mp he with rfl | he
            · exact hn2
            · rcases Finset.mem_insert.mp he with rfl | he
              · exact hn3
              · rcases Finset.mem_singleton.mp he with rfl; exact hn4
        have hr3_v : ∀ l < (N : ℤ), ¬(k ∣ l) → ((M.r e) ^ 3).coeff l = 0 := by
          intro l hl hndl
          have hc := hr3_below e l hl hndl
          rwa [hse0, mul_zero, HahnSeries.single_zero_one, one_mul] at hc
        exact coeff_mul_eq_zero_of_not_dvd_below (hr_nn e he).1
          (orderTop_sub_ge (hq_nn a) (hq_nn b)) hr3_v
          (fun l hl hndl => by rw [HahnSeries.coeff_sub, hq_v a l hl hndl, hq_v b l hl hndl, sub_zero])
          j hj hnd
      have h2k_ne_κ : ((2 * k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hN_ne_2k : (N : ℤ) ≠ 2 * k := fun heq => hN_nd ⟨2, by omega⟩
      have hN_ne_0 : (N : ℤ) ≠ 0 := by omega
      -- 1) `SP.coeff N = 0` and `SM.coeff N = 0`:
      have hN_m4k_nd : ¬(k ∣ ((N : ℤ) - 4 * k)) := fun hd =>
        hN_nd (by have hadd := dvd_add hd (⟨4, by ring⟩ : k ∣ 4 * k); rwa [sub_add_cancel] at hadd)
      have hSP_N0 : SP.coeff (N : ℤ) = 0 := by
        have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((N : ℤ) - 4 * k)) hSP_Dt_eq
        have hv1 := hext_term_van 1 hmem1 M.qP M.qP_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).1) 2 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv2 := hext_term_van 2 hmem2 M.qP M.qP_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).1) 3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv3 := hext_term_van 3 hmem3 M.qP M.qP_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).1) 2 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv4 := hext_term_van 4 hmem4 M.qP M.qP_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).1) 3 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
            hv1, hv2, hv3, hv4, add_zero, add_zero, add_zero] at hc
        change (M.Dt (M.Dt SP)).coeff ((N : ℤ) - 4 * k) = 0 at hc
        rw [hnorm.coeff_Dt_sq SP ((N : ℤ) - 4 * k), hmt_2k,
            show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
            show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
        exact (mul_eq_zero.mp hc).resolve_left
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
            (Int.cast_ne_zero.mpr hN_ne_0)) (Int.cast_ne_zero.mpr (by omega)))
      have hSM_N0 : SM.coeff (N : ℤ) = 0 := by
        have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((N : ℤ) - 4 * k)) hSM_Dt_eq
        have hv1 := hext_term_van 1 hmem1 M.qM M.qM_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).2) 2 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv2 := hext_term_van 2 hmem2 M.qM M.qM_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).2) 3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv3 := hext_term_van 3 hmem3 M.qM M.qM_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).2) 2 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        have hv4 := hext_term_van 4 hmem4 M.qM M.qM_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).2) 3 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
            hv1, hv2, hv3, hv4, add_zero, add_zero, add_zero] at hc
        change (M.Dt (M.Dt SM)).coeff ((N : ℤ) - 4 * k) = 0 at hc
        rw [hnorm.coeff_Dt_sq SM ((N : ℤ) - 4 * k), hmt_2k,
            show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
            show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
        exact (mul_eq_zero.mp hc).resolve_left
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
            (Int.cast_ne_zero.mpr hN_ne_0)) (Int.cast_ne_zero.mpr (by omega)))
      -- 2) `X0.coeff N = 0`, `Y0.coeff N = 0`, `X5.coeff N = 0`, `Y5.coeff N = 0`:
      have hN_mk_nd : ¬(k ∣ ((N : ℤ) - k)) := fun hd =>
        hN_nd (by have hadd := dvd_add hd (dvd_refl k); rwa [sub_add_cancel] at hadd)
      have hN_m2k_nd : ¬(k ∣ ((N : ℤ) - 2 * k)) := fun hd =>
        hN_nd (by have hadd := dvd_add hd (⟨2, by ring⟩ : k ∣ 2 * k); rwa [sub_add_cancel] at hadd)
      -- Helper for `E0P, E0M, E5P, E5M` vanishing below `N`:
      have hE_van : ∀ (j : ℤ), j < (N : ℤ) → ¬(k ∣ j) →
          E0P.coeff j = 0 ∧ E0M.coeff j = 0 ∧ E5P.coeff j = 0 ∧ E5M.coeff j = 0 := by
        intro j hj hnd
        have hexp : ∀ (q : Fin 4 → LaurentSeries κ),
            (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
            (∀ i : Fin 4, ∀ l < (N : ℤ), ¬(k ∣ l) → (q i).coeff l = 0) →
            ((M.r 3) ^ 3 * (q 2 - q 1) + (M.r 4) ^ 3 * (q 3 - q 1) -
              (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 2) ^ 3 * (q 3 - q 0)).coeff j = 0 ∧
            ((M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) -
              (M.r 1) ^ 3 * (q 0 - q 2) - (M.r 3) ^ 3 * (q 1 - q 2)).coeff j = 0 := by
          intro q hq_nn hq_v
          have ha1 := hext_term_van 3 hmem3 q hq_nn hq_v 2 1 j hj hnd
          have ha2 := hext_term_van 4 hmem4 q hq_nn hq_v 3 1 j hj hnd
          have ha3 := hext_term_van 1 hmem1 q hq_nn hq_v 2 0 j hj hnd
          have ha4 := hext_term_van 2 hmem2 q hq_nn hq_v 3 0 j hj hnd
          have hb1 := hext_term_van 2 hmem2 q hq_nn hq_v 0 3 j hj hnd
          have hb2 := hext_term_van 4 hmem4 q hq_nn hq_v 1 3 j hj hnd
          have hb3 := hext_term_van 1 hmem1 q hq_nn hq_v 0 2 j hj hnd
          have hb4 := hext_term_van 3 hmem3 q hq_nn hq_v 1 2 j hj hnd
          exact ⟨by rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_add,
                        ha1, ha2, ha3, ha4, add_zero, sub_zero, sub_zero],
                 by rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_add,
                        hb1, hb2, hb3, hb4, add_zero, sub_zero, sub_zero]⟩
        obtain ⟨hP0_e, hP5_e⟩ := hexp M.qP M.qP_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).1)
        obtain ⟨hM0_e, hM5_e⟩ := hexp M.qM M.qM_orderTop_nonneg
          (fun i l hl hndl => (hq_below i l hl hndl).2)
        rw [hE0P_def, hE0M_def, hE5P_def, hE5M_def]
        exact ⟨hP0_e, hM0_e, hP5_e, hM5_e⟩
      have hpair_XY_N0 : ∀ (e : Fin 6) (X Y EX EY : LaurentSeries κ),
          (M.d e).order = k →
          ((0 : ℤ) : WithTop ℤ) ≤ X.orderTop →
          ((0 : ℤ) : WithTop ℤ) ≤ Y.orderTop →
          (∀ l < (N : ℤ), ¬(k ∣ l) → X.coeff l = 0) →
          (∀ l < (N : ℤ), ¬(k ∣ l) → Y.coeff l = 0) →
          (∀ l < (N : ℤ), ¬(k ∣ l) → EX.coeff l = 0) →
          (∀ l < (N : ℤ), ¬(k ∣ l) → EY.coeff l = 0) →
          M.Dt (M.Dt X) = -2 * (M.r e) ^ 3 * X + EX →
          M.Dt (M.Dt (HahnSeries.single (2 * k) 1 * Y)) =
            -2 * (M.r e) ^ 3 * (HahnSeries.single (2 * k) 1 * Y) + EY →
          X.coeff (N : ℤ) = 0 ∧ Y.coeff (N : ℤ) = 0 := by
        intro e X Y EX EY hde hX0 hY0 hXv hYv hEXv hEYv hNX hNY
        have hr3_v : ∀ l < (N : ℤ), ¬(k ∣ l) →
            (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).coeff l = 0 := by
          intro l hl hndl
          have hc := hr3_below e l hl hndl
          rwa [hde] at hc
        have hr3_nn : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).orderTop := by
          refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 3 * k + -3 * k)).trans
            (orderTop_mul_ge ?_ (hr_pow3 e k hde).1)
          rw [HahnSeries.orderTop_single one_ne_zero]
        -- `X.coeff N = 0` from `hNX` at `N - 4 * k`:
        have hXN0 : X.coeff (N : ℤ) = 0 := by
          have hrew : -2 * (M.r e) ^ 3 * X =
              HahnSeries.C (-2 : κ) *
                (HahnSeries.single (-3 * k) 1 *
                  ((HahnSeries.single (3 * k) 1 * (M.r e) ^ 3) * X)) := by
            rw [← hneg2]
            have hS : (HahnSeries.single (-3 * k) (1 : κ)) * HahnSeries.single (3 * k) 1 = 1 := by
              rw [HahnSeries.single_mul_single, mul_one,
                  show (-3 * k + 3 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one]
            calc -2 * (M.r e) ^ 3 * X
                = -2 * (HahnSeries.single (-3 * k) 1 * HahnSeries.single (3 * k) 1) *
                    (M.r e) ^ 3 * X := by rw [hS, mul_one]
              _ = -2 * (HahnSeries.single (-3 * k) 1 *
                    (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3 * X)) := by ring
          have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((N : ℤ) - 4 * k)) hNX
          rw [HahnSeries.coeff_add, hEXv ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, add_zero,
              hrew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul,
              show ((N : ℤ) - 4 * k - -3 * k : ℤ) = (N : ℤ) - k by omega, one_mul,
              coeff_mul_eq_zero_of_not_dvd_below hr3_nn hX0 hr3_v hXv
                ((N : ℤ) - k) (by omega) hN_mk_nd, mul_zero,
              hnorm.coeff_Dt_sq X ((N : ℤ) - 4 * k), hmt_2k,
              show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
              show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
          exact (mul_eq_zero.mp hc).resolve_left
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
              (Int.cast_ne_zero.mpr hN_ne_0)) (Int.cast_ne_zero.mpr (by omega)))
        -- `Y.coeff N = 0` from `hNY` at `N - 2 * k`:
        have hYN0 : Y.coeff (N : ℤ) = 0 := by
          have hrew : -2 * (M.r e) ^ 3 * (HahnSeries.single (2 * k) 1 * Y) =
              HahnSeries.C (-2 : κ) *
                (HahnSeries.single (-k) 1 *
                  ((HahnSeries.single (3 * k) 1 * (M.r e) ^ 3) * Y)) := by
            rw [← hneg2]
            have hS : (HahnSeries.single (-k) (1 : κ)) * HahnSeries.single (3 * k) 1 =
                HahnSeries.single (2 * k) 1 := by
              rw [HahnSeries.single_mul_single, mul_one, show (-k + 3 * k : ℤ) = 2 * k by omega]
            calc -2 * (M.r e) ^ 3 * (HahnSeries.single (2 * k) 1 * Y)
                = -2 * (M.r e) ^ 3 * ((HahnSeries.single (-k) 1 * HahnSeries.single (3 * k) 1) * Y) := by
                  rw [hS]
              _ = -2 * (HahnSeries.single (-k) 1 *
                    (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3 * Y)) := by ring
          have hc := congrArg (fun s : LaurentSeries κ => s.coeff ((N : ℤ) - 2 * k)) hNY
          rw [HahnSeries.coeff_add, hEYv ((N : ℤ) - 2 * k) (by omega) hN_m2k_nd, add_zero,
              hrew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
              HahnSeries.coeff_single_mul,
              show ((N : ℤ) - 2 * k - -k : ℤ) = (N : ℤ) - k by omega, one_mul,
              coeff_mul_eq_zero_of_not_dvd_below hr3_nn hY0 hr3_v hYv
                ((N : ℤ) - k) (by omega) hN_mk_nd, mul_zero,
              hnorm.coeff_Dt_sq (HahnSeries.single (2 * k) 1 * Y) ((N : ℤ) - 2 * k), hmt_2k,
              show ((N : ℤ) - 2 * k + 2 * (2 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
              show ((N : ℤ) - 2 * k + 2 * k : ℤ) = (N : ℤ) by omega,
              HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul] at hc
          exact (mul_eq_zero.mp hc).resolve_left
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
              (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr hN_ne_0))
        exact ⟨hXN0, hYN0⟩
      have hXY0_N0 : X0.coeff (N : ℤ) = 0 ∧ Y0.coeff (N : ℤ) = 0 := by
        rcases h0_cases with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · exact hpair_XY_N0 0 X0 Y0 E0P E0M rfl hX0_nn hY0_nn
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.1)
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1)
            (fun l hl hndl => (hE_van l hl hndl).1)
            (fun l hl hndl => (hE_van l hl hndl).2.1)
            (by rw [hX]; exact hN0P) (by rw [hY]; exact hN0M)
        · exact hpair_XY_N0 0 X0 Y0 E0M E0P rfl hX0_nn hY0_nn
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.1)
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1)
            (fun l hl hndl => (hE_van l hl hndl).2.1)
            (fun l hl hndl => (hE_van l hl hndl).1)
            (by rw [hX]; exact hN0M) (by rw [hY]; exact hN0P)
      have hXY5_N0 : X5.coeff (N : ℤ) = 0 ∧ Y5.coeff (N : ℤ) = 0 := by
        rcases h5_cases with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · exact hpair_XY_N0 5 X5 Y5 E5P E5M hd5_eq_k hX5_nn hY5_nn
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1)
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2)
            (fun l hl hndl => (hE_van l hl hndl).2.2.1)
            (fun l hl hndl => (hE_van l hl hndl).2.2.2)
            (by rw [hX]; exact hN5P) (by rw [hY]; exact hN5M)
        · exact hpair_XY_N0 5 X5 Y5 E5M E5P hd5_eq_k hX5_nn hY5_nn
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1)
            (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2)
            (fun l hl hndl => (hE_van l hl hndl).2.2.2)
            (fun l hl hndl => (hE_van l hl hndl).2.2.1)
            (by rw [hX]; exact hN5M) (by rw [hY]; exact hN5P)
      exact hN_bad ⟨hSP_N0, hSM_N0, hXY0_N0.1, hXY0_N0.2, hXY5_N0.1, hXY5_N0.2⟩
    intro i m hnd
    exact hq_from_6 (m + 1) (fun l _ hl => h6_all l hl) i m (by omega) hnd
  have hk_nat_pos : 1 ≤ k.toNat := by omega
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hd_dvd : ∀ e : Fin 6, ((k.toNat : ℕ) : ℤ) ∣ (M.d e).order := by
    rw [hk_cast]
    intro e
    fin_cases e
    · exact dvd_refl k
    · change k ∣ (M.d 1).order; rw [hn1]; exact dvd_zero k
    · change k ∣ (M.d 2).order; rw [hn2]; exact dvd_zero k
    · change k ∣ (M.d 3).order; rw [hn3]; exact dvd_zero k
    · change k ∣ (M.d 4).order; rw [hn4]; exact dvd_zero k
    · change k ∣ (M.d 5).order; rw [hd5_eq_k]
  have hrd_van := (M.exists_deflatedTime hnorm (k := k.toNat) (m' := 2) hk_nat_pos (by omega)
    (by rw [hk_cast]; push_cast; omega) hd_dvd
    (fun i m hnd => hq_van i m (by rwa [hk_cast] at hnd))).1
  refine ⟨hd5_eq_k, hmt_2k, hβ_ne, hd5_c, hnt0, hnt5, hr05_nn, hr05_c0, hq_van, ?_⟩
  intro e m hnd
  exact hrd_van e m (by rwa [hk_cast])

/-- **Complementary Half-Order Pair Theorem (`saari_equal_mass.tex` Sections `sec:d2-transverse-divisor`, `sec:degree-eight-coincidence`, `0 sorry`):**
Over `[IsAlgClosed κ]`, any `M : FiniteInertialLaurentModel κ` with `∀ e, 0 ≤ (M.d e).order` and
`1 ≤ maskCount ≤ 2` has `maskCount = 2` and `S₄`-permutes + time-normalizes to `M'` with
complementary nontrue vanishing edges `{0, 5}` of order `k ≥ 1`, `M'.m_t = 2 * k`,
`(M'.r 0 + M'.r 5).coeff 0 = -(16 : κ) * ((3 : κ) * β ^ 4)⁻¹`, and analyticity in `τ = z^k = √t`. -/
theorem two_zeros_complementary_half_order [IsAlgClosed κ] (M : FiniteInertialLaurentModel κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (M.d e).order)
    (hpos : 1 ≤ maskCount (fun e => decide (1 ≤ (M.d e).order)))
    (hle2 : maskCount (fun e => decide (1 ≤ (M.d e).order)) ≤ 2) :
    maskCount (fun e => decide (1 ≤ (M.d e).order)) = 2 ∧
    ∃ (σ : Equiv.Perm (Fin 4)) (M' : FiniteInertialLaurentModel κ)
      (Φ : LaurentSeries κ ≃ₐ[κ] LaurentSeries κ),
      M'.IsNormalizedTime ∧
      M'.U0 = M.U0 ∧
      M'.L0 = M.L0 ∧
      M'.m_t = M.m_t ∧
      (∀ f : LaurentSeries κ, (Φ f).order = f.order) ∧
      (∀ i : Fin 4, M'.qP i = Φ ((M.perm σ).qP i) ∧ M'.qM i = Φ ((M.perm σ).qM i)) ∧
      (∀ e : Fin 6, M'.ZL e = Φ ((M.perm σ).ZL e) ∧ M'.r e = Φ ((M.perm σ).r e) ∧
        M'.d e = Φ ((M.perm σ).d e)) ∧
      1 ≤ (M'.d 0).order ∧
      (M'.d 5).order = (M'.d 0).order ∧
      (∀ e ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (M'.d e).order = 0) ∧
      M'.m_t = 2 * (M'.d 0).order ∧
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.perm σ).r 0 + (M.perm σ).r 5).orderTop ∧
      ((M.perm σ).r 0 + (M.perm σ).r 5).coeff 0 =
        -(16 : κ) * ((3 : κ) * ((M'.d 0).coeff (M'.d 0).order) ^ 4)⁻¹ ∧
      (∀ (i : Fin 4) (m : ℤ), ¬((M'.d 0).order ∣ m) →
        (M'.qP i).coeff m = 0 ∧ (M'.qM i).coeff m = 0) ∧
      (∀ (e : Fin 6) (m : ℤ), ¬((M'.d 0).order ∣ m) →
        (M'.ZL e).coeff m = 0 ∧ (M'.r e).coeff m = 0 ∧ (M'.d e).coeff m = 0) := by
  let mask : Fin 6 → Bool := fun e => decide (1 ≤ (M.d e).order)
  -- Exclude `maskCount = 1`:
  have hmc2 : maskCount mask = 2 := by
    by_contra hne2
    have hmc1 : maskCount mask = 1 := by dsimp only [mask] at hne2 ⊢; omega
    dsimp [maskCount] at hmc1
    obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hmc1
    have he0_mem : e0 ∈ Finset.univ.filter (fun e : Fin 6 => mask e = true) := by
      rw [he0_eq]; exact Finset.mem_singleton_self e0
    have hz_e0 : 1 ≤ (M.d e0).order := of_decide_eq_true (Finset.mem_filter.mp he0_mem).2
    refine M.no_unique_maximal_vanishing_edge hz_e0 rfl fun e he => ?_
    have hnot : e ∉ Finset.univ.filter (fun e' : Fin 6 => mask e' = true) := by
      rw [he0_eq]; simp [he]
    rw [Finset.mem_filter] at hnot
    have hlt1 : ¬(1 ≤ (M.d e).order) := fun h1 => hnot ⟨Finset.mem_univ e, decide_eq_true h1⟩
    have := hfin e
    omega
  obtain ⟨σ, hσ_adj | hσ_compl⟩ := exists_perm_of_maskCount_eq_two hmc2
  · exfalso
    have hperm_mask : ∀ e : Fin 6,
        decide (1 ≤ ((M.perm σ).d e).order) = decide (e = 0 ∨ e = 1) := hσ_adj
    have hperm_fin : ∀ e : Fin 6, 0 ≤ ((M.perm σ).d e).order :=
      fun e => by rw [M.perm_d]; exact hfin _
    have hz0 : 1 ≤ ((M.perm σ).d 0).order := of_decide_eq_true (by rw [hperm_mask 0]; decide)
    have hz1 : 1 ≤ ((M.perm σ).d 1).order := of_decide_eq_true (by rw [hperm_mask 1]; decide)
    have hn : ∀ e : Fin 6, decide (e = 0 ∨ e = 1) = false → ((M.perm σ).d e).order = 0 := by
      intro e hfalse
      have hnot : ¬(1 ≤ ((M.perm σ).d e).order) :=
        of_decide_eq_false (by rw [hperm_mask e, hfalse])
      have := hperm_fin e; omega
    exact (M.perm σ).no_canonical_two_adj hz0 hz1
      (hn 2 (by decide)) (hn 3 (by decide)) (hn 4 (by decide)) (hn 5 (by decide))
  · have hperm_mask : ∀ e : Fin 6,
        decide (1 ≤ ((M.perm σ).d e).order) = decide (e = 0 ∨ e = 5) := hσ_compl
    have hperm_fin : ∀ e : Fin 6, 0 ≤ ((M.perm σ).d e).order :=
      fun e => by rw [M.perm_d]; exact hfin _
    obtain ⟨M', Φ, hnorm, hU, hL, hmt, hΦ_ord, hΦ_ordTop, hΦ_c0, hΦ_q, hΦ_Zrd⟩ :=
      (M.perm σ).exists_normalizedTime
    have hd_ord_eq : ∀ e : Fin 6, (M'.d e).order = ((M.perm σ).d e).order :=
      fun e => by rw [(hΦ_Zrd e).2.2, hΦ_ord]
    have hz0 : 1 ≤ (M'.d 0).order := by
      rw [hd_ord_eq 0]; exact of_decide_eq_true (by rw [hperm_mask 0]; decide)
    have hz5 : 1 ≤ (M'.d 5).order := by
      rw [hd_ord_eq 5]; exact of_decide_eq_true (by rw [hperm_mask 5]; decide)
    have hn : ∀ e : Fin 6, decide (e = 0 ∨ e = 5) = false → (M'.d e).order = 0 := by
      intro e hfalse
      rw [hd_ord_eq e]
      have hnot : ¬(1 ≤ ((M.perm σ).d e).order) :=
        of_decide_eq_false (by rw [hperm_mask e, hfalse])
      have := hperm_fin e; omega
    have hn1 := hn 1 (by decide)
    have hn2 := hn 2 (by decide)
    have hn3 := hn 3 (by decide)
    have hn4 := hn 4 (by decide)
    obtain ⟨hd5_eq, hmt_2k, _, _, _, _, hr05'_nn, hr05'_c0, hq_van, hrd_van⟩ :=
      M'.canonical_complementary_two_zeros_normalized hnorm hz0 hn1 hn2 hn3 hn4 hz5
    have hsum_Φ : M'.r 0 + M'.r 5 = Φ ((M.perm σ).r 0 + (M.perm σ).r 5) := by
      rw [map_add, (hΦ_Zrd 0).2.1, (hΦ_Zrd 5).2.1]
    have hr05_orig_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((M.perm σ).r 0 + (M.perm σ).r 5).orderTop := by
      rwa [hsum_Φ, hΦ_ordTop] at hr05'_nn
    have hr05_orig_c0 : ((M.perm σ).r 0 + (M.perm σ).r 5).coeff 0 =
        -(16 : κ) * ((3 : κ) * ((M'.d 0).coeff (M'.d 0).order) ^ 4)⁻¹ := by
      rw [← hΦ_c0 _ hr05_orig_nn, ← hsum_Φ, hr05'_c0]
    refine ⟨hmc2, σ, M', Φ, hnorm, hU, hL, hmt, hΦ_ord, hΦ_q, hΦ_Zrd, hz0, hd5_eq, ?_,
      hmt_2k, hr05_orig_nn, hr05_orig_c0, hq_van, hrd_van⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hn1
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact hn2
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hn3
        · rcases Finset.mem_singleton.mp he with rfl; exact hn4

end TwoZeros

end FiniteInertialLaurentModel

end Saari.EqualMass
