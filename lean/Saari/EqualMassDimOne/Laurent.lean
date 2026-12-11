import Saari.EqualMassDimOne.Prelude
import Mathlib.RingTheory.LaurentSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d ∈ {1, 2}`): Formal Laurent Valuation, Covariant Circular Newtonian Frame, & Zero-Cover Holomorphic Inertial Reconstruction (`0 sorry`)

Equips any formal Laurent place (`FractionRing (PowerSeries κ) ≃ₐ[κ] LaurentSeries κ` over any
`[Field κ] [CharZero κ] [Algebra ℂ κ]`, instantiated at every `v : M.Place` of `M : DimOneCurveModel`
with `κ = ℂ` and reusable on height-1 transverse divisors in `d = 2`) with:
1. **`fracPSToLaurentAlgEquiv` & `derivLaurent` (`0 sorry`):**
   `κ`-algebra isomorphism `FractionRing (PowerSeries κ) ≃ₐ[κ] LaurentSeries κ` transporting
   `derivFracPS` to `derivLaurent : Derivation κ (LaurentSeries κ) (LaurentSeries κ)` with exact
   termwise formula `(derivLaurent f).coeff n = ((n + 1 : ℤ) : κ) * f.coeff (n + 1)`, valuation
   bounds, and holomorphic characterization `0 ≤ f.orderTop ↔ ∃ g : PowerSeries κ, f = ↑g`.
2. **`intPS` & `expZeroPS` (`0 sorry`):**
   Formal integration and formal exponential unit in `PowerSeries κ` (`derivPS (intPS α) = α`,
   `derivPS (expZeroPS h) = derivPS h * expZeroPS h`, `expZeroPS h * expZeroPS (-h) = 1`).
3. **`LaurentPhaseArc κ` & `DimOneCurveModel.laurentArc` (`0 sorry`):**
   Dimension-independent formal Laurent phase-arc model and centered rotating-frame circular
   coordinates `(pPlus, pMinus, vPlus, vMinus)` satisfying the covariant circular Newtonian ODEs
   and conservation laws (`I = 1`, `2T = U₀`, `L = L₀`, `U₀ - L₀² > 0`).
4. **`FiniteInertialLaurentModel κ` & `exists_finiteInertialModel` (`0 sorry`):**
   Proves that at every finite-shape place (`∀ e, 0 ≤ (Z e).orderTop`), physical time is finite
   (`dt/dz = τ_inv⁻¹ ∈ PowerSeries κ \ {0}`), the reoriented angular differential `dθ/dz` is
   holomorphic in `PowerSeries κ`, and gauge-rotating by `expZeroPS (± i θ)` produces honest
   holomorphic inertial circular series `qPlusPS, qMinusPS : Fin 4 → PowerSeries κ` satisfying
   the pure inertial Newtonian equations `D_t (D_t q_i^±) = ∑_{j ≠ i} r_{ij}³ (q_j^± - q_i^±)`
   with zero ramified covers.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Isomorphism `FractionRing (PowerSeries κ) ≃ₐ[κ] LaurentSeries κ` & `derivLaurent` (`0 sorry`) -/

lemma laurent_smul_eq_C_mul {R : Type*} [CommSemiring R] (c : R) (f : LaurentSeries R) :
    c • f = HahnSeries.C c * f := by
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]

instance instCharZeroLaurentSeries {κ : Type*} [Field κ] [CharZero κ] :
    CharZero (LaurentSeries κ) :=
  ⟨fun m n h => by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff 0) h
    have hnat : ∀ k : ℕ, ((k : LaurentSeries κ)).coeff 0 = (k : κ) := fun k => by
      rw [← map_natCast HahnSeries.C k, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    rw [hnat m, hnat n] at hc
    exact Nat.cast_injective hc⟩

/-- Canonical `κ`-algebra isomorphism `FractionRing (PowerSeries κ) ≃ₐ[κ] LaurentSeries κ`. -/
noncomputable def fracPSToLaurentAlgEquiv {κ : Type*} [Field κ] :
    FractionRing (PowerSeries κ) ≃ₐ[κ] LaurentSeries κ :=
  AlgEquiv.ofRingEquiv
    (f := (IsLocalization.algEquiv (nonZeroDivisors (PowerSeries κ))
      (FractionRing (PowerSeries κ)) (LaurentSeries κ)).toRingEquiv)
    (fun c => by
      rw [IsScalarTower.algebraMap_apply κ (PowerSeries κ) (FractionRing (PowerSeries κ))]
      change (IsLocalization.algEquiv (nonZeroDivisors (PowerSeries κ))
        (FractionRing (PowerSeries κ)) (LaurentSeries κ))
          (algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ))
            (algebraMap κ (PowerSeries κ) c)) = _
      rw [(IsLocalization.algEquiv (nonZeroDivisors (PowerSeries κ))
        (FractionRing (PowerSeries κ)) (LaurentSeries κ)).commutes]
      rfl)

lemma fracPSToLaurentAlgEquiv_algebraMap {κ : Type*} [Field κ] (g : PowerSeries κ) :
    fracPSToLaurentAlgEquiv (algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ)) g) =
      HahnSeries.ofPowerSeries ℤ κ g := by
  change (IsLocalization.algEquiv (nonZeroDivisors (PowerSeries κ))
    (FractionRing (PowerSeries κ)) (LaurentSeries κ))
      (algebraMap (PowerSeries κ) (FractionRing (PowerSeries κ)) g) = _
  rw [(IsLocalization.algEquiv (nonZeroDivisors (PowerSeries κ))
    (FractionRing (PowerSeries κ)) (LaurentSeries κ)).commutes g]
  rfl

/-- Formal `d/dX` derivation on `LaurentSeries κ` transported from `derivFracPS`. -/
noncomputable def derivLaurent {κ : Type*} [Field κ] [CharZero κ] :
    Derivation κ (LaurentSeries κ) (LaurentSeries κ) :=
  let e := fracPSToLaurentAlgEquiv (κ := κ)
  { toFun := fun f => e (derivFracPS (e.symm f))
    map_add' := fun f1 f2 => by
      have h1 : e.symm (f1 + f2) = e.symm f1 + e.symm f2 := e.symm.map_add' f1 f2
      have h2 : ∀ a b, e (a + b) = e a + e b := e.map_add'
      rw [h1, derivFracPS.map_add, h2]
    map_smul' := fun c f => by
      dsimp only [RingHom.id_apply]
      have hC : e (algebraMap κ (FractionRing (PowerSeries κ)) c) = HahnSeries.C c := by
        rw [e.commutes c, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
            HahnSeries.ofPowerSeries_C]
      rw [laurent_smul_eq_C_mul, Algebra.smul_def c f, map_mul e.symm, e.symm.commutes c,
          ← Algebra.smul_def, derivFracPS.map_smul, Algebra.smul_def, map_mul e, hC]
    map_one_eq_zero' := by
      change e (derivFracPS (e.symm 1)) = 0
      rw [map_one e.symm, derivFracPS.map_one_eq_zero, map_zero e]
    leibniz' := fun f1 f2 => by
      have h2 : ∀ a b, e (a + b) = e a + e b := e.map_add'
      change e (derivFracPS (e.symm (f1 * f2))) =
        f1 • e (derivFracPS (e.symm f2)) + f2 • e (derivFracPS (e.symm f1))
      rw [smul_eq_mul, smul_eq_mul, map_mul e.symm, derivFracPS.leibniz,
          smul_eq_mul, smul_eq_mul, h2, map_mul e, map_mul e,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }

lemma fracPSToLaurentAlgEquiv_derivFracPS {κ : Type*} [Field κ] [CharZero κ]
    (z : FractionRing (PowerSeries κ)) :
    fracPSToLaurentAlgEquiv (derivFracPS z) = derivLaurent (fracPSToLaurentAlgEquiv z) := by
  change fracPSToLaurentAlgEquiv (derivFracPS z) =
    fracPSToLaurentAlgEquiv (derivFracPS (fracPSToLaurentAlgEquiv.symm (fracPSToLaurentAlgEquiv z)))
  rw [AlgEquiv.symm_apply_apply]

lemma derivLaurent_ofPowerSeries {κ : Type*} [Field κ] [CharZero κ] (g : PowerSeries κ) :
    derivLaurent (HahnSeries.ofPowerSeries ℤ κ g) =
      HahnSeries.ofPowerSeries ℤ κ (derivPS g) := by
  rw [← fracPSToLaurentAlgEquiv_algebraMap, ← fracPSToLaurentAlgEquiv_derivFracPS,
      fractionRingDerivation_algebraMap, fracPSToLaurentAlgEquiv_algebraMap]

lemma derivLaurent_C {κ : Type*} [Field κ] [CharZero κ] (c : κ) :
    derivLaurent (HahnSeries.C c : LaurentSeries κ) = 0 := by
  rw [← HahnSeries.ofPowerSeries_C, derivLaurent_ofPowerSeries]
  have h0 : derivPS (PowerSeries.C c) = 0 := by
    ext n; rw [coeff_derivPS, PowerSeries.coeff_C]; simp
  rw [h0, map_zero]

lemma derivLaurent_single_one {κ : Type*} [Field κ] [CharZero κ] :
    derivLaurent (HahnSeries.single (1 : ℤ) (1 : κ)) = 1 := by
  rw [← HahnSeries.ofPowerSeries_X, derivLaurent_ofPowerSeries]
  have h1 : derivPS (PowerSeries.X : PowerSeries κ) = 1 := by
    ext n
    rw [coeff_derivPS, PowerSeries.coeff_X, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ m => simp
  rw [h1, map_one]

/-- Exact termwise formula for `derivLaurent` on all formal Laurent series (`0 sorry`). -/
theorem coeff_derivLaurent {κ : Type*} [Field κ] [CharZero κ]
    (f : LaurentSeries κ) (n : ℤ) :
    (derivLaurent f).coeff n = ((n + 1 : ℤ) : κ) * f.coeff (n + 1) := by
  have hofPS_coeff : ∀ (h : PowerSeries κ) (m : ℤ),
      (HahnSeries.ofPowerSeries ℤ κ h).coeff m =
        if hm : 0 ≤ m then PowerSeries.coeff m.toNat h else 0 := by
    intro h m
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceDIte]
      have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := κ) h m.toNat
      rwa [Int.toNat_of_nonneg hm] at hc
    · simp only [hm, ↓reduceDIte]
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨k, hk⟩
      dsimp [Nat.castOrderEmbedding] at hk
      omega
  -- Every `f : LaurentSeries κ` satisfies `single k 1 * f = ofPowerSeries g` for some `k : ℕ`:
  obtain ⟨⟨g, ⟨_, k, rfl⟩⟩, hfk⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries κ)) f
  dsimp only [LaurentSeries.coe_algebraMap] at hfk
  rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_one, one_pow,
      mul_comm] at hfk
  -- Prove `derivLaurent (single (k : ℤ) 1) = (k : κ) • single ((k : ℤ) - 1) 1`:
  have hD_Xpow : ∀ m : ℕ,
      derivLaurent (HahnSeries.single (m : ℤ) (1 : κ)) =
        ((m : ℕ) : κ) • HahnSeries.single ((m : ℤ) - 1) (1 : κ) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_smul]
      exact derivLaurent.map_one_eq_zero
    | succ m ih =>
      have hsplit : (HahnSeries.single ((m + 1 : ℕ) : ℤ) (1 : κ)) =
          HahnSeries.single (m : ℤ) (1 : κ) * HahnSeries.single (1 : ℤ) (1 : κ) := by
        rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl
      rw [hsplit, derivLaurent.leibniz, ih, derivLaurent_single_one,
          smul_eq_mul, smul_eq_mul, laurent_smul_eq_C_mul, laurent_smul_eq_C_mul]
      simp only [HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, one_mul, zero_add]
      push_cast
      have hi1 : (1 : ℤ) + ((m : ℤ) - 1) = (m : ℤ) := by omega
      have hi2 : (m : ℤ) + 1 - 1 = (m : ℤ) := by omega
      rw [hi1, hi2, ← HahnSeries.single_add]
      congr 1; ring
  have hD_prod := congrArg derivLaurent hfk
  rw [derivLaurent.leibniz, derivLaurent_ofPowerSeries, hD_Xpow k] at hD_prod
  -- Extract coefficient `n + k` of `hD_prod`:
  have hc_prod := congrArg (fun s : LaurentSeries κ => s.coeff (n + (k : ℤ))) hD_prod
  have hsmul_single : ∀ (a : ℤ) (c : κ) (s : LaurentSeries κ) (m : ℤ),
      (HahnSeries.single a c * s).coeff m = c * s.coeff (m - a) := by
    intro a c s m
    have hm : m = (m - a) + a := by omega
    conv_lhs => rw [hm]
    rw [HahnSeries.coeff_single_mul_add]
  have h1 : (f • (((k : ℕ) : κ) • HahnSeries.single ((k : ℤ) - 1) (1 : κ)) +
      HahnSeries.single (k : ℤ) (1 : κ) • derivLaurent f).coeff (n + (k : ℤ)) =
      ((k : ℕ) : κ) * f.coeff (n + 1) + (derivLaurent f).coeff n := by
    rw [smul_eq_mul, smul_eq_mul, laurent_smul_eq_C_mul]
    simp only [HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add,
      HahnSeries.coeff_add]
    rw [mul_comm f _, hsmul_single ((k : ℤ) - 1) ((k : ℕ) : κ) f (n + (k : ℤ)),
        hsmul_single (k : ℤ) 1 (derivLaurent f) (n + (k : ℤ)), one_mul]
    have idx1 : n + (k : ℤ) - ((k : ℤ) - 1) = n + 1 := by omega
    have idx2 : n + (k : ℤ) - (k : ℤ) = n := by omega
    rw [idx1, idx2]
  rw [add_comm, h1] at hc_prod
  -- Also extract coefficient `n + 1 + k` of `hfk`:
  have hc_fk := congrArg (fun s : LaurentSeries κ => s.coeff (n + 1 + (k : ℤ))) hfk
  rw [hsmul_single (k : ℤ) 1 f (n + 1 + (k : ℤ)), one_mul,
      show n + 1 + (k : ℤ) - (k : ℤ) = n + 1 by omega] at hc_fk
  -- Compare `(ofPowerSeries (derivPS g)).coeff (n + k)` with `(ofPowerSeries g).coeff (n + 1 + k)`:
  rw [hofPS_coeff (derivPS g) (n + (k : ℤ))] at hc_prod
  rw [hofPS_coeff g (n + 1 + (k : ℤ))] at hc_fk
  by_cases hnk : 0 ≤ n + (k : ℤ)
  · have hnk1 : 0 ≤ n + 1 + (k : ℤ) := by omega
    simp only [hnk, ↓reduceDIte] at hc_prod
    simp only [hnk1, ↓reduceDIte] at hc_fk
    have htoNat : (n + 1 + (k : ℤ)).toNat = (n + (k : ℤ)).toNat + 1 := by omega
    have hg_eq : PowerSeries.coeff (n + (k : ℤ)).toNat (derivPS g) =
        (((n + (k : ℤ)).toNat + 1 : ℕ) : κ) * f.coeff (n + 1) := by
      rw [coeff_derivPS, ← htoNat, hc_fk]
    have hcast : (((n + (k : ℤ)).toNat + 1 : ℕ) : κ) = ((n + 1 : ℤ) : κ) + ((k : ℕ) : κ) := by
      have hz : (((n + (k : ℤ)).toNat + 1 : ℕ) : ℤ) = (n + 1) + (k : ℤ) := by omega
      exact_mod_cast hz
    rw [hg_eq, hcast] at hc_prod
    linear_combination hc_prod
  · simp only [hnk, ↓reduceDIte] at hc_prod
    by_cases hnk1 : 0 ≤ n + 1 + (k : ℤ)
    · have hn1 : n + 1 = -(k : ℤ) := by omega
      have hzero : ((n + 1 : ℤ) : κ) + ((k : ℕ) : κ) = 0 := by
        rw [hn1]; push_cast; ring
      linear_combination hc_prod - f.coeff (n + 1) * hzero
    · simp only [hnk1, ↓reduceDIte] at hc_fk
      rw [hc_fk, mul_zero] at hc_prod ⊢
      linear_combination hc_prod

lemma le_orderTop_iff_coeff_eq_zero {κ : Type*} [Field κ] (f : LaurentSeries κ) (m : ℤ) :
    (m : WithTop ℤ) ≤ f.orderTop ↔ ∀ k < m, f.coeff k = 0 := by
  constructor
  · intro hm k hk
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hk).trans_le hm)
  · intro hall
    by_cases hf : f = 0
    · subst hf; simp
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf, WithTop.coe_le_coe]
      by_contra hlt
      push Not at hlt
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf (hall f.order hlt)

lemma orderTop_derivLaurent_ge {κ : Type*} [Field κ] [CharZero κ]
    (f : LaurentSeries κ) {m : ℤ} (hm : (m : WithTop ℤ) ≤ f.orderTop) :
    ((m - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent f).orderTop := by
  rw [le_orderTop_iff_coeff_eq_zero] at hm ⊢
  intro k hk
  rw [coeff_derivLaurent, hm (k + 1) (by omega), mul_zero]

lemma orderTop_derivLaurent_nonneg {κ : Type*} [Field κ] [CharZero κ]
    (f : LaurentSeries κ) (hf : 0 ≤ f.orderTop) :
    0 ≤ (derivLaurent f).orderTop := by
  change ((0 : ℤ) : WithTop ℤ) ≤ (derivLaurent f).orderTop
  rw [le_orderTop_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_derivLaurent]
  by_cases hk1 : k + 1 = 0
  · have h0 : ((k + 1 : ℤ) : κ) = 0 := by rw [hk1]; simp
    rw [h0, zero_mul]
  · have hlt : k + 1 < 0 := by omega
    have hf0 := (le_orderTop_iff_coeff_eq_zero f 0).mp hf (k + 1) hlt
    rw [hf0, mul_zero]

lemma order_derivLaurent_of_ne_zero {κ : Type*} [Field κ] [CharZero κ]
    {f : LaurentSeries κ} (hf : f ≠ 0) (hm : f.order ≠ 0) :
    derivLaurent f ≠ 0 ∧
      (derivLaurent f).order = f.order - 1 ∧
      (derivLaurent f).leadingCoeff = ((f.order : ℤ) : κ) * f.leadingCoeff := by
  have hlc_ne : f.coeff f.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
  have hm_ne : ((f.order : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hc_ne : (derivLaurent f).coeff (f.order - 1) ≠ 0 := by
    rw [coeff_derivLaurent, sub_add_cancel]
    exact mul_ne_zero hm_ne hlc_ne
  have hdf_ne : derivLaurent f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc_ne
  have hge : ((f.order - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent f).orderTop := by
    apply orderTop_derivLaurent_ge
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hdf_ne, WithTop.coe_le_coe] at hge
  have hle : (derivLaurent f).order ≤ f.order - 1 := HahnSeries.order_le_of_coeff_ne_zero hc_ne
  have hord : (derivLaurent f).order = f.order - 1 := le_antisymm hle hge
  refine ⟨hdf_ne, hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hord,
      coeff_derivLaurent, sub_add_cancel]

/-- Nonnegative `orderTop` in `LaurentSeries κ` characterizes the image of `PowerSeries κ`. -/
theorem zero_le_orderTop_iff_exists_powerSeries {κ : Type*} [Field κ] (f : LaurentSeries κ) :
    0 ≤ f.orderTop ↔ ∃ g : PowerSeries κ, f = HahnSeries.ofPowerSeries ℤ κ g := by
  constructor
  · intro hf
    rw [HahnSeries.zero_le_orderTop_iff] at hf
    refine ⟨PowerSeries.X ^ f.order.toNat * f.powerSeriesPart, ?_⟩
    have hn : (f.order.toNat : ℤ) = f.order := Int.toNat_of_nonneg hf
    exact (LaurentSeries.X_order_mul_powerSeriesPart hn).symm
  · rintro ⟨g, rfl⟩
    change ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ κ g).orderTop
    rw [le_orderTop_iff_coeff_eq_zero]
    intro k hk
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    dsimp [Nat.castOrderEmbedding] at hn
    omega

lemma orderTop_C_nonneg {κ : Type*} [Field κ] (c : κ) :
    0 ≤ (HahnSeries.C c : LaurentSeries κ).orderTop := by
  rw [zero_le_orderTop_iff_exists_powerSeries]
  exact ⟨PowerSeries.C c, (HahnSeries.ofPowerSeries_C c).symm⟩

/-- Two Laurent series whose sum and product both have `0 ≤ orderTop` each have `0 ≤ orderTop`. -/
lemma nonneg_orderTop_of_add_and_mul_nonneg {κ : Type*} [Field κ]
    {a b : LaurentSeries κ}
    (hadd : 0 ≤ (a + b).orderTop) (hmul : 0 ≤ (a * b).orderTop) :
    0 ≤ a.orderTop ∧ 0 ≤ b.orderTop := by
  have ha : 0 ≤ a.orderTop := by
    by_contra hlt
    push Not at hlt
    by_cases hab : a.orderTop < b.orderTop
    · have heq := HahnSeries.orderTop_add_eq_left hab
      rw [heq] at hadd
      exact not_le_of_gt hlt hadd
    · push Not at hab
      have hb_lt : b.orderTop < 0 := hab.trans_lt hlt
      cases ha_t : a.orderTop with
      | top =>
        rw [ha_t] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
      | coe ma =>
        cases hb_t : b.orderTop with
        | top =>
          rw [hb_t] at hb_lt
          exact absurd hb_lt (not_lt_of_ge le_top)
        | coe mb =>
          rw [ha_t] at hlt
          rw [hb_t] at hb_lt
          have hma : ma < 0 := WithTop.coe_lt_coe.mp hlt
          have hmb : mb < 0 := WithTop.coe_lt_coe.mp hb_lt
          have hmul_lt : (a * b).orderTop < 0 := by
            rw [HahnSeries.orderTop_mul, ha_t, hb_t, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (by omega)
          exact not_le_of_gt hmul_lt hmul
  have hb : 0 ≤ b.orderTop := by
    by_contra hlt
    push Not at hlt
    have hab : b.orderTop < a.orderTop := hlt.trans_le ha
    have heq := HahnSeries.orderTop_add_eq_right hab
    rw [heq] at hadd
    exact not_le_of_gt hlt hadd
  exact ⟨ha, hb⟩

/-! ## 2. Formal Integration `intPS` & Exponential `expZeroPS` in `PowerSeries κ` (`0 sorry`) -/

/-- Formal integral `∫_0^X α(s) ds` in `PowerSeries κ` (`[CharZero κ]`). -/
noncomputable def intPS {κ : Type*} [Field κ] [CharZero κ] (α : PowerSeries κ) : PowerSeries κ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else (((n : ℕ) : κ)⁻¹) * PowerSeries.coeff (n - 1) α

lemma constantCoeff_intPS {κ : Type*} [Field κ] [CharZero κ] (α : PowerSeries κ) :
    (intPS α).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [intPS]

lemma derivPS_intPS {κ : Type*} [Field κ] [CharZero κ] (α : PowerSeries κ) :
    derivPS (intPS α) = α := by
  ext n
  rw [coeff_derivPS]
  dsimp [intPS]
  rw [PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero n, ↓reduceIte]
  have hn1 : (((n + 1 : ℕ) : κ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsub : n + 1 - 1 = n := rfl
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hn1, one_mul]

/-- Formal exponential `exp(h) = ∑_{k ≥ 0} h^k / k!` in `PowerSeries κ` for `h(0) = 0`. -/
noncomputable def expZeroPS {κ : Type*} [Field κ] [CharZero κ] (h : PowerSeries κ) :
    PowerSeries κ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (((k.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff n (h ^ k)

lemma constantCoeff_expZeroPS {κ : Type*} [Field κ] [CharZero κ] (h : PowerSeries κ) :
    (expZeroPS h).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  dsimp [expZeroPS]
  rw [PowerSeries.coeff_mk, Finset.sum_range_one]
  simp

private lemma derivPS_pow_succ {κ : Type*} [Field κ] (h : PowerSeries κ) (j : ℕ) :
    derivPS (h ^ (j + 1)) = ((j + 1 : ℕ) : κ) • (derivPS h * h ^ j) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hsplit : h ^ (j + 2) = h * h ^ (j + 1) := by ring
    rw [hsplit, derivPS.leibniz, ih]
    ext n
    simp only [smul_eq_mul, map_add, PowerSeries.coeff_smul]
    have hmul1 : h * (derivPS h * h ^ j) = derivPS h * h ^ (j + 1) := by ring
    have hmul2 : h ^ (j + 1) * derivPS h = derivPS h * h ^ (j + 1) := by ring
    have hc1 : PowerSeries.coeff n (h * (((j + 1 : ℕ) : κ) • (derivPS h * h ^ j))) =
        ((j + 1 : ℕ) : κ) * PowerSeries.coeff n (derivPS h * h ^ (j + 1)) := by
      rw [mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, hmul1]
    rw [hc1, hmul2]
    push_cast
    ring

lemma derivPS_expZeroPS {κ : Type*} [Field κ] [CharZero κ]
    {h : PowerSeries κ} (hh0 : h.constantCoeff = 0) :
    derivPS (expZeroPS h) = derivPS h * expZeroPS h := by
  have hpow_vanish : ∀ (j m : ℕ), m < j → PowerSeries.coeff m (h ^ j) = 0 := by
    intro j m hmj
    exact PowerSeries.coeff_of_lt_order m
      ((WithTop.coe_lt_coe.mpr hmj).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j hh0))
  ext n
  rw [coeff_derivPS]
  dsimp only [expZeroPS]
  rw [PowerSeries.coeff_mk, Finset.sum_range_succ' _ (n + 1)]
  have hk0 : (((0 : ℕ).factorial : ℕ) : κ)⁻¹ * PowerSeries.coeff (n + 1) (h ^ 0) = 0 := by
    rw [pow_zero, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero n, ↓reduceIte, mul_zero]
  rw [hk0, add_zero, Finset.mul_sum]
  have hlhs : (∑ j ∈ Finset.range (n + 1),
        ((n + 1 : ℕ) : κ) *
          ((((j + 1).factorial : ℕ) : κ)⁻¹ * PowerSeries.coeff (n + 1) (h ^ (j + 1)))) =
      ∑ j ∈ Finset.range (n + 1),
        (((j.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff n (derivPS h * h ^ j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc_pow : ((n + 1 : ℕ) : κ) * PowerSeries.coeff (n + 1) (h ^ (j + 1)) =
        ((j + 1 : ℕ) : κ) * PowerSeries.coeff n (derivPS h * h ^ j) := by
      rw [← coeff_derivPS (h ^ (j + 1)), derivPS_pow_succ, PowerSeries.coeff_smul, smul_eq_mul]
    have hfac : (((j + 1).factorial : ℕ) : κ)⁻¹ * ((j + 1 : ℕ) : κ) =
        (((j.factorial : ℕ) : κ)⁻¹) := by
      have hj1_ne : ((j + 1 : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf_ne : ((j.factorial : ℕ) : κ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hj1_ne, hjf_ne]
    calc ((n + 1 : ℕ) : κ) *
            ((((j + 1).factorial : ℕ) : κ)⁻¹ * PowerSeries.coeff (n + 1) (h ^ (j + 1)))
        = ((((j + 1).factorial : ℕ) : κ)⁻¹) *
            (((n + 1 : ℕ) : κ) * PowerSeries.coeff (n + 1) (h ^ (j + 1))) := by ring
      _ = ((((j + 1).factorial : ℕ) : κ)⁻¹ * ((j + 1 : ℕ) : κ)) *
            PowerSeries.coeff n (derivPS h * h ^ j) := by rw [hc_pow]; ring
      _ = (((j.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff n (derivPS h * h ^ j) := by rw [hfac]
  rw [hlhs, PowerSeries.coeff_mul]
  -- Expand RHS Cauchy product and swap finite sums:
  have hrhs : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (derivPS h) *
          PowerSeries.coeff p.2
            (PowerSeries.mk fun m =>
              ∑ j ∈ Finset.range (m + 1),
                (((j.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff m (h ^ j))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ j ∈ Finset.range (n + 1),
          (((j.factorial : ℕ) : κ)⁻¹) *
            (PowerSeries.coeff p.1 (derivPS h) * PowerSeries.coeff p.2 (h ^ j)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [PowerSeries.coeff_mk]
    have hp2_le : p.2 ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    have hext : (∑ j ∈ Finset.range (p.2 + 1),
          (((j.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff p.2 (h ^ j)) =
        ∑ j ∈ Finset.range (n + 1),
          (((j.factorial : ℕ) : κ)⁻¹) * PowerSeries.coeff p.2 (h ^ j) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2_le)) fun j _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      rw [hpow_vanish j p.2 (by omega), mul_zero]
    rw [hext, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

lemma eq_C_of_derivPS_eq_zero {κ : Type*} [Field κ] [CharZero κ]
    {g : PowerSeries κ} (hg : derivPS g = 0) :
    g = PowerSeries.C g.constantCoeff := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have hc := congrArg (PowerSeries.coeff m) hg
    rw [coeff_derivPS, map_zero] at hc
    have hm1 : ((m + 1 : ℕ) : κ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [(mul_eq_zero.mp hc).resolve_left hm1, PowerSeries.coeff_C]
    simp only [Nat.succ_ne_zero m, ↓reduceIte]

lemma expZeroPS_mul_neg {κ : Type*} [Field κ] [CharZero κ]
    {h : PowerSeries κ} (hh0 : h.constantCoeff = 0) :
    expZeroPS h * expZeroPS (-h) = 1 := by
  have hneg0 : (-h).constantCoeff = 0 := by rw [map_neg, hh0, neg_zero]
  have hd0 : derivPS (expZeroPS h * expZeroPS (-h)) = 0 := by
    rw [derivPS.leibniz, smul_eq_mul, smul_eq_mul,
        derivPS_expZeroPS hh0, derivPS_expZeroPS hneg0, map_neg]
    ring
  have hc := eq_C_of_derivPS_eq_zero hd0
  rw [map_mul, constantCoeff_expZeroPS, constantCoeff_expZeroPS, mul_one, map_one] at hc
  exact hc

/-! ## 3. `LaurentPhaseArc κ`, `DimOneCurveModel.laurentArc`, & Covariant Circular Frame (`0 sorry`) -/

private def vec4L {R : Type*} (a b c d : R) : Fin 4 → R
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Formal Laurent phase-arc model over `[Field κ] [CharZero κ] [Algebra ℂ κ]`, shared between
1D curve places (`κ = ℂ`) and 2D transverse surface divisors (`κ = AlgebraicClosure κ_D`). -/
structure LaurentPhaseArc (κ : Type*) [Field κ] [CharZero κ] [Algebra ℂ κ] where
  U0 : ℝ
  L0 : ℝ
  hU0_sq : 54 ≤ U0 ^ 2
  hUL_pos : 0 < U0 - L0 ^ 2
  τ_inv : LaurentSeries κ
  hτ_ne : τ_inv ≠ 0
  x : Fin 17 → LaurentSeries κ
  Z : Fin 6 → LaurentSeries κ
  r : Fin 6 → LaurentSeries κ
  hZ_def : ∀ e : Fin 6,
    Z e = MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℂ κ) (jetSqDistC e))
  hr_def : ∀ e : Fin 6, r e = x (jetEdgeRecipIdx e)
  hZr_inv : ∀ e : Fin 6, Z e * (r e) ^ 2 = 1
  hZ_sum : (∑ e : Fin 6, Z e) = 4
  hZ_gram : MvPolynomial.aeval Z (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) = 0
  hr_sum : (∑ e : Fin 6, r e) = HahnSeries.C (algebraMap ℂ κ (U0 : ℂ))
  hx0_r13 : x 0 * x 13 = 1
  hKin : MvPolynomial.aeval x
      (MvPolynomial.map ((algebraMap ℂ κ).comp (algebraMap ℝ ℂ)) jetKineticSum6) =
    HahnSeries.C (algebraMap ℂ κ ((4 * U0 : ℝ) : ℂ))
  hAng : MvPolynomial.aeval x
      (MvPolynomial.map ((algebraMap ℂ κ).comp (algebraMap ℝ ℂ)) jetAngMomSum6) =
    HahnSeries.C (algebraMap ℂ κ ((4 * L0 : ℝ) : ℂ))
  hODE : ∀ k : Fin 17,
    τ_inv * derivLaurent (x k) =
      MvPolynomial.aeval x (MvPolynomial.map (algebraMap ℂ κ) (jetFlow17C k))


namespace LaurentPhaseArc

section CircularFrame

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (A : LaurentPhaseArc κ)

/-- Physical-time derivative `D_t g = τ_inv * derivLaurent g` on `LaurentSeries κ`. -/
noncomputable def Dt (g : LaurentSeries κ) : LaurentSeries κ :=
  A.τ_inv * derivLaurent g

lemma Dt_add (f g : LaurentSeries κ) : A.Dt (f + g) = A.Dt f + A.Dt g := by
  dsimp [Dt]; rw [map_add, mul_add]

lemma Dt_sub (f g : LaurentSeries κ) : A.Dt (f - g) = A.Dt f - A.Dt g := by
  dsimp [Dt]; rw [map_sub, mul_sub]

lemma Dt_neg (f : LaurentSeries κ) : A.Dt (-f) = -A.Dt f := by
  dsimp [Dt]; rw [map_neg, mul_neg]

lemma Dt_mul (f g : LaurentSeries κ) : A.Dt (f * g) = f * A.Dt g + g * A.Dt f := by
  dsimp [Dt]; rw [derivLaurent.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma Dt_C (c : κ) : A.Dt (HahnSeries.C c) = 0 := by
  dsimp [Dt]; rw [derivLaurent_C, mul_zero]

lemma Dt_zero : A.Dt 0 = 0 := by
  dsimp [Dt]; rw [map_zero, mul_zero]

lemma Dt_natCast (n : ℕ) : A.Dt (n : LaurentSeries κ) = 0 := by
  have hc : (n : LaurentSeries κ) = HahnSeries.C (n : κ) := (map_natCast HahnSeries.C n).symm
  rw [hc, A.Dt_C]

lemma Dt_one : A.Dt 1 = 0 := by
  simpa using A.Dt_natCast 1

lemma Dt_ofNat (n : ℕ) [n.AtLeastTwo] : A.Dt (ofNat(n) : LaurentSeries κ) = 0 :=
  A.Dt_natCast n

lemma Dt_div_const (f : LaurentSeries κ) (c : κ) :
    A.Dt (f / HahnSeries.C c) = A.Dt f / HahnSeries.C c := by
  rw [div_eq_mul_inv, ← map_inv₀ HahnSeries.C c, A.Dt_mul, A.Dt_C, mul_zero, zero_add,
      map_inv₀ HahnSeries.C c, mul_comm, ← div_eq_mul_inv]

/-- Imaginary unit `i_C ∈ LaurentSeries κ` (`i_C ^ 2 = -1`). -/
noncomputable def iC (_A : LaurentPhaseArc κ) : LaurentSeries κ :=
  HahnSeries.C (algebraMap ℂ κ Complex.I)

lemma iC_sq : (A.iC) ^ 2 = -1 := by
  dsimp [iC]
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

lemma Dt_iC : A.Dt A.iC = 0 := A.Dt_C _

/-- Signed distances `d e = Z e * r e` (`(d e)^2 = Z e`, `d e * r e = 1`). -/
noncomputable def d (e : Fin 6) : LaurentSeries κ :=
  A.Z e * A.r e

lemma d_sq (e : Fin 6) : (A.d e) ^ 2 = A.Z e := by
  dsimp [d]
  calc (A.Z e * A.r e) ^ 2 = A.Z e * (A.Z e * (A.r e) ^ 2) := by ring
    _ = A.Z e := by rw [A.hZr_inv e, mul_one]

lemma d_mul_r (e : Fin 6) : A.d e * A.r e = 1 := by
  dsimp [d]
  calc (A.Z e * A.r e) * A.r e = A.Z e * (A.r e) ^ 2 := by ring
    _ = 1 := A.hZr_inv e

lemma Z_ne_zero (e : Fin 6) : A.Z e ≠ 0 := fun h0 => by
  have h := A.hZr_inv e; rw [h0, zero_mul] at h; exact zero_ne_one h

lemma r_ne_zero (e : Fin 6) : A.r e ≠ 0 := fun h0 => by
  have h := A.d_mul_r e; rw [h0, mul_zero] at h; exact zero_ne_one h

lemma d_ne_zero (e : Fin 6) : A.d e ≠ 0 := fun h0 => by
  have h := A.d_mul_r e; rw [h0, zero_mul] at h; exact zero_ne_one h

/-- Rotating-frame angular speed `ω = x 13 * x 6`. -/
noncomputable def ω : LaurentSeries κ :=
  A.x 13 * A.x 6

/-- Symmetric reciprocal-distance matrix `rMat i j = x (jetRecipIdx i j)`. -/
noncomputable def rMat (i j : Fin 4) : LaurentSeries κ :=
  A.x (jetRecipIdx i j)

lemma rMat_comm (i j : Fin 4) : A.rMat i j = A.rMat j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma rMat_sqDistPair (e : Fin 6) :
    A.rMat (sqDistPair e).1 (sqDistPair e).2 = A.r e :=
  (A.hr_def e).symm

/-- Centered rotating-frame Cartesian & circular positions and velocities in `LaurentSeries κ`. -/
noncomputable def pos1 : Fin 4 → LaurentSeries κ := vec4L (A.x 0) (A.x 1) (A.x 3) 0
noncomputable def pos2 : Fin 4 → LaurentSeries κ := vec4L 0 (A.x 2) (A.x 4) 0
noncomputable def vel1 : Fin 4 → LaurentSeries κ := vec4L (A.x 5) (A.x 7) (A.x 9) 0
noncomputable def vel2 : Fin 4 → LaurentSeries κ := vec4L (A.x 6) (A.x 8) (A.x 10) 0

noncomputable def cPos1 (i : Fin 4) : LaurentSeries κ :=
  A.pos1 i - (A.x 0 + A.x 1 + A.x 3) / HahnSeries.C 4

noncomputable def cPos2 (i : Fin 4) : LaurentSeries κ :=
  A.pos2 i - (A.x 2 + A.x 4) / HahnSeries.C 4

noncomputable def cVel1 (i : Fin 4) : LaurentSeries κ :=
  A.vel1 i - (A.x 5 + A.x 7 + A.x 9) / HahnSeries.C 4

noncomputable def cVel2 (i : Fin 4) : LaurentSeries κ :=
  A.vel2 i - (A.x 6 + A.x 8 + A.x 10) / HahnSeries.C 4

noncomputable def pPlus (i : Fin 4) : LaurentSeries κ := A.cPos1 i + A.iC * A.cPos2 i
noncomputable def pMinus (i : Fin 4) : LaurentSeries κ := A.cPos1 i - A.iC * A.cPos2 i
noncomputable def vPlus (i : Fin 4) : LaurentSeries κ := A.cVel1 i + A.iC * A.cVel2 i
noncomputable def vMinus (i : Fin 4) : LaurentSeries κ := A.cVel1 i - A.iC * A.cVel2 i

lemma sum_pPlus : (∑ i : Fin 4, A.pPlus i) = 0 := by
  have h4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  rw [Fin.sum_univ_four]
  dsimp [pPlus, cPos1, cPos2, pos1, pos2, vec4L]
  rw [h4]; ring

lemma sum_pMinus : (∑ i : Fin 4, A.pMinus i) = 0 := by
  have h4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  rw [Fin.sum_univ_four]
  dsimp [pMinus, cPos1, cPos2, pos1, pos2, vec4L]
  rw [h4]; ring

lemma Z_eq_pPlus_mul_pMinus (e : Fin 6) :
    A.Z e = (A.pPlus (sqDistPair e).2 - A.pPlus (sqDistPair e).1) *
      (A.pMinus (sqDistPair e).2 - A.pMinus (sqDistPair e).1) := by
  have hi2 := A.iC_sq
  have hprod : (A.pPlus (sqDistPair e).2 - A.pPlus (sqDistPair e).1) *
      (A.pMinus (sqDistPair e).2 - A.pMinus (sqDistPair e).1) =
      (A.pos1 (sqDistPair e).2 - A.pos1 (sqDistPair e).1) ^ 2 +
        (A.pos2 (sqDistPair e).2 - A.pos2 (sqDistPair e).1) ^ 2 := by
    dsimp [pPlus, pMinus, cPos1, cPos2]
    linear_combination -((A.pos2 (sqDistPair e).2 - A.pos2 (sqDistPair e).1) ^ 2) * hi2
  rw [hprod, A.hZ_def e]
  fin_cases e <;>
    (dsimp [jetSqDistC, sqDistPair, Matrix.cons_val, jetPos1C, jetPos2C, jetPos1, jetPos2, pos1, pos2, vec4L];
     simp only [map_add, map_sub, map_pow, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X])

/-- Pairwise squared distance `ZMat i j = (pPlus j - pPlus i) * (pMinus j - pMinus i)`. -/
noncomputable def ZMat (i j : Fin 4) : LaurentSeries κ :=
  (A.pPlus j - A.pPlus i) * (A.pMinus j - A.pMinus i)

lemma ZMat_comm (i j : Fin 4) : A.ZMat i j = A.ZMat j i := by
  dsimp [ZMat]; ring

lemma ZMat_self (i : Fin 4) : A.ZMat i i = 0 := by
  dsimp [ZMat]; ring

lemma ZMat_eq_Z_of_ne {i j : Fin 4} (hij : i ≠ j) :
    ∃ e : Fin 6, A.ZMat i j = A.Z e ∧ A.rMat i j = A.r e := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact ⟨0, (A.Z_eq_pPlus_mul_pMinus 0).symm, A.rMat_sqDistPair 0⟩
  · exact ⟨1, (A.Z_eq_pPlus_mul_pMinus 1).symm, A.rMat_sqDistPair 1⟩
  · exact ⟨2, (A.Z_eq_pPlus_mul_pMinus 2).symm, A.rMat_sqDistPair 2⟩
  · exact ⟨0, (A.ZMat_comm 1 0).trans (A.Z_eq_pPlus_mul_pMinus 0).symm,
      (A.rMat_comm 1 0).trans (A.rMat_sqDistPair 0)⟩
  · exact ⟨3, (A.Z_eq_pPlus_mul_pMinus 3).symm, A.rMat_sqDistPair 3⟩
  · exact ⟨4, (A.Z_eq_pPlus_mul_pMinus 4).symm, A.rMat_sqDistPair 4⟩
  · exact ⟨1, (A.ZMat_comm 2 0).trans (A.Z_eq_pPlus_mul_pMinus 1).symm,
      (A.rMat_comm 2 0).trans (A.rMat_sqDistPair 1)⟩
  · exact ⟨3, (A.ZMat_comm 2 1).trans (A.Z_eq_pPlus_mul_pMinus 3).symm,
      (A.rMat_comm 2 1).trans (A.rMat_sqDistPair 3)⟩
  · exact ⟨5, (A.Z_eq_pPlus_mul_pMinus 5).symm, A.rMat_sqDistPair 5⟩
  · exact ⟨2, (A.ZMat_comm 3 0).trans (A.Z_eq_pPlus_mul_pMinus 2).symm,
      (A.rMat_comm 3 0).trans (A.rMat_sqDistPair 2)⟩
  · exact ⟨4, (A.ZMat_comm 3 1).trans (A.Z_eq_pPlus_mul_pMinus 4).symm,
      (A.rMat_comm 3 1).trans (A.rMat_sqDistPair 4)⟩
  · exact ⟨5, (A.ZMat_comm 3 2).trans (A.Z_eq_pPlus_mul_pMinus 5).symm,
      (A.rMat_comm 3 2).trans (A.rMat_sqDistPair 5)⟩

lemma sum_pPlus_mul_pMinus : (∑ i : Fin 4, A.pPlus i * A.pMinus i) = 1 := by
  have hi2 := A.iC_sq
  have h4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  have hZ4 : (∑ e : Fin 6,
      (A.pPlus (sqDistPair e).2 - A.pPlus (sqDistPair e).1) *
        (A.pMinus (sqDistPair e).2 - A.pMinus (sqDistPair e).1)) = 4 := by
    rw [← A.hZ_sum]
    exact Finset.sum_congr rfl fun e _ => (A.Z_eq_pPlus_mul_pMinus e).symm
  rw [Fin.sum_univ_six] at hZ4
  rw [Fin.sum_univ_four]
  dsimp [sqDistPair, Matrix.cons_val, pPlus, pMinus, cPos1, cPos2, pos1, pos2, vec4L] at hZ4 ⊢
  rw [h4] at hZ4 ⊢
  apply mul_left_cancel₀ (by norm_num : (4 : LaurentSeries κ) ≠ 0)
  linear_combination hZ4

lemma sum_vPlus_mul_vMinus :
    (∑ i : Fin 4, A.vPlus i * A.vMinus i) = HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) := by
  have hi2 := A.iC_sq
  have h4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  have hK := A.hKin
  unfold jetKineticSum6 at hK
  rw [map_sum, map_sum, Fin.sum_univ_six] at hK
  dsimp [sqDistPair, Matrix.cons_val, jetVel1, jetVel2] at hK
  simp only [map_add, map_sub, map_pow, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X] at hK
  have h4U : (HahnSeries.C (algebraMap ℂ κ ((4 * A.U0 : ℝ) : ℂ)) : LaurentSeries κ) =
      4 * (HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) : LaurentSeries κ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, map_mul, map_ofNat]
  rw [h4U] at hK
  have hv_sq : (∑ i : Fin 4, A.vPlus i * A.vMinus i) =
      ∑ i : Fin 4, ((A.cVel1 i) ^ 2 + (A.cVel2 i) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [vPlus, vMinus]
    linear_combination -(A.cVel2 i) ^ 2 * hi2
  rw [hv_sq, Fin.sum_univ_four]
  dsimp [cVel1, cVel2, vel1, vel2, vec4L]
  rw [h4]
  apply mul_left_cancel₀ (by norm_num : (4 : LaurentSeries κ) ≠ 0)
  linear_combination hK

lemma sum_pPlus_vMinus_sub_pMinus_vPlus :
    (∑ i : Fin 4, (A.pPlus i * A.vMinus i - A.pMinus i * A.vPlus i)) =
      -2 * A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) := by
  have h4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  have hA := A.hAng
  unfold jetAngMomSum6 at hA
  rw [map_sum, map_sum, Fin.sum_univ_six] at hA
  dsimp [sqDistPair, Matrix.cons_val, jetPos1, jetPos2, jetVel1, jetVel2] at hA
  simp only [map_sub, map_mul, map_zero, MvPolynomial.map_X, MvPolynomial.aeval_X] at hA
  have h4L : (HahnSeries.C (algebraMap ℂ κ ((4 * A.L0 : ℝ) : ℂ)) : LaurentSeries κ) =
      4 * (HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) : LaurentSeries κ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, map_mul, map_ofNat]
  rw [h4L] at hA
  rw [Fin.sum_univ_four]
  dsimp [pPlus, pMinus, vPlus, vMinus, cPos1, cPos2, cVel1, cVel2, pos1, pos2, vel1, vel2, vec4L]
  rw [h4]
  apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
  linear_combination -A.iC * hA

/-- Covariant circular velocity equations `v^± = D_t p^± ± i ω p^±` (`0 sorry`). -/
theorem vPlus_eq (i : Fin 4) :
    A.vPlus i = A.Dt (A.pPlus i) + A.iC * A.ω * A.pPlus i := by
  have hi2 := A.iC_sq
  have hx0_13 := A.hx0_r13
  have h0 : A.Dt (A.x 0) = A.x 5 := by
    simpa [Dt, jetFlow17C, jetFlow17] using A.hODE 0
  have h1 : A.Dt (A.x 1) = A.x 7 + A.ω * A.x 2 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 1
  have h2 : A.Dt (A.x 2) = A.x 8 - A.ω * A.x 1 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 2
  have h3 : A.Dt (A.x 3) = A.x 9 + A.ω * A.x 4 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 3
  have h4 : A.Dt (A.x 4) = A.x 10 - A.ω * A.x 3 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 4
  have hc4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  dsimp only [vPlus, pPlus, cVel1, cVel2, cPos1, cPos2]
  rw [A.Dt_add, A.Dt_mul, A.Dt_iC, mul_zero, add_zero,
      A.Dt_sub, A.Dt_sub, A.Dt_div_const, A.Dt_div_const,
      A.Dt_add, A.Dt_add, A.Dt_add]
  fin_cases i
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [A.Dt_zero, h0, h1, h2, h3, h4, hc4]
    linear_combination -(3 * A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (-(A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [h0, h1, h2, h3, h4, hc4]
    linear_combination (A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (A.x 2 - (A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [h0, h1, h2, h3, h4, hc4]
    linear_combination (A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (A.x 4 - (A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [A.Dt_zero, h0, h1, h2, h3, h4, hc4]
    linear_combination (A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (-(A.x 2 + A.x 4) / 4)) * hi2

theorem vMinus_eq (i : Fin 4) :
    A.vMinus i = A.Dt (A.pMinus i) - A.iC * A.ω * A.pMinus i := by
  have hi2 := A.iC_sq
  have hx0_13 := A.hx0_r13
  have h0 : A.Dt (A.x 0) = A.x 5 := by
    simpa [Dt, jetFlow17C, jetFlow17] using A.hODE 0
  have h1 : A.Dt (A.x 1) = A.x 7 + A.ω * A.x 2 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 1
  have h2 : A.Dt (A.x 2) = A.x 8 - A.ω * A.x 1 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 2
  have h3 : A.Dt (A.x 3) = A.x 9 + A.ω * A.x 4 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 3
  have h4 : A.Dt (A.x 4) = A.x 10 - A.ω * A.x 3 := by
    simpa [Dt, jetFlow17C, jetFlow17, jetOmega, ω] using A.hODE 4
  have hc4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  dsimp only [vMinus, pMinus, cVel1, cVel2, cPos1, cPos2]
  rw [A.Dt_sub, A.Dt_mul, A.Dt_iC, mul_zero, add_zero,
      A.Dt_sub, A.Dt_sub, A.Dt_div_const, A.Dt_div_const,
      A.Dt_add, A.Dt_add, A.Dt_add]
  fin_cases i
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [A.Dt_zero, h0, h1, h2, h3, h4, hc4]
    linear_combination (3 * A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (-(A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [h0, h1, h2, h3, h4, hc4]
    linear_combination -(A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (A.x 2 - (A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [h0, h1, h2, h3, h4, hc4]
    linear_combination -(A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (A.x 4 - (A.x 2 + A.x 4) / 4)) * hi2
  · dsimp [pos1, pos2, vel1, vel2, vec4L, ω] at h1 h2 h3 h4 ⊢
    rw [A.Dt_zero, h0, h1, h2, h3, h4, hc4]
    linear_combination -(A.iC * A.x 6 / 4) * hx0_13 -
      (A.x 13 * A.x 6 * (-(A.x 2 + A.x 4) / 4)) * hi2

private lemma aeval_jetAccel1_eq (i : Fin 4) :
    MvPolynomial.aeval A.x (MvPolynomial.map (algebraMap ℂ κ)
      (MvPolynomial.map (algebraMap ℝ ℂ) (jetAccel1 i))) =
      ∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pos1 j - A.pos1 i) := by
  unfold jetAccel1
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [rMat, jetRecip]
  simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X]
  congr 1
  fin_cases i <;> fin_cases j <;> (dsimp [pos1, vec4L, jetPos1]; simp)

private lemma aeval_jetAccel2_eq (i : Fin 4) :
    MvPolynomial.aeval A.x (MvPolynomial.map (algebraMap ℂ κ)
      (MvPolynomial.map (algebraMap ℝ ℂ) (jetAccel2 i))) =
      ∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pos2 j - A.pos2 i) := by
  unfold jetAccel2
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [rMat, jetRecip]
  simp only [map_mul, map_pow, map_sub, MvPolynomial.map_X, MvPolynomial.aeval_X]
  congr 1
  fin_cases i <;> fin_cases j <;> (dsimp [pos2, vec4L, jetPos2]; simp)

/-- Covariant circular Newtonian acceleration equations
`D_t v^± ± i ω v^± = ∑_{j ≠ i} r_{ij}^3 (p_j^± - p_i^±)` (`0 sorry`). -/
theorem Dt_vPlus_eq (i : Fin 4) :
    A.Dt (A.vPlus i) + A.iC * A.ω * A.vPlus i =
      ∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pPlus j - A.pPlus i) := by
  have hi2 := A.iC_sq
  have hc4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  let acc1 (k : Fin 4) : LaurentSeries κ :=
    ∑ j ∈ Finset.univ.erase k, (A.rMat k j) ^ 3 * (A.pos1 j - A.pos1 k)
  let acc2 (k : Fin 4) : LaurentSeries κ :=
    ∑ j ∈ Finset.univ.erase k, (A.rMat k j) ^ 3 * (A.pos2 j - A.pos2 k)
  have h5 : A.Dt (A.x 5) = acc1 0 - acc1 3 + A.ω * A.x 6 := by
    have h := A.hODE 5
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h6 : A.Dt (A.x 6) = acc2 0 - acc2 3 - A.ω * A.x 5 := by
    have h := A.hODE 6
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have h7 : A.Dt (A.x 7) = acc1 1 - acc1 3 + A.ω * A.x 8 := by
    have h := A.hODE 7
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h8 : A.Dt (A.x 8) = acc2 1 - acc2 3 - A.ω * A.x 7 := by
    have h := A.hODE 8
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have h9 : A.Dt (A.x 9) = acc1 2 - acc1 3 + A.ω * A.x 10 := by
    have h := A.hODE 9
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h10 : A.Dt (A.x 10) = acc2 2 - acc2 3 - A.ω * A.x 9 := by
    have h := A.hODE 10
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have hsum_acc1 : acc1 0 + acc1 1 + acc1 2 + acc1 3 = 0 := by
    dsimp [acc1, rMat, jetRecipIdx]
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four]
    ring
  have hsum_acc2 : acc2 0 + acc2 1 + acc2 2 + acc2 3 = 0 := by
    dsimp [acc2, rMat, jetRecipIdx]
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four]
    ring
  have hrhs : (∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pPlus j - A.pPlus i)) =
      acc1 i + A.iC * acc2 i := by
    dsimp [acc1, acc2]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [pPlus, cPos1, cPos2]; ring
  rw [hrhs]
  dsimp only [vPlus, cVel1, cVel2]
  rw [A.Dt_add, A.Dt_mul, A.Dt_iC, mul_zero, add_zero,
      A.Dt_sub, A.Dt_sub, A.Dt_div_const, A.Dt_div_const,
      A.Dt_add, A.Dt_add, A.Dt_add, A.Dt_add]
  fin_cases i
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 -
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 6 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 -
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 8 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 -
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 10 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [A.Dt_zero, h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 -
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (-(A.x 6 + A.x 8 + A.x 10) / 4)) * hi2

theorem Dt_vMinus_eq (i : Fin 4) :
    A.Dt (A.vMinus i) - A.iC * A.ω * A.vMinus i =
      ∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pMinus j - A.pMinus i) := by
  have hi2 := A.iC_sq
  have hc4 : (HahnSeries.C (4 : κ)) = (4 : LaurentSeries κ) := map_ofNat HahnSeries.C 4
  let acc1 (k : Fin 4) : LaurentSeries κ :=
    ∑ j ∈ Finset.univ.erase k, (A.rMat k j) ^ 3 * (A.pos1 j - A.pos1 k)
  let acc2 (k : Fin 4) : LaurentSeries κ :=
    ∑ j ∈ Finset.univ.erase k, (A.rMat k j) ^ 3 * (A.pos2 j - A.pos2 k)
  have h5 : A.Dt (A.x 5) = acc1 0 - acc1 3 + A.ω * A.x 6 := by
    have h := A.hODE 5
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h6 : A.Dt (A.x 6) = acc2 0 - acc2 3 - A.ω * A.x 5 := by
    have h := A.hODE 6
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have h7 : A.Dt (A.x 7) = acc1 1 - acc1 3 + A.ω * A.x 8 := by
    have h := A.hODE 7
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h8 : A.Dt (A.x 8) = acc2 1 - acc2 3 - A.ω * A.x 7 := by
    have h := A.hODE 8
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have h9 : A.Dt (A.x 9) = acc1 2 - acc1 3 + A.ω * A.x 10 := by
    have h := A.hODE 9
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_add, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel1_eq] at h
    exact h
  have h10 : A.Dt (A.x 10) = acc2 2 - acc2 3 - A.ω * A.x 9 := by
    have h := A.hODE 10
    unfold jetFlow17C jetFlow17 jetOmega at h
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      A.aeval_jetAccel2_eq] at h
    exact h
  have hsum_acc1 : acc1 0 + acc1 1 + acc1 2 + acc1 3 = 0 := by
    dsimp [acc1, rMat, jetRecipIdx]
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four]
    ring
  have hsum_acc2 : acc2 0 + acc2 1 + acc2 2 + acc2 3 = 0 := by
    dsimp [acc2, rMat, jetRecipIdx]
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four]
    ring
  have hrhs : (∑ j ∈ Finset.univ.erase i, (A.rMat i j) ^ 3 * (A.pMinus j - A.pMinus i)) =
      acc1 i - A.iC * acc2 i := by
    dsimp [acc1, acc2]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [pMinus, cPos1, cPos2]; ring
  rw [hrhs]
  dsimp only [vMinus, cVel1, cVel2]
  rw [A.Dt_sub, A.Dt_mul, A.Dt_iC, mul_zero, add_zero,
      A.Dt_sub, A.Dt_sub, A.Dt_div_const, A.Dt_div_const,
      A.Dt_add, A.Dt_add, A.Dt_add, A.Dt_add]
  fin_cases i
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 +
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 6 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 +
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 8 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 +
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (A.x 10 - (A.x 6 + A.x 8 + A.x 10) / 4)) * hi2
  · dsimp [vel1, vel2, vec4L] at *
    rw [A.Dt_zero, h5, h6, h7, h8, h9, h10, hc4]
    linear_combination -(1 / 4 : LaurentSeries κ) * hsum_acc1 +
      (A.iC / 4) * hsum_acc2 +
      (A.ω * (-(A.x 6 + A.x 8 + A.x 10) / 4)) * hi2

end CircularFrame

end LaurentPhaseArc

/-! ## 4. Zero-Cover Holomorphic Inertial Frame Reconstruction at Finite-Shape Places (`0 sorry`) -/

/-- Explicit edge index for unordered pair `{i, j}` (`i ≠ j` in `Fin 4`). -/
def edgeOfPair (i j : Fin 4) : Fin 6 :=
  match i, j with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

lemma LaurentPhaseArc.rMat_eq_r_edgeOfPair {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (A : LaurentPhaseArc κ) {i j : Fin 4} (hij : i ≠ j) :
    A.rMat i j = A.r (edgeOfPair i j) := by
  rw [A.hr_def]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals rfl

lemma LaurentPhaseArc.ZMat_eq_Z_edgeOfPair {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (A : LaurentPhaseArc κ) {i j : Fin 4} (hij : i ≠ j) :
    A.ZMat i j = A.Z (edgeOfPair i j) := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact (A.Z_eq_pPlus_mul_pMinus 0).symm
  · exact (A.Z_eq_pPlus_mul_pMinus 1).symm
  · exact (A.Z_eq_pPlus_mul_pMinus 2).symm
  · exact (A.ZMat_comm 1 0).trans (A.Z_eq_pPlus_mul_pMinus 0).symm
  · exact (A.Z_eq_pPlus_mul_pMinus 3).symm
  · exact (A.Z_eq_pPlus_mul_pMinus 4).symm
  · exact (A.ZMat_comm 2 0).trans (A.Z_eq_pPlus_mul_pMinus 1).symm
  · exact (A.ZMat_comm 2 1).trans (A.Z_eq_pPlus_mul_pMinus 3).symm
  · exact (A.Z_eq_pPlus_mul_pMinus 5).symm
  · exact (A.ZMat_comm 3 0).trans (A.Z_eq_pPlus_mul_pMinus 2).symm
  · exact (A.ZMat_comm 3 1).trans (A.Z_eq_pPlus_mul_pMinus 4).symm
  · exact (A.ZMat_comm 3 2).trans (A.Z_eq_pPlus_mul_pMinus 5).symm

/-- Pure inertial holomorphic circular-coordinate formal power-series model constructed at any
finite-shape place (`∀ e, 0 ≤ (Z e).orderTop`) without ramified covers. -/
structure FiniteInertialLaurentModel (κ : Type*) [Field κ] [CharZero κ] [Algebra ℂ κ] where
  U0 : ℝ
  L0 : ℝ
  hU0_sq : 54 ≤ U0 ^ 2
  hUL_pos : 0 < U0 - L0 ^ 2
  dt_dz : PowerSeries κ
  hdt_ne : dt_dz ≠ 0
  qPlusPS : Fin 4 → PowerSeries κ
  qMinusPS : Fin 4 → PowerSeries κ
  Z_PS : Fin 6 → PowerSeries κ
  r : Fin 6 → LaurentSeries κ
  d : Fin 6 → LaurentSeries κ
  hsum_qPlus : (∑ i : Fin 4, qPlusPS i) = 0
  hsum_qMinus : (∑ i : Fin 4, qMinusPS i) = 0
  hZ_PS_eq : ∀ e : Fin 6,
    Z_PS e = (qPlusPS (sqDistPair e).2 - qPlusPS (sqDistPair e).1) *
      (qMinusPS (sqDistPair e).2 - qMinusPS (sqDistPair e).1)
  hZ_sum : (∑ e : Fin 6, Z_PS e) = 4
  hZ_gram :
    MvPolynomial.aeval Z_PS (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) = 0
  hinertia : (∑ i : Fin 4, qPlusPS i * qMinusPS i) = 1
  hZr_inv : ∀ e : Fin 6, HahnSeries.ofPowerSeries ℤ κ (Z_PS e) * (r e) ^ 2 = 1
  hd_def : ∀ e : Fin 6, d e = HahnSeries.ofPowerSeries ℤ κ (Z_PS e) * r e
  hr_sum : (∑ e : Fin 6, r e) = HahnSeries.C (algebraMap ℂ κ (U0 : ℂ))
  hNewton_plus : ∀ i : Fin 4,
    let τ_inv := (HahnSeries.ofPowerSeries ℤ κ dt_dz)⁻¹
    let qP := fun k => HahnSeries.ofPowerSeries ℤ κ (qPlusPS k)
    τ_inv * derivLaurent (τ_inv * derivLaurent (qP i)) =
      ∑ j ∈ Finset.univ.erase i, (r (edgeOfPair i j)) ^ 3 * (qP j - qP i)
  hNewton_minus : ∀ i : Fin 4,
    let τ_inv := (HahnSeries.ofPowerSeries ℤ κ dt_dz)⁻¹
    let qM := fun k => HahnSeries.ofPowerSeries ℤ κ (qMinusPS k)
    τ_inv * derivLaurent (τ_inv * derivLaurent (qM i)) =
      ∑ j ∈ Finset.univ.erase i, (r (edgeOfPair i j)) ^ 3 * (qM j - qM i)
  hVirial :
    let τ_inv := (HahnSeries.ofPowerSeries ℤ κ dt_dz)⁻¹
    (∑ i : Fin 4,
      (τ_inv * derivLaurent (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i))) *
        (τ_inv * derivLaurent (HahnSeries.ofPowerSeries ℤ κ (qMinusPS i)))) =
      HahnSeries.C (algebraMap ℂ κ (U0 : ℂ))
  hAngMom :
    let τ_inv := (HahnSeries.ofPowerSeries ℤ κ dt_dz)⁻¹
    let iC := HahnSeries.C (algebraMap ℂ κ Complex.I)
    (∑ i : Fin 4,
      (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i) *
          (τ_inv * derivLaurent (HahnSeries.ofPowerSeries ℤ κ (qMinusPS i))) -
        HahnSeries.ofPowerSeries ℤ κ (qMinusPS i) *
          (τ_inv * derivLaurent (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i))))) =
      -2 * iC * HahnSeries.C (algebraMap ℂ κ (L0 : ℂ))

set_option maxHeartbeats 400000 in
/-- **Zero-Cover Holomorphic Inertial Frame Theorem (`0 sorry`):**
At any finite-shape Laurent arc (`∀ e, 0 ≤ (A.Z e).orderTop`), physical time is finite
(`0 ≤ (A.τ_inv⁻¹).orderTop`, `dt_dz ∈ PowerSeries κ \ {0}`) and gauge-rotating the
`e_*`-reoriented circular frame by `expZeroPS (± i θ)` yields a holomorphic centered inertial
circular power-series model `M : FiniteInertialLaurentModel κ` sharing `(U0, L0, Z, r, d, τ_inv)`
with `A`. -/
theorem LaurentPhaseArc.exists_finiteInertialModel
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (A : LaurentPhaseArc κ) (hfin : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop) :
    ∃ M : FiniteInertialLaurentModel κ,
      M.U0 = A.U0 ∧
      M.L0 = A.L0 ∧
      HahnSeries.ofPowerSeries ℤ κ M.dt_dz = A.τ_inv⁻¹ ∧
      (∀ e : Fin 6, HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) = A.Z e) ∧
      M.r = A.r ∧
      M.d = A.d := by
  -- 1. Extract `Z_PS : Fin 6 → PowerSeries κ` and an edge `e0` with `(A.Z e0).order = 0`:
  choose Z_PS hZ_PS using fun e => (zero_le_orderTop_iff_exists_powerSeries (A.Z e)).mp (hfin e)
  have hofPS_inj : Function.Injective (HahnSeries.ofPowerSeries ℤ κ) :=
    HahnSeries.ofPowerSeries_injective
  have hex_e0 : ∃ e0 : Fin 6, (A.Z e0).coeff 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hc4 := congrArg (fun s : LaurentSeries κ => s.coeff 0) A.hZ_sum
    have hsum0 : (∑ e : Fin 6, A.Z e).coeff 0 = 0 := by
      rw [Fin.sum_univ_six]
      simp only [HahnSeries.coeff_add, hall, add_zero]
    have h4_0 : (4 : LaurentSeries κ).coeff 0 = (4 : κ) := by
      have hc : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
      rw [hc, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    rw [hsum0, h4_0] at hc4
    exact (by norm_num : (4 : κ) ≠ 0) hc4.symm
  obtain ⟨e0, he0_c0⟩ := hex_e0
  have he0_ord : (A.Z e0).orderTop = 0 := by
    apply le_antisymm
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.Z_ne_zero e0)]
      exact WithTop.coe_le_coe.mpr (HahnSeries.order_le_of_coeff_ne_zero he0_c0)
    · exact hfin e0
  have hr_e0_ord : (A.r e0).orderTop = 0 := by
    have h1 := congrArg HahnSeries.orderTop (A.hZr_inv e0)
    rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul, he0_ord, zero_add,
        HahnSeries.orderTop_one, ← HahnSeries.order_eq_orderTop_of_ne_zero (A.r_ne_zero e0)] at h1
    have h2 : (A.r e0).order + (A.r e0).order = 0 := by exact_mod_cast h1
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (A.r_ne_zero e0)]
    exact_mod_cast (by omega : (A.r e0).order = 0)
  have hd_e0_ord : (A.d e0).orderTop = 0 := by
    dsimp [LaurentPhaseArc.d]
    rw [HahnSeries.orderTop_mul, he0_ord, hr_e0_ord, add_zero]
  -- 2. Reorient circular coordinates along `e0 = (i0, i3)`:
  let i0 : Fin 4 := (sqDistPair e0).1
  let i3 : Fin 4 := (sqDistPair e0).2
  have hi03 : i0 ≠ i3 := sqDistPair_fst_ne_snd e0
  let uPlus : LaurentSeries κ := (A.pPlus i3 - A.pPlus i0) * A.r e0
  let uMinus : LaurentSeries κ := (A.pMinus i3 - A.pMinus i0) * A.r e0
  have hu_prod : uPlus * uMinus = 1 := by
    dsimp [uPlus, uMinus, i0, i3]
    calc ((A.pPlus (sqDistPair e0).2 - A.pPlus (sqDistPair e0).1) * A.r e0) *
            ((A.pMinus (sqDistPair e0).2 - A.pMinus (sqDistPair e0).1) * A.r e0)
        = ((A.pPlus (sqDistPair e0).2 - A.pPlus (sqDistPair e0).1) *
            (A.pMinus (sqDistPair e0).2 - A.pMinus (sqDistPair e0).1)) * (A.r e0) ^ 2 := by ring
      _ = A.Z e0 * (A.r e0) ^ 2 := by rw [← A.Z_eq_pPlus_mul_pMinus e0]
      _ = 1 := A.hZr_inv e0
  have huPlus_ne : uPlus ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hu_prod; exact zero_ne_one hu_prod
  have huMinus_ne : uMinus ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hu_prod; exact zero_ne_one hu_prod
  let rPlus (k : Fin 4) : LaurentSeries κ := uMinus * A.pPlus k
  let rMinus (k : Fin 4) : LaurentSeries κ := uPlus * A.pMinus k
  -- Prove `0 ≤ (rPlus k).orderTop` and `0 ≤ (rMinus k).orderTop` for all `k : Fin 4`:
  let ΔP (k : Fin 4) : LaurentSeries κ := rPlus k - rPlus i0
  let ΔM (k : Fin 4) : LaurentSeries κ := rMinus k - rMinus i0
  have hΔ_i0 : ΔP i0 = 0 ∧ ΔM i0 = 0 := ⟨sub_self _, sub_self _⟩
  have hΔ_i3 : ΔP i3 = A.d e0 ∧ ΔM i3 = A.d e0 := by
    constructor
    · dsimp [ΔP, rPlus, uMinus, i0, i3, LaurentPhaseArc.d]
      rw [A.Z_eq_pPlus_mul_pMinus e0]; ring
    · dsimp [ΔM, rMinus, uPlus, i0, i3, LaurentPhaseArc.d]
      rw [A.Z_eq_pPlus_mul_pMinus e0]; ring
  have hΔ_nonneg : ∀ k : Fin 4, 0 ≤ (ΔP k).orderTop ∧ 0 ≤ (ΔM k).orderTop := by
    intro k
    by_cases hk0 : k = i0
    · subst hk0; rw [hΔ_i0.1, hΔ_i0.2]; simp
    · by_cases hk3 : k = i3
      · subst hk3; rw [hΔ_i3.1, hΔ_i3.2, hd_e0_ord]; exact ⟨le_rfl, le_rfl⟩
      · have hprod_k : ΔP k * ΔM k = A.Z (edgeOfPair i0 k) := by
          rw [← A.ZMat_eq_Z_edgeOfPair (Ne.symm hk0)]
          dsimp [LaurentPhaseArc.ZMat, ΔP, ΔM, rPlus, rMinus]
          calc (uMinus * A.pPlus k - uMinus * A.pPlus i0) *
                  (uPlus * A.pMinus k - uPlus * A.pMinus i0)
              = (uPlus * uMinus) * ((A.pPlus k - A.pPlus i0) * (A.pMinus k - A.pMinus i0)) := by ring
            _ = _ := by rw [hu_prod, one_mul]
        have hprod_k3 : (ΔP k - A.d e0) * (ΔM k - A.d e0) = A.Z (edgeOfPair i3 k) := by
          rw [← A.ZMat_eq_Z_edgeOfPair (Ne.symm hk3)]
          have hsubP : ΔP k - A.d e0 = ΔP k - ΔP i3 := by rw [hΔ_i3.1]
          have hsubM : ΔM k - A.d e0 = ΔM k - ΔM i3 := by rw [hΔ_i3.2]
          rw [hsubP, hsubM]
          dsimp [LaurentPhaseArc.ZMat, ΔP, ΔM, rPlus, rMinus]
          calc (uMinus * A.pPlus k - uMinus * A.pPlus i0 -
                  (uMinus * A.pPlus i3 - uMinus * A.pPlus i0)) *
                  (uPlus * A.pMinus k - uPlus * A.pMinus i0 -
                    (uPlus * A.pMinus i3 - uPlus * A.pMinus i0))
              = (uPlus * uMinus) * ((A.pPlus k - A.pPlus i3) * (A.pMinus k - A.pMinus i3)) := by ring
            _ = _ := by rw [hu_prod, one_mul]
        have hsum_d : A.d e0 * (ΔP k + ΔM k) =
            A.Z (edgeOfPair i0 k) + A.Z e0 - A.Z (edgeOfPair i3 k) := by
          rw [← A.d_sq e0, ← hprod_k, ← hprod_k3]; ring
        have hsum_eq : ΔP k + ΔM k =
            A.r e0 * (A.Z (edgeOfPair i0 k) + A.Z e0 - A.Z (edgeOfPair i3 k)) := by
          calc ΔP k + ΔM k = (A.r e0 * A.d e0) * (ΔP k + ΔM k) := by
                rw [mul_comm (A.r e0), A.d_mul_r e0, one_mul]
            _ = A.r e0 * (A.d e0 * (ΔP k + ΔM k)) := by ring
            _ = _ := by rw [hsum_d]
        have hadd_ord : 0 ≤ (ΔP k + ΔM k).orderTop := by
          rw [hsum_eq, HahnSeries.orderTop_mul, hr_e0_ord, zero_add, sub_eq_add_neg]
          refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
          rw [le_min_iff]
          refine ⟨le_trans (le_min (hfin _) (hfin _)) HahnSeries.min_orderTop_le_orderTop_add, ?_⟩
          have hneg : (-A.Z (edgeOfPair i3 k)).orderTop = (A.Z (edgeOfPair i3 k)).orderTop := by
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero (neg_ne_zero.mpr (A.Z_ne_zero _)),
                ← HahnSeries.order_eq_orderTop_of_ne_zero (A.Z_ne_zero _), HahnSeries.order_neg]
          rw [hneg]; exact hfin _
        have hmul_ord : 0 ≤ (ΔP k * ΔM k).orderTop := by
          rw [hprod_k]; exact hfin _
        exact nonneg_orderTop_of_add_and_mul_nonneg hadd_ord hmul_ord
  have hsum_rPlus : (∑ k : Fin 4, rPlus k) = 0 := by
    dsimp [rPlus]; rw [← Finset.mul_sum, A.sum_pPlus, mul_zero]
  have hsum_rMinus : (∑ k : Fin 4, rMinus k) = 0 := by
    dsimp [rMinus]; rw [← Finset.mul_sum, A.sum_pMinus, mul_zero]
  have hrPlus_nonneg : ∀ k : Fin 4, 0 ≤ (rPlus k).orderTop := by
    intro k
    have hrel : rPlus k = ΔP k - HahnSeries.C ((4 : κ)⁻¹) * (∑ m : Fin 4, ΔP m) := by
      have hc : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
        have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
        rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
      have hsum_Δ : (∑ m : Fin 4, ΔP m) = -(4 : LaurentSeries κ) * rPlus i0 := by
        dsimp [ΔP]
        rw [Finset.sum_sub_distrib, hsum_rPlus, Finset.sum_const, Finset.card_fin]
        simp
      rw [hsum_Δ]
      dsimp [ΔP]
      linear_combination -rPlus i0 * hc
    rw [hrel, sub_eq_add_neg]
    refine le_trans (le_min (hΔ_nonneg k).1 ?_) HahnSeries.min_orderTop_le_orderTop_add
    have hsum_nn : 0 ≤ (∑ m : Fin 4, ΔP m).orderTop := by
      rw [Fin.sum_univ_four]
      refine le_trans (le_min ?_ (hΔ_nonneg 3).1) HahnSeries.min_orderTop_le_orderTop_add
      refine le_trans (le_min ?_ (hΔ_nonneg 2).1) HahnSeries.min_orderTop_le_orderTop_add
      exact le_trans (le_min (hΔ_nonneg 0).1 (hΔ_nonneg 1).1) HahnSeries.min_orderTop_le_orderTop_add
    have hneg_eq : -(HahnSeries.C ((4 : κ)⁻¹) * ∑ m : Fin 4, ΔP m) =
        HahnSeries.C (-((4 : κ)⁻¹)) * ∑ m : Fin 4, ΔP m := by
      rw [map_neg, neg_mul]
    rw [hneg_eq, HahnSeries.orderTop_mul]
    exact add_nonneg (orderTop_C_nonneg _) hsum_nn
  have hrMinus_nonneg : ∀ k : Fin 4, 0 ≤ (rMinus k).orderTop := by
    intro k
    have hrel : rMinus k = ΔM k - HahnSeries.C ((4 : κ)⁻¹) * (∑ m : Fin 4, ΔM m) := by
      have hc : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
        have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
        rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
      have hsum_Δ : (∑ m : Fin 4, ΔM m) = -(4 : LaurentSeries κ) * rMinus i0 := by
        dsimp [ΔM]
        rw [Finset.sum_sub_distrib, hsum_rMinus, Finset.sum_const, Finset.card_fin]
        simp
      rw [hsum_Δ]
      dsimp [ΔM]
      linear_combination -rMinus i0 * hc
    rw [hrel, sub_eq_add_neg]
    refine le_trans (le_min (hΔ_nonneg k).2 ?_) HahnSeries.min_orderTop_le_orderTop_add
    have hsum_nn : 0 ≤ (∑ m : Fin 4, ΔM m).orderTop := by
      rw [Fin.sum_univ_four]
      refine le_trans (le_min ?_ (hΔ_nonneg 3).2) HahnSeries.min_orderTop_le_orderTop_add
      refine le_trans (le_min ?_ (hΔ_nonneg 2).2) HahnSeries.min_orderTop_le_orderTop_add
      exact le_trans (le_min (hΔ_nonneg 0).2 (hΔ_nonneg 1).2) HahnSeries.min_orderTop_le_orderTop_add
    have hneg_eq : -(HahnSeries.C ((4 : κ)⁻¹) * ∑ m : Fin 4, ΔM m) =
        HahnSeries.C (-((4 : κ)⁻¹)) * ∑ m : Fin 4, ΔM m := by
      rw [map_neg, neg_mul]
    rw [hneg_eq, HahnSeries.orderTop_mul]
    exact add_nonneg (orderTop_C_nonneg _) hsum_nn
  -- 3. Prove `0 ≤ (A.τ_inv⁻¹).orderTop` and `0 ≤ (i_ω_r * A.τ_inv⁻¹).orderTop`:
  let rVelPlus (k : Fin 4) : LaurentSeries κ := uMinus * A.vPlus k
  let rVelMinus (k : Fin 4) : LaurentSeries κ := uPlus * A.vMinus k
  let i_ω_r : LaurentSeries κ := uMinus * A.Dt uPlus + A.iC * A.ω
  have hu_Dt : uPlus * A.Dt uMinus + uMinus * A.Dt uPlus = 0 := by
    have h := congrArg A.Dt hu_prod
    rw [A.Dt_mul, A.Dt_one] at h
    exact h
  have hrVelP_eq : ∀ k : Fin 4, rVelPlus k = A.Dt (rPlus k) + i_ω_r * rPlus k := by
    intro k
    dsimp [rVelPlus, rPlus, i_ω_r]
    rw [A.vPlus_eq k, A.Dt_mul]
    linear_combination -A.pPlus k * uMinus * hu_Dt + A.pPlus k * A.Dt uMinus * hu_prod
  have hrVelM_eq : ∀ k : Fin 4, rVelMinus k = A.Dt (rMinus k) - i_ω_r * rMinus k := by
    intro k
    dsimp [rVelMinus, rMinus, i_ω_r]
    rw [A.vMinus_eq k, A.Dt_mul]
    linear_combination A.pMinus k * A.Dt uPlus * hu_prod
  have hrIn_1 : (∑ k : Fin 4, rPlus k * rMinus k) = 1 := by
    rw [← A.sum_pPlus_mul_pMinus]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [rPlus, rMinus]
    calc (uMinus * A.pPlus k) * (uPlus * A.pMinus k)
        = (uPlus * uMinus) * (A.pPlus k * A.pMinus k) := by ring
      _ = _ := by rw [hu_prod, one_mul]
  have hrKin : (∑ k : Fin 4, rVelPlus k * rVelMinus k) =
      HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) := by
    rw [← A.sum_vPlus_mul_vMinus]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [rVelPlus, rVelMinus]
    calc (uMinus * A.vPlus k) * (uPlus * A.vMinus k)
        = (uPlus * uMinus) * (A.vPlus k * A.vMinus k) := by ring
      _ = _ := by rw [hu_prod, one_mul]
  have hrAng : (∑ k : Fin 4, (rPlus k * rVelMinus k - rMinus k * rVelPlus k)) =
      -2 * A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) := by
    rw [← A.sum_pPlus_vMinus_sub_pMinus_vPlus]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [rPlus, rMinus, rVelPlus, rVelMinus]
    calc (uMinus * A.pPlus k) * (uPlus * A.vMinus k) -
            (uPlus * A.pMinus k) * (uMinus * A.vPlus k)
        = (uPlus * uMinus) * (A.pPlus k * A.vMinus k - A.pMinus k * A.vPlus k) := by ring
      _ = _ := by rw [hu_prod, one_mul]
  let A_z : LaurentSeries κ :=
    ∑ k : Fin 4, (rPlus k * derivLaurent (rMinus k) - rMinus k * derivLaurent (rPlus k))
  let K_z : LaurentSeries κ :=
    ∑ k : Fin 4, derivLaurent (rPlus k) * derivLaurent (rMinus k)
  have hAng_rel : 2 * i_ω_r =
      A.τ_inv * A_z + 2 * A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) := by
    have h1 := hrAng
    simp_rw [hrVelP_eq, hrVelM_eq] at h1
    dsimp [LaurentPhaseArc.Dt] at h1
    have h2 : (∑ k : Fin 4,
        (rPlus k * (A.τ_inv * derivLaurent (rMinus k) - i_ω_r * rMinus k) -
          rMinus k * (A.τ_inv * derivLaurent (rPlus k) + i_ω_r * rPlus k))) =
        A.τ_inv * A_z - 2 * i_ω_r * (∑ k : Fin 4, rPlus k * rMinus k) := by
      dsimp [A_z]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
    rw [h2, hrIn_1, mul_one] at h1
    linear_combination -h1
  have hSundman : (A.τ_inv) ^ 2 * (K_z + HahnSeries.C ((4 : κ)⁻¹) * A_z ^ 2) =
      HahnSeries.C (algebraMap ℂ κ ((A.U0 - A.L0 ^ 2 : ℝ) : ℂ)) := by
    have hi2 := A.iC_sq
    have hc4 : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
      have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) := (map_ofNat HahnSeries.C 4).symm
      rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
    have hUL_split : (HahnSeries.C (algebraMap ℂ κ ((A.U0 - A.L0 ^ 2 : ℝ) : ℂ)) : LaurentSeries κ) =
        (HahnSeries.C (algebraMap ℂ κ (A.U0 : ℂ)) : LaurentSeries κ) -
          (HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) : LaurentSeries κ) ^ 2 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, map_sub, map_pow]
    rw [hUL_split]
    have h1 := hrKin
    simp_rw [hrVelP_eq, hrVelM_eq] at h1
    dsimp [LaurentPhaseArc.Dt] at h1
    have h2 : (∑ k : Fin 4,
        (A.τ_inv * derivLaurent (rPlus k) + i_ω_r * rPlus k) *
          (A.τ_inv * derivLaurent (rMinus k) - i_ω_r * rMinus k)) =
        (A.τ_inv) ^ 2 * K_z + i_ω_r * (A.τ_inv * A_z) -
          i_ω_r ^ 2 * (∑ k : Fin 4, rPlus k * rMinus k) := by
      dsimp [K_z, A_z]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
    rw [h2, hrIn_1, mul_one] at h1
    apply mul_left_cancel₀ (by norm_num : (4 : LaurentSeries κ) ≠ 0)
    linear_combination 4 * h1 +
      ((A.τ_inv) ^ 2 * A_z ^ 2) * hc4 +
      (2 * i_ω_r - A.τ_inv * A_z + 2 * A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ))) * hAng_rel +
      4 * (HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) : LaurentSeries κ) ^ 2 * hi2
  -- Order bounds on `K_z` and `A_z`:
  have hAz_nn : 0 ≤ A_z.orderTop := by
    dsimp [A_z]
    have hterm : ∀ k : Fin 4,
        0 ≤ (rPlus k * derivLaurent (rMinus k) - rMinus k * derivLaurent (rPlus k)).orderTop := by
      intro k
      rw [sub_eq_add_neg]
      have h1 : 0 ≤ (rPlus k * derivLaurent (rMinus k)).orderTop := by
        rw [HahnSeries.orderTop_mul]
        exact add_nonneg (hrPlus_nonneg k) (orderTop_derivLaurent_nonneg _ (hrMinus_nonneg k))
      have h2 : 0 ≤ (-(rMinus k * derivLaurent (rPlus k))).orderTop := by
        have heq : -(rMinus k * derivLaurent (rPlus k)) =
            (-rMinus k) * derivLaurent (rPlus k) := (neg_mul _ _).symm
        rw [heq, HahnSeries.orderTop_mul]
        have hn : 0 ≤ (-rMinus k).orderTop := by
          by_cases h0 : rMinus k = 0
          · simp [h0]
          · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (neg_ne_zero.mpr h0),
                HahnSeries.order_neg, HahnSeries.order_eq_orderTop_of_ne_zero h0]
            exact hrMinus_nonneg k
        exact add_nonneg hn (orderTop_derivLaurent_nonneg _ (hrPlus_nonneg k))
      exact le_trans (le_min h1 h2) HahnSeries.min_orderTop_le_orderTop_add
    rw [Fin.sum_univ_four]
    refine le_trans (le_min ?_ (hterm 3)) HahnSeries.min_orderTop_le_orderTop_add
    refine le_trans (le_min ?_ (hterm 2)) HahnSeries.min_orderTop_le_orderTop_add
    exact le_trans (le_min (hterm 0) (hterm 1)) HahnSeries.min_orderTop_le_orderTop_add
  have hKz_nn : 0 ≤ K_z.orderTop := by
    dsimp [K_z]
    have hterm : ∀ k : Fin 4, 0 ≤ (derivLaurent (rPlus k) * derivLaurent (rMinus k)).orderTop := by
      intro k
      rw [HahnSeries.orderTop_mul]
      exact add_nonneg (orderTop_derivLaurent_nonneg _ (hrPlus_nonneg k))
        (orderTop_derivLaurent_nonneg _ (hrMinus_nonneg k))
    rw [Fin.sum_univ_four]
    refine le_trans (le_min ?_ (hterm 3)) HahnSeries.min_orderTop_le_orderTop_add
    refine le_trans (le_min ?_ (hterm 2)) HahnSeries.min_orderTop_le_orderTop_add
    exact le_trans (le_min (hterm 0) (hterm 1)) HahnSeries.min_orderTop_le_orderTop_add
  have hHz_nn : 0 ≤ (K_z + HahnSeries.C ((4 : κ)⁻¹) * A_z ^ 2).orderTop := by
    refine le_trans (le_min hKz_nn ?_) HahnSeries.min_orderTop_le_orderTop_add
    rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul]
    have hc : (HahnSeries.C ((4 : κ)⁻¹) : LaurentSeries κ).orderTop = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.orderTop_single (by norm_num : ((4 : κ)⁻¹) ≠ 0)]; rfl
    rw [hc, zero_add]
    exact add_nonneg hAz_nn hAz_nn
  have hUL_ne_κ : algebraMap ℂ κ ((A.U0 - A.L0 ^ 2 : ℝ) : ℂ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℂ κ) (algebraMap ℂ κ).injective).mpr
      (Complex.ofReal_ne_zero.mpr A.hUL_pos.ne')
  have hUL_ord0 :
      (HahnSeries.C (algebraMap ℂ κ ((A.U0 - A.L0 ^ 2 : ℝ) : ℂ)) : LaurentSeries κ).orderTop = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.orderTop_single hUL_ne_κ]; rfl
  have hHz_ne : K_z + HahnSeries.C ((4 : κ)⁻¹) * A_z ^ 2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hSundman
    have hc := congrArg HahnSeries.orderTop hSundman
    rw [HahnSeries.orderTop_zero, hUL_ord0] at hc
    exact WithTop.top_ne_zero hc
  have hτ_ord_le : A.τ_inv.order ≤ 0 := by
    have ho := congrArg HahnSeries.orderTop hSundman
    rw [HahnSeries.orderTop_mul, sq, HahnSeries.orderTop_mul, hUL_ord0,
        ← HahnSeries.order_eq_orderTop_of_ne_zero A.hτ_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hHz_ne] at ho
    have hHz_ge0 : 0 ≤ (K_z + HahnSeries.C ((4 : κ)⁻¹) * A_z ^ 2).order := by
      rw [← HahnSeries.zero_le_orderTop_iff]; exact hHz_nn
    have hsum_z : A.τ_inv.order + A.τ_inv.order +
        (K_z + HahnSeries.C ((4 : κ)⁻¹) * A_z ^ 2).order = 0 := by
      exact_mod_cast ho
    omega
  have hdt_nn : 0 ≤ (A.τ_inv⁻¹).orderTop := by
    have hinv_ne : A.τ_inv⁻¹ ≠ 0 := inv_ne_zero A.hτ_ne
    have hprod1 : A.τ_inv * A.τ_inv⁻¹ = 1 := mul_inv_cancel₀ A.hτ_ne
    have ho := congrArg HahnSeries.orderTop hprod1
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_one,
        ← HahnSeries.order_eq_orderTop_of_ne_zero A.hτ_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne] at ho
    have hsum0 : A.τ_inv.order + (A.τ_inv⁻¹).order = 0 := by exact_mod_cast ho
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hinv_ne]
    exact_mod_cast (by omega : 0 ≤ (A.τ_inv⁻¹).order)
  obtain ⟨dt_dz, hdt_dz⟩ := (zero_le_orderTop_iff_exists_powerSeries (A.τ_inv⁻¹)).mp hdt_nn
  have hdt_ne : dt_dz ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdt_dz
    exact inv_ne_zero A.hτ_ne hdt_dz
  -- Holomorphic angular differential `i_dθ_dz := i_ω_r * A.τ_inv⁻¹`:
  have hidθ_eq : i_ω_r * A.τ_inv⁻¹ =
      HahnSeries.C ((2 : κ)⁻¹) * A_z +
        A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) * A.τ_inv⁻¹ := by
    have hc2 : HahnSeries.C ((2 : κ)⁻¹) * (2 : LaurentSeries κ) = 1 := by
      have h2 : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) := (map_ofNat HahnSeries.C 2).symm
      rw [h2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : κ) ≠ 0), map_one]
    apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
    have hmul := congrArg (fun s => s * A.τ_inv⁻¹) hAng_rel
    rw [add_mul, mul_assoc A.τ_inv A_z, mul_comm A_z A.τ_inv⁻¹, ← mul_assoc A.τ_inv,
        mul_inv_cancel₀ A.hτ_ne, one_mul] at hmul
    linear_combination hmul - A_z * hc2
  have hidθ_nn : 0 ≤ (i_ω_r * A.τ_inv⁻¹).orderTop := by
    rw [hidθ_eq]
    refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
    · rw [HahnSeries.orderTop_mul]
      exact add_nonneg (orderTop_C_nonneg _) hAz_nn
    · rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_mul]
      have hiC_nn : 0 ≤ A.iC.orderTop := orderTop_C_nonneg (algebraMap ℂ κ Complex.I)
      have hL0_nn : 0 ≤ (HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ)) : LaurentSeries κ).orderTop :=
        orderTop_C_nonneg _
      exact add_nonneg (add_nonneg hiC_nn hL0_nn) hdt_nn
  -- 4. Integrate `i_dθ_PS` and gauge-rotate `(rPlusPS, rMinusPS)` by `expZeroPS (± h_θ)`:
  obtain ⟨i_dθ_PS, hi_dθ_PS⟩ :=
    (zero_le_orderTop_iff_exists_powerSeries (i_ω_r * A.τ_inv⁻¹)).mp hidθ_nn
  choose rPlusPS hrPlusPS using fun k =>
    (zero_le_orderTop_iff_exists_powerSeries (rPlus k)).mp (hrPlus_nonneg k)
  choose rMinusPS hrMinusPS using fun k =>
    (zero_le_orderTop_iff_exists_powerSeries (rMinus k)).mp (hrMinus_nonneg k)
  let h_θ : PowerSeries κ := intPS i_dθ_PS
  have hh_θ0 : h_θ.constantCoeff = 0 := constantCoeff_intPS i_dθ_PS
  have hneg_θ0 : (-h_θ).constantCoeff = 0 := by rw [map_neg, hh_θ0, neg_zero]
  have hderiv_θ : derivPS h_θ = i_dθ_PS := derivPS_intPS i_dθ_PS
  let E_plus : PowerSeries κ := expZeroPS h_θ
  let E_minus : PowerSeries κ := expZeroPS (-h_θ)
  have hE_prod_PS : E_plus * E_minus = 1 := expZeroPS_mul_neg hh_θ0
  let qPlusPS (k : Fin 4) : PowerSeries κ := E_plus * rPlusPS k
  let qMinusPS (k : Fin 4) : PowerSeries κ := E_minus * rMinusPS k
  let EP : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ E_plus
  let EM : LaurentSeries κ := HahnSeries.ofPowerSeries ℤ κ E_minus
  have hE_prod : EP * EM = 1 := by
    dsimp [EP, EM]
    rw [← map_mul, hE_prod_PS, map_one]
  have hi_ω_eq : A.τ_inv * HahnSeries.ofPowerSeries ℤ κ i_dθ_PS = i_ω_r := by
    rw [← hi_dθ_PS, mul_comm A.τ_inv, mul_assoc, inv_mul_cancel₀ A.hτ_ne, mul_one]
  have hDt_EP : A.Dt EP = i_ω_r * EP := by
    dsimp [LaurentPhaseArc.Dt, EP, E_plus]
    rw [derivLaurent_ofPowerSeries, derivPS_expZeroPS hh_θ0, hderiv_θ,
        map_mul, ← mul_assoc, hi_ω_eq]
  have hDt_EM : A.Dt EM = -i_ω_r * EM := by
    dsimp [LaurentPhaseArc.Dt, EM, E_minus]
    rw [derivLaurent_ofPowerSeries, derivPS_expZeroPS hneg_θ0, map_neg, hderiv_θ,
        neg_mul, map_neg, map_mul, mul_neg, ← mul_assoc, hi_ω_eq, neg_mul]
  let wPlus : LaurentSeries κ := EP * uMinus
  let wMinus : LaurentSeries κ := EM * uPlus
  have hw_prod : wPlus * wMinus = 1 := by
    dsimp [wPlus, wMinus]
    calc (EP * uMinus) * (EM * uPlus) = (EP * EM) * (uPlus * uMinus) := by ring
      _ = 1 := by rw [hE_prod, hu_prod, mul_one]
  have hqP_eq : ∀ k : Fin 4,
      HahnSeries.ofPowerSeries ℤ κ (qPlusPS k) = wPlus * A.pPlus k := by
    intro k
    dsimp [qPlusPS, wPlus, EP]
    rw [map_mul, ← hrPlusPS k]
    dsimp [rPlus]; ring
  have hqM_eq : ∀ k : Fin 4,
      HahnSeries.ofPowerSeries ℤ κ (qMinusPS k) = wMinus * A.pMinus k := by
    intro k
    dsimp [qMinusPS, wMinus, EM]
    rw [map_mul, ← hrMinusPS k]
    dsimp [rMinus]; ring
  have hDt_wPlus : A.Dt wPlus = A.iC * A.ω * wPlus := by
    dsimp [wPlus]
    rw [A.Dt_mul, hDt_EP]
    dsimp [i_ω_r]
    linear_combination EP * uMinus * hu_Dt - EP * A.Dt uMinus * hu_prod
  have hDt_wMinus : A.Dt wMinus = -A.iC * A.ω * wMinus := by
    dsimp [wMinus]
    rw [A.Dt_mul, hDt_EM]
    dsimp [i_ω_r]
    linear_combination -EM * A.Dt uPlus * hu_prod
  have hDt_qP : ∀ k : Fin 4,
      A.Dt (HahnSeries.ofPowerSeries ℤ κ (qPlusPS k)) = wPlus * A.vPlus k := by
    intro k
    rw [hqP_eq k, A.Dt_mul, hDt_wPlus, A.vPlus_eq k]
    ring
  have hDt_qM : ∀ k : Fin 4,
      A.Dt (HahnSeries.ofPowerSeries ℤ κ (qMinusPS k)) = wMinus * A.vMinus k := by
    intro k
    rw [hqM_eq k, A.Dt_mul, hDt_wMinus, A.vMinus_eq k]
    ring
  have hτ_eq : (HahnSeries.ofPowerSeries ℤ κ dt_dz)⁻¹ = A.τ_inv := by
    rw [← hdt_dz, inv_inv]
  let hofPS_algHom : PowerSeries κ →ₐ[κ] LaurentSeries κ :=
    { HahnSeries.ofPowerSeries ℤ κ with
      commutes' := fun _ => rfl }
  refine ⟨
    { U0 := A.U0
      L0 := A.L0
      hU0_sq := A.hU0_sq
      hUL_pos := A.hUL_pos
      dt_dz := dt_dz
      hdt_ne := hdt_ne
      qPlusPS := qPlusPS
      qMinusPS := qMinusPS
      Z_PS := Z_PS
      r := A.r
      d := A.d
      hsum_qPlus := by
        apply hofPS_inj
        rw [map_sum, map_zero]
        simp_rw [hqP_eq, ← Finset.mul_sum, A.sum_pPlus, mul_zero]
      hsum_qMinus := by
        apply hofPS_inj
        rw [map_sum, map_zero]
        simp_rw [hqM_eq, ← Finset.mul_sum, A.sum_pMinus, mul_zero]
      hZ_PS_eq := fun e => by
        apply hofPS_inj
        rw [← hZ_PS e, map_mul, map_sub, map_sub, hqP_eq, hqP_eq, hqM_eq, hqM_eq,
            A.Z_eq_pPlus_mul_pMinus e]
        calc (A.pPlus (sqDistPair e).2 - A.pPlus (sqDistPair e).1) *
                (A.pMinus (sqDistPair e).2 - A.pMinus (sqDistPair e).1)
            = (wPlus * wMinus) *
                ((A.pPlus (sqDistPair e).2 - A.pPlus (sqDistPair e).1) *
                  (A.pMinus (sqDistPair e).2 - A.pMinus (sqDistPair e).1)) := by
                rw [hw_prod, one_mul]
          _ = _ := by ring
      hZ_sum := by
        apply hofPS_inj
        rw [map_sum, map_ofNat]
        simp_rw [← hZ_PS]
        exact A.hZ_sum
      hZ_gram := by
        apply hofPS_inj
        rw [map_zero]
        have hcomp : hofPS_algHom.comp (MvPolynomial.aeval Z_PS) =
            MvPolynomial.aeval (fun e => hofPS_algHom (Z_PS e)) := by
          apply MvPolynomial.algHom_ext; intro e; simp
        have hev := DFunLike.congr_fun hcomp
          (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6)
        have hlhs : HahnSeries.ofPowerSeries ℤ κ
            (MvPolynomial.aeval Z_PS
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6)) =
            (hofPS_algHom.comp (MvPolynomial.aeval Z_PS))
              (MvPolynomial.map (algebraMap ℂ κ) planarGramClearedMvPoly6) := rfl
        have hfun : (fun e => hofPS_algHom (Z_PS e)) = A.Z := by
          funext e
          exact (hZ_PS e).symm
        rw [hlhs, hev, hfun]
        exact A.hZ_gram
      hinertia := by
        apply hofPS_inj
        rw [map_sum, map_one, ← A.sum_pPlus_mul_pMinus]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hqP_eq k, hqM_eq k]
        calc (wPlus * A.pPlus k) * (wMinus * A.pMinus k)
            = (wPlus * wMinus) * (A.pPlus k * A.pMinus k) := by ring
          _ = A.pPlus k * A.pMinus k := by rw [hw_prod, one_mul]
      hZr_inv := fun e => by rw [← hZ_PS e]; exact A.hZr_inv e
      hd_def := fun e => by rw [← hZ_PS e]; rfl
      hr_sum := A.hr_sum
      hNewton_plus := fun i => by
        dsimp only
        rw [hτ_eq]
        change A.Dt (A.Dt (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i))) = _
        rw [hDt_qP i, A.Dt_mul, hDt_wPlus]
        have hacc : wPlus * A.Dt (A.vPlus i) + A.vPlus i * (A.iC * A.ω * wPlus) =
            wPlus * (A.Dt (A.vPlus i) + A.iC * A.ω * A.vPlus i) := by ring
        rw [hacc, A.Dt_vPlus_eq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [A.rMat_eq_r_edgeOfPair hij, hqP_eq j, hqP_eq i]
        ring
      hNewton_minus := fun i => by
        dsimp only
        rw [hτ_eq]
        change A.Dt (A.Dt (HahnSeries.ofPowerSeries ℤ κ (qMinusPS i))) = _
        rw [hDt_qM i, A.Dt_mul, hDt_wMinus]
        have hacc : wMinus * A.Dt (A.vMinus i) + A.vMinus i * (-A.iC * A.ω * wMinus) =
            wMinus * (A.Dt (A.vMinus i) - A.iC * A.ω * A.vMinus i) := by ring
        rw [hacc, A.Dt_vMinus_eq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [A.rMat_eq_r_edgeOfPair hij, hqM_eq j, hqM_eq i]
        ring
      hVirial := by
        dsimp only
        rw [hτ_eq]
        rw [← A.sum_vPlus_mul_vMinus]
        refine Finset.sum_congr rfl fun i _ => ?_
        change A.Dt (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i)) *
            A.Dt (HahnSeries.ofPowerSeries ℤ κ (qMinusPS i)) = _
        rw [hDt_qP i, hDt_qM i]
        calc (wPlus * A.vPlus i) * (wMinus * A.vMinus i)
            = (wPlus * wMinus) * (A.vPlus i * A.vMinus i) := by ring
          _ = A.vPlus i * A.vMinus i := by rw [hw_prod, one_mul]
      hAngMom := by
        dsimp only
        rw [hτ_eq]
        change _ = -2 * A.iC * HahnSeries.C (algebraMap ℂ κ (A.L0 : ℂ))
        rw [← A.sum_pPlus_vMinus_sub_pMinus_vPlus]
        refine Finset.sum_congr rfl fun i _ => ?_
        change HahnSeries.ofPowerSeries ℤ κ (qPlusPS i) *
            A.Dt (HahnSeries.ofPowerSeries ℤ κ (qMinusPS i)) -
          HahnSeries.ofPowerSeries ℤ κ (qMinusPS i) *
            A.Dt (HahnSeries.ofPowerSeries ℤ κ (qPlusPS i)) = _
        rw [hDt_qP i, hDt_qM i, hqP_eq i, hqM_eq i]
        calc (wPlus * A.pPlus i) * (wMinus * A.vMinus i) -
                (wMinus * A.pMinus i) * (wPlus * A.vPlus i)
            = (wPlus * wMinus) * (A.pPlus i * A.vMinus i - A.pMinus i * A.vPlus i) := by ring
          _ = A.pPlus i * A.vMinus i - A.pMinus i * A.vPlus i := by rw [hw_prod, one_mul] },
    rfl, rfl, hdt_dz.symm, fun e => (hZ_PS e).symm, rfl, rfl⟩

/-- Packages `LaurentPhaseArc.exists_finiteInertialModel` directly into a
`FiniteInertialLaurentModel κ` (`0 sorry`). -/
noncomputable def LaurentPhaseArc.finiteInertialModel
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (A : LaurentPhaseArc κ) (hfin : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop) :
    FiniteInertialLaurentModel κ :=
  Classical.choose (A.exists_finiteInertialModel hfin)

lemma LaurentPhaseArc.finiteInertialModel_spec
    {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]
    (A : LaurentPhaseArc κ) (hfin : ∀ e : Fin 6, 0 ≤ (A.Z e).orderTop) :
    let M := A.finiteInertialModel hfin
    M.U0 = A.U0 ∧
    M.L0 = A.L0 ∧
    HahnSeries.ofPowerSeries ℤ κ M.dt_dz = A.τ_inv⁻¹ ∧
    (∀ e : Fin 6, HahnSeries.ofPowerSeries ℤ κ (M.Z_PS e) = A.Z e) ∧
    M.r = A.r ∧
    M.d = A.d :=
  Classical.choose_spec (A.exists_finiteInertialModel hfin)

end Saari.EqualMass
