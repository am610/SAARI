import Saari.EqualMassDimOne.Normalize

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Equal-Mass (`d = 1 & 2`): Exclusion of `5` Vanishing Distances & Reduction of `3` Vanishing Distances to `k = 1` Normalized True Triple or Order-`1/2` Nontrue Triangle (`0 sorry`)

Polymorphic over `{κ : Type*} [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra ℂ κ]`, proving:
1. **`no_square_eq_17_mul_sq` & `FiniteInertialLaurentModel.no_five_zeros` (`0 sorry`):**
   Complete formalization of `saari_equal_mass.tex` Section 7.2 (`lines 4021–4102`), ruling out
   all 5-edge finite-time collision configurations.
2. **`triple_centered_force_identities` (`0 sorry`):**
   Algebraic force-zero impossibility (`no_both_tri_zero_force`), symmetric mass-inner-product
   identity (`triIP_triFu_triFv_left`, `triIP_triFu_triFv_right`), and cube-root equality
   (`equal_cubes_of_zero_sum_and_zero_inv_sq_sum`).
3. **`FiniteInertialLaurentModel.three_zeros_true_triple_or_half_nontrue_triangle` (`0 sorry`):**
   Complete formalization of `saari_equal_mass.tex` Section 7.1 (`lines 3460–3512, 3715–3736`)
   together with root-time divisibility and `exists_deflatedTime` (`k ↦ 1`), reducing any 3-zero
   `FiniteInertialLaurentModel κ` (`∀ e, 0 ≤ (d e).order`) to a `k = 1` normalized model `M0`:
   - **Case A (`k = 1` Normalized True Triple):** `M0.IsNormalizedTime`, `M0.m_t = 3`,
     `{0, 1, 3}` vanish of order `2`, `{2, 4, 5}` have order `0`, all circular differences on
     `{0, 1, 2}` have order `2`, and
     `((M0.r 0).coeff (-2)) ^ 3 = ((M0.r 1).coeff (-2)) ^ 3 = ((M0.r 3).coeff (-2)) ^ 3 = 2 / 27`.
   - **Case B (`k = 1` Normalized Order-`1/2` Nontrue Triangle):** `M0.IsNormalizedTime`,
     `M0.m_t = 2`, `{0, 1, 3}` vanish of order `1`, `{2, 4, 5}` have order `0`,
     `(M0.qP j - M0.qP i).coeff 0 ≠ 0` and `(M0.qM j - M0.qM i).order = 2` on `{0, 1, 2}`.
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors
open Finset Set

namespace Saari.EqualMass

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

/-! ## 1. Mod-3 Irrationality Helper, Triple Force Algebra, & Normalized `Dt²` Helpers (`0 sorry`) -/

/-- Over `ℤ`, `x ^ 2 = 17 * y ^ 2` implies `y = 0` (`17 ≡ 2 (mod 3)`, `0 sorry`). -/
lemma no_square_eq_17_mul_sq : ∀ x y : ℤ, x ^ 2 = 17 * y ^ 2 → y = 0 := by
  suffices h : ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x ^ 2 = 17 * y ^ 2 → y = 0 from
    fun x y hxy => h y.natAbs x y rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn hxy
    by_cases hy0 : y = 0
    · exact hy0
    · exfalso
      let qx : ℤ := x / 3
      let rx : ℤ := x % 3
      let qy : ℤ := y / 3
      let ry : ℤ := y % 3
      have hx_eq : x = 3 * qx + rx := by dsimp only [qx, rx]; omega
      have hy_eq : y = 3 * qy + ry := by dsimp only [qy, ry]; omega
      have hrx_cases : rx = 0 ∨ rx = 1 ∨ rx = 2 := by dsimp [rx]; omega
      have hry_cases : ry = 0 ∨ ry = 1 ∨ ry = 2 := by dsimp [ry]; omega
      have hmod : (rx ^ 2 - 17 * ry ^ 2) % 3 = 0 := by
        have hdiff : rx ^ 2 - 17 * ry ^ 2 =
            (x ^ 2 - 17 * y ^ 2) - 3 * (3 * qx ^ 2 + 2 * qx * rx - 51 * qy ^ 2 - 34 * qy * ry) := by
          rw [hx_eq, hy_eq]; ring
        rw [hdiff, sub_eq_zero.mpr hxy]; omega
      have hr0 : rx = 0 ∧ ry = 0 := by
        rcases hrx_cases with hrx | hrx | hrx <;> rcases hry_cases with hry | hry | hry <;>
          rw [hrx, hry] at hmod <;> omega
      rw [hr0.1, add_zero] at hx_eq
      rw [hr0.2, add_zero] at hy_eq
      have hq_eq : qx ^ 2 = 17 * qy ^ 2 := by
        have h9 : 9 * (qx ^ 2 - 17 * qy ^ 2) = 0 := by
          calc 9 * (qx ^ 2 - 17 * qy ^ 2) = (3 * qx) ^ 2 - 17 * (3 * qy) ^ 2 := by ring
            _ = x ^ 2 - 17 * y ^ 2 := by rw [← hx_eq, ← hy_eq]
            _ = 0 := sub_eq_zero.mpr hxy
        omega
      have hqy_lt : qy.natAbs < n := by rw [← hn, hy_eq]; omega
      have hqy0 : qy = 0 := ih qy.natAbs hqy_lt qx qy rfl hq_eq
      rw [hqy0, mul_zero] at hy_eq
      exact hy0 hy_eq

/-- Relative acceleration components `(Fu, Fv)` on triangle differences `(u, v) = (x_1 - x_0, x_2 - x_0)`
with inverse-cube weights `(w0, w1, w3)` on edges `(0 = (0,1), 1 = (0,2), 3 = (1,2))`. -/
def triFu {κ : Type*} [Ring κ] (w0 w1 w3 u v : κ) : κ :=
  -2 * w0 * u - w1 * v + w3 * (v - u)

def triFv {κ : Type*} [Ring κ] (w0 w1 w3 u v : κ) : κ :=
  -w0 * u - 2 * w1 * v - w3 * (v - u)

/-- Scaled centered mass inner product `3 * ∑_{i=0}^2 x_i y_i = uP*uM + vP*vM + (vP - uP)*(vM - uM)`. -/
def triIP {κ : Type*} [Ring κ] (uP vP uM vM : κ) : κ :=
  uP * uM + vP * vM + (vP - uP) * (vM - uM)

lemma triFu_triFv_eq_zero_iff {κ : Type*} [Field κ] [CharZero κ]
    (w0 w1 w3 u v : κ) :
    triFu w0 w1 w3 u v = 0 ∧ triFv w0 w1 w3 u v = 0 ↔
      w0 * u + w1 * v = 0 ∧ w3 * (v - u) = w0 * u := by
  dsimp [triFu, triFv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
      linear_combination -h1 - h2
    · apply mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
      linear_combination 2 * h1 - h2
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination -h1 + h2, by linear_combination -2 * h1 - h2⟩

/-- **Zero-Force Triangle Impossibility (`saari_equal_mass.tex:3490–3496, 3728–3730`, `0 sorry`):**
Over any characteristic-zero field `κ`, `(triFu, triFv)` with weights `(κ0^3, κ1^3, κ3^3)` cannot
simultaneously kill both `(uP, vP)` and `(uM, vM)` when `uP * uM = κ0⁻²`, `vP * vM = κ1⁻²`, and
`(vP - uP) * (vM - uM) = κ3⁻²`. -/
lemma no_both_tri_zero_force {κ : Type*} [Field κ] [CharZero κ]
    {κ0 κ1 κ3 uP vP uM vM : κ}
    (hκ0 : κ0 ≠ 0) (hκ1 : κ1 ≠ 0) (hκ3 : κ3 ≠ 0)
    (hp0 : uP * uM = (κ0⁻¹) ^ 2)
    (hp1 : vP * vM = (κ1⁻¹) ^ 2)
    (hp3 : (vP - uP) * (vM - uM) = (κ3⁻¹) ^ 2)
    (hFuP : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) uP vP = 0)
    (hFvP : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) uP vP = 0)
    (hFuM : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) uM vM = 0)
    (hFvM : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) uM vM = 0) : False := by
  obtain ⟨h01P, h03P⟩ := (triFu_triFv_eq_zero_iff _ _ _ _ _).mp ⟨hFuP, hFvP⟩
  obtain ⟨h01M, h03M⟩ := (triFu_triFv_eq_zero_iff _ _ _ _ _).mp ⟨hFuM, hFvM⟩
  have huP_ne : uP ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hp0; exact pow_ne_zero 2 (inv_ne_zero hκ0) hp0.symm
  have hprod0 : uP * uM * κ0 ^ 2 = 1 := by
    rw [hp0, ← mul_pow, inv_mul_cancel₀ hκ0, one_pow]
  have hprod1 : vP * vM * κ1 ^ 2 = 1 := by
    rw [hp1, ← mul_pow, inv_mul_cancel₀ hκ1, one_pow]
  have hprod3 : (vP - uP) * (vM - uM) * κ3 ^ 2 = 1 := by
    rw [hp3, ← mul_pow, inv_mul_cancel₀ hκ3, one_pow]
  have hκ1_4 : κ1 ^ 4 = κ0 ^ 4 := by
    have hmul : (κ0 ^ 3 * uP) * (κ0 ^ 3 * uM) = (-κ1 ^ 3 * vP) * (-κ1 ^ 3 * vM) := by
      have e1 : κ0 ^ 3 * uP = -κ1 ^ 3 * vP := by linear_combination h01P
      have e2 : κ0 ^ 3 * uM = -κ1 ^ 3 * vM := by linear_combination h01M
      rw [e1, e2]
    linear_combination -hmul + κ0 ^ 4 * hprod0 - κ1 ^ 4 * hprod1
  have hκ3_4 : κ3 ^ 4 = κ0 ^ 4 := by
    have hmul : (κ3 ^ 3 * (vP - uP)) * (κ3 ^ 3 * (vM - uM)) = (κ0 ^ 3 * uP) * (κ0 ^ 3 * uM) := by
      rw [h03P, h03M]
    linear_combination hmul - κ3 ^ 4 * hprod3 + κ0 ^ 4 * hprod0
  let ζ : κ := vP * uP⁻¹
  have hζ_rel1 : κ1 ^ 3 * ζ = -κ0 ^ 3 := by
    dsimp only [ζ]
    have huinv : uP * uP⁻¹ = 1 := mul_inv_cancel₀ huP_ne
    linear_combination uP⁻¹ * h01P - κ0 ^ 3 * huinv
  have hζ_rel3 : κ3 ^ 3 * (ζ - 1) = κ0 ^ 3 := by
    dsimp only [ζ]
    have huinv : uP * uP⁻¹ = 1 := mul_inv_cancel₀ huP_ne
    linear_combination uP⁻¹ * h03P + (κ3 ^ 3 + κ0 ^ 3) * huinv
  have hζ4 : ζ ^ 4 - 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 12 hκ1)
    have hpow := congrArg (fun x : κ => x ^ 4) hζ_rel1
    have hκ12 : (κ1 ^ 4) ^ 3 = (κ0 ^ 4) ^ 3 := by rw [hκ1_4]
    linear_combination hpow - hκ12
  have hζm1_4 : (ζ - 1) ^ 4 - 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 12 hκ3)
    have hpow := congrArg (fun x : κ => x ^ 4) hζ_rel3
    have hκ32 : (κ3 ^ 4) ^ 3 = (κ0 ^ 4) ^ 3 := by rw [hκ3_4]
    linear_combination hpow - hκ32
  have hR1 : 4 * ζ ^ 3 - 6 * ζ ^ 2 + 4 * ζ - 1 = 0 := by linear_combination hζ4 - hζm1_4
  have hS : 2 * ζ ^ 2 - 2 * ζ - 1 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (-5 : κ) ≠ 0)
    linear_combination (2 * ζ + 3) * hR1 - 8 * hζ4
  have hR4 : 4 * ζ - 2 = 0 := by linear_combination hR1 - (2 * ζ - 1) * hS
  have h12 : (-12 : κ) = 0 := by linear_combination 8 * hS - (4 * ζ - 2) * hR4
  norm_num at h12

lemma triIP_triFu_triFv_left {κ : Type*} [CommRing κ]
    (w0 w1 w3 uP vP uM vM : κ) :
    triIP (triFu w0 w1 w3 uP vP) (triFv w0 w1 w3 uP vP) uM vM =
      -3 * (w0 * (uP * uM) + w1 * (vP * vM) + w3 * ((vP - uP) * (vM - uM))) := by
  dsimp [triIP, triFu, triFv]; ring

lemma triIP_triFu_triFv_right {κ : Type*} [CommRing κ]
    (w0 w1 w3 uP vP uM vM : κ) :
    triIP uP vP (triFu w0 w1 w3 uM vM) (triFv w0 w1 w3 uM vM) =
      -3 * (w0 * (uP * uM) + w1 * (vP * vM) + w3 * ((vP - uP) * (vM - uM))) := by
  dsimp [triIP, triFu, triFv]; ring

/-- If `κ0, κ1, κ3 ≠ 0` satisfy `κ0 + κ1 + κ3 = 0` and `(κ0⁻¹)^2 + (κ1⁻¹)^2 + (κ3⁻¹)^2 = 0`, then
`κ0^3 = κ1^3 = κ3^3`, `κ0^2 + κ0*κ1 + κ1^2 = 0`, and `(triFu, triFv)` acts as `-3 * κ0^3 • id` (`0 sorry`). -/
lemma equal_cubes_of_zero_sum_and_zero_inv_sq_sum {κ : Type*} [Field κ] [CharZero κ]
    {κ0 κ1 κ3 : κ} (hκ0 : κ0 ≠ 0) (hκ1 : κ1 ≠ 0) (hκ3 : κ3 ≠ 0)
    (hsum : κ0 + κ1 + κ3 = 0)
    (hinv2 : (κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2 = 0) :
    κ0 ^ 3 = κ1 ^ 3 ∧ κ1 ^ 3 = κ3 ^ 3 ∧ κ0 ^ 2 + κ0 * κ1 + κ1 ^ 2 = 0 ∧
    (∀ u v : κ,
      triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) u v = -3 * κ0 ^ 3 * u ∧
      triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) u v = -3 * κ0 ^ 3 * v) := by
  have hi0 : κ0 * κ0⁻¹ = 1 := mul_inv_cancel₀ hκ0
  have hi1 : κ1 * κ1⁻¹ = 1 := mul_inv_cancel₀ hκ1
  have hi3 : κ3 * κ3⁻¹ = 1 := mul_inv_cancel₀ hκ3
  have he2_sq : (κ1 * κ3) ^ 2 + (κ0 * κ3) ^ 2 + (κ0 * κ1) ^ 2 = 0 := by
    have h1 : (κ0 * κ0⁻¹) ^ 2 * (κ1 * κ3) ^ 2 = (κ1 * κ3) ^ 2 := by rw [hi0]; ring
    have h2 : (κ1 * κ1⁻¹) ^ 2 * (κ0 * κ3) ^ 2 = (κ0 * κ3) ^ 2 := by rw [hi1]; ring
    have h3 : (κ3 * κ3⁻¹) ^ 2 * (κ0 * κ1) ^ 2 = (κ0 * κ1) ^ 2 := by rw [hi3]; ring
    linear_combination (κ0 * κ1 * κ3) ^ 2 * hinv2 - h1 - h2 - h3
  have he2_pow : (κ1 * κ3 + κ0 * κ3 + κ0 * κ1) ^ 2 = 0 := by
    linear_combination he2_sq + 2 * κ0 * κ1 * κ3 * hsum
  have he2 : κ1 * κ3 + κ0 * κ3 + κ0 * κ1 = 0 := sq_eq_zero_iff.mp he2_pow
  have hc0 : κ0 ^ 3 = κ0 * κ1 * κ3 := by
    linear_combination κ0 ^ 2 * hsum - κ0 * he2
  have hc1 : κ1 ^ 3 = κ0 * κ1 * κ3 := by
    linear_combination κ1 ^ 2 * hsum - κ1 * he2
  have hc3 : κ3 ^ 3 = κ0 * κ1 * κ3 := by
    linear_combination κ3 ^ 2 * hsum - κ3 * he2
  have h01 : κ0 ^ 3 = κ1 ^ 3 := hc0.trans hc1.symm
  have h13 : κ1 ^ 3 = κ3 ^ 3 := hc1.trans hc3.symm
  have hne01 : κ0 ≠ κ1 := fun heq => by
    have hk3 : κ3 = -2 * κ0 := by rw [← heq] at hsum; linear_combination hsum
    have h9 : (9 : κ) * κ0 ^ 3 = 0 := by
      have h3eq : κ3 ^ 3 = κ0 ^ 3 := h13.symm.trans h01.symm
      rw [hk3] at h3eq
      linear_combination -h3eq
    exact mul_ne_zero (by norm_num : (9 : κ) ≠ 0) (pow_ne_zero 3 hκ0) h9
  have hcyc : κ0 ^ 2 + κ0 * κ1 + κ1 ^ 2 = 0 := by
    have hfac : (κ0 - κ1) * (κ0 ^ 2 + κ0 * κ1 + κ1 ^ 2) = 0 := by
      linear_combination h01
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne01)
  refine ⟨h01, h13, hcyc, fun u v => ?_⟩
  rw [← h13, ← h01]
  dsimp [triFu, triFv]
  exact ⟨by ring, by ring⟩

/-- Cauchy product at a minimal non-divisible index `N ≥ 1`: if `0 ≤ A.orderTop`, `0 ≤ B.orderTop`,
and both `A, B` vanish at all `j < N` with `¬(k ∣ j)`, then
`(A * B).coeff N = A.coeff 0 * B.coeff N + A.coeff N * B.coeff 0` (`0 sorry`). -/
lemma coeff_mul_holo_at_not_dvd {κ : Type*} [Field κ]
    {A B : LaurentSeries κ} {k : ℤ} {N : ℕ} (hN : 1 ≤ N) (hN_nd : ¬(k ∣ (N : ℤ)))
    (hA0 : ((0 : ℤ) : WithTop ℤ) ≤ A.orderTop)
    (hB0 : ((0 : ℤ) : WithTop ℤ) ≤ B.orderTop)
    (hA : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → A.coeff j = 0)
    (hB : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → B.coeff j = 0) :
    (A * B).coeff (N : ℤ) = A.coeff 0 * B.coeff (N : ℤ) + A.coeff (N : ℤ) * B.coeff 0 := by
  obtain ⟨gA, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries A).mp hA0
  obtain ⟨gB, rfl⟩ := (zero_le_orderTop_iff_exists_powerSeries B).mp hB0
  rw [← map_mul, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
  let pair0 : ℕ × ℕ := (0, N)
  let pairN : ℕ × ℕ := (N, 0)
  have hne_pair : pair0 ≠ pairN := fun h => by
    have h1 := congrArg Prod.fst h; dsimp [pair0, pairN] at h1; omega
  have hsub : ({pair0, pairN} : Finset (ℕ × ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal N := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only [pair0]; omega)
    · rcases Finset.mem_singleton.mp hp with rfl
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only [pairN]; omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne_pair]
    dsimp only [pair0, pairN]
    change PowerSeries.coeff 0 gA * PowerSeries.coeff N gB +
        PowerSeries.coeff N gA * PowerSeries.coeff 0 gB =
      (HahnSeries.ofPowerSeries ℤ κ gA).coeff (0 : ℕ) *
        (HahnSeries.ofPowerSeries ℤ κ gB).coeff (N : ℕ) +
      (HahnSeries.ofPowerSeries ℤ κ gA).coeff (N : ℕ) *
        (HahnSeries.ofPowerSeries ℤ κ gB).coeff (0 : ℕ)
    simp only [HahnSeries.ofPowerSeries_apply_coeff]
  · intro p hp hnot_mem
    have hp_sum : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1_pos : 1 ≤ p.1 := by
      by_contra h0
      have hp10 : p.1 = 0 := by omega
      exact hnot_mem (Finset.mem_insert.mpr (Or.inl (Prod.ext hp10 (by dsimp only [pair0]; omega))))
    have hp2_pos : 1 ≤ p.2 := by
      by_contra h0
      have hp20 : p.2 = 0 := by omega
      exact hnot_mem (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (Prod.ext (by dsimp only [pairN]; omega) hp20))))
    have hnot_both : ¬(k ∣ (p.1 : ℤ) ∧ k ∣ (p.2 : ℤ)) := by
      rintro ⟨h1, h2⟩
      exact hN_nd (by rw [← hp_sum, Nat.cast_add]; exact dvd_add h1 h2)
    by_cases h1 : k ∣ (p.1 : ℤ)
    · have h2 : ¬(k ∣ (p.2 : ℤ)) := fun h2 => hnot_both ⟨h1, h2⟩
      have hc2 := hB (p.2 : ℤ) (by omega) h2
      rw [HahnSeries.ofPowerSeries_apply_coeff] at hc2
      rw [hc2, mul_zero]
    · have hc1 := hA (p.1 : ℤ) (by omega) h1
      rw [HahnSeries.ofPowerSeries_apply_coeff] at hc1
      rw [hc1, zero_mul]

/-- Linearized reciprocal / inverse-cube coefficient at a minimal non-divisible index `N ≥ 1`:
if `(1 + δ) * (1 + ρ)^2 = 1` with `1 ≤ δ.orderTop`, `1 ≤ ρ.orderTop`, and `δ` vanishes at all
`j < N` with `¬(k ∣ j)`, then `ρ.coeff N = -(1/2) * δ.coeff N` and
`((1 + ρ)^3).coeff N = -(3/2) * δ.coeff N` (`0 sorry`). -/
lemma coeff_inv_sqrt_at_not_dvd {κ : Type*} [Field κ] [CharZero κ]
    {δ ρ : LaurentSeries κ} {k : ℤ} {N : ℕ} (hN : 1 ≤ N) (hN_nd : ¬(k ∣ (N : ℤ)))
    (hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δ.orderTop)
    (hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρ.orderTop)
    (hrel : (1 + δ) * (1 + ρ) ^ 2 = 1)
    (hδ : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → δ.coeff j = 0) :
    ρ.coeff (N : ℤ) = -(2 : κ)⁻¹ * δ.coeff (N : ℤ) ∧
    ((1 + ρ) ^ 3).coeff (N : ℤ) = -(3 : κ) * (2 : κ)⁻¹ * δ.coeff (N : ℤ) := by
  obtain ⟨hρ_below, _⟩ := coeff_inv_sqrt_eq_zero_of_not_dvd_below hδ1 hρ1 hrel hδ
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
  have h2_nn : ((0 : ℤ) : WithTop ℤ) ≤ (2 : LaurentSeries κ).orderTop := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]; exact orderTop_C_nonneg 2
  have hδ_nn : ((0 : ℤ) : WithTop ℤ) ≤ δ.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hδ1
  have hρ_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρ.orderTop :=
    (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρ1
  have h1_c0 : (1 : LaurentSeries κ).coeff 0 = 1 := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  have h2_c0 : (2 : LaurentSeries κ).coeff 0 = 2 := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
        HahnSeries.coeff_single_same]
  have h1_cN : (1 : LaurentSeries κ).coeff (N : ℤ) = 0 := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne (by omega)]
  have h2_cN : (2 : LaurentSeries κ).coeff (N : ℤ) = 0 := by
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne (by omega)]
  have hδ_c0 : δ.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hδ1)
  have hρ_c0 : ρ.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρ1)
  have h1_below : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → (1 : LaurentSeries κ).coeff j = 0 := by
    intro j _ hnd
    have hj_ne : j ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero k)
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne hj_ne]
  have h2_below : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → (2 : LaurentSeries κ).coeff j = 0 := by
    intro j _ hnd
    have hj_ne : j ≠ 0 := fun h0 => hnd (by rw [h0]; exact dvd_zero k)
    rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
        HahnSeries.coeff_single_of_ne hj_ne]
  have h1p_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρ).orderTop := orderTop_add_ge h1_nn hρ_nn
  have h1p_below : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → (1 + ρ).coeff j = 0 := fun j hj hnd => by
    rw [HahnSeries.coeff_add, h1_below j hj hnd, hρ_below j hj hnd, add_zero]
  have h1p2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρ) ^ 2).orderTop := by
    rw [sq]; exact orderTop_mul_ge h1p_nn h1p_nn
  have h1p2_below : ∀ j : ℤ, j < (N : ℤ) → ¬(k ∣ j) → ((1 + ρ) ^ 2).coeff j = 0 := by
    rw [sq]; exact coeff_mul_eq_zero_of_not_dvd_below h1p_nn h1p_nn h1p_below h1p_below
  have h1p_c0 : (1 + ρ).coeff 0 = 1 := by rw [HahnSeries.coeff_add, h1_c0, hρ_c0, add_zero]
  have h1p_cN : (1 + ρ).coeff (N : ℤ) = ρ.coeff (N : ℤ) := by
    rw [HahnSeries.coeff_add, h1_cN, zero_add]
  have h1p2_c0 : ((1 + ρ) ^ 2).coeff 0 = 1 := by
    have hcm := coeff_mul_at_sum_orderTop h1p_nn h1p_nn
    rw [← sq, add_zero, h1p_c0, mul_one] at hcm; exact hcm
  have h1p2_cN : ((1 + ρ) ^ 2).coeff (N : ℤ) = 2 * ρ.coeff (N : ℤ) := by
    rw [sq, coeff_mul_holo_at_not_dvd hN hN_nd h1p_nn h1p_nn h1p_below h1p_below,
        h1p_c0, h1p_cN]; ring
  have hprod : (2 + ρ) * ρ = (-δ) * (1 + ρ) ^ 2 := by linear_combination hrel
  have hlhs : ((2 + ρ) * ρ).coeff (N : ℤ) = 2 * ρ.coeff (N : ℤ) := by
    rw [coeff_mul_holo_at_not_dvd hN hN_nd (orderTop_add_ge h2_nn hρ_nn) hρ_nn
          (fun j hj hnd => by rw [HahnSeries.coeff_add, h2_below j hj hnd, hρ_below j hj hnd, add_zero])
          hρ_below,
        HahnSeries.coeff_add, h2_c0, hρ_c0, add_zero, mul_zero, add_zero]
  have hrhs : ((-δ) * (1 + ρ) ^ 2).coeff (N : ℤ) = -δ.coeff (N : ℤ) := by
    rw [coeff_mul_holo_at_not_dvd hN hN_nd (by rw [orderTop_neg_eq]; exact hδ_nn) h1p2_nn
          (fun j hj hnd => by rw [HahnSeries.coeff_neg, hδ j hj hnd, neg_zero])
          h1p2_below,
        HahnSeries.coeff_neg, hδ_c0, neg_zero, zero_mul, zero_add,
        HahnSeries.coeff_neg, h1p2_c0, mul_one]
  have hρ_eq : ρ.coeff (N : ℤ) = -(2 : κ)⁻¹ * δ.coeff (N : ℤ) := by
    have hc := congrArg (fun s : LaurentSeries κ => s.coeff (N : ℤ)) hprod
    rw [hlhs, hrhs] at hc
    apply mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0)
    calc (2 : κ) * ρ.coeff (N : ℤ) = -δ.coeff (N : ℤ) := hc
      _ = (2 : κ) * (-(2 : κ)⁻¹ * δ.coeff (N : ℤ)) := by ring
  refine ⟨hρ_eq, ?_⟩
  rw [show (1 + ρ) ^ 3 = (1 + ρ) ^ 2 * (1 + ρ) by ring,
      coeff_mul_holo_at_not_dvd hN hN_nd h1p2_nn h1p_nn h1p2_below h1p_below,
      h1p2_c0, h1p_cN, h1p2_cN, h1p_c0, hρ_eq]
  ring

lemma orderTop_neg_mul_eq {κ : Type*} [Field κ] (a b : LaurentSeries κ) :
    (-a * b).orderTop = (a * b).orderTop := by
  rw [neg_mul, orderTop_neg_eq]

lemma coeff_neg_mul {κ : Type*} [Field κ] (a b : LaurentSeries κ) (n : ℤ) :
    (-a * b).coeff n = -(a * b).coeff n := by
  rw [neg_mul, HahnSeries.coeff_neg]

namespace FiniteInertialLaurentModel

section NormalizedDtHelpers

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Under `M.IsNormalizedTime`, `M.Dt (M.Dt f)` shifts `orderTop` by `-2 * M.m_t` with diagonal
monomial multiplier `((M.m_t : κ)⁻¹)^2 * p * (p - M.m_t)` (`0 sorry`). -/
lemma IsNormalizedTime.orderTop_Dt_sq_and_coeff {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ} {p : ℤ}
    (hp : ((p : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    (((p - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop) ∧
    (M.Dt (M.Dt f)).coeff (p - 2 * M.m_t) =
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((p : ℤ) : κ) * (((p - M.m_t : ℤ) : κ))) * f.coeff p := by
  refine ⟨?_, ?_⟩
  · rw [le_orderTop_iff_coeff_eq_zero]
    intro n hn
    rw [hnorm.coeff_Dt_sq f n,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : n + 2 * M.m_t < p)).trans_le hp),
        mul_zero]
  · rw [hnorm.coeff_Dt_sq f (p - 2 * M.m_t),
        show (p - 2 * M.m_t + 2 * M.m_t : ℤ) = p by omega,
        show (p - 2 * M.m_t + M.m_t : ℤ) = p - M.m_t by omega]

/-- Under `M.IsNormalizedTime`, any nonzero `f` with `f.order ≠ 0` and `f.order ≠ M.m_t` has
`(M.Dt (M.Dt f)).order = f.order - 2 * M.m_t` (`0 sorry`). -/
lemma IsNormalizedTime.order_Dt_sq_of_ne_m_t {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ}
    (hf : f ≠ 0) (hne0 : f.order ≠ 0) (hne_mt : f.order ≠ M.m_t) :
    M.Dt (M.Dt f) ≠ 0 ∧
    (M.Dt (M.Dt f)).order = f.order - 2 * M.m_t ∧
    (M.Dt (M.Dt f)).coeff (f.order - 2 * M.m_t) =
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((f.order : ℤ) : κ) * (((f.order - M.m_t : ℤ) : κ))) *
        f.coeff f.order ∧
    (M.Dt (M.Dt f)).coeff (f.order - 2 * M.m_t) ≠ 0 := by
  have hmt_pos : 1 ≤ M.m_t := M.m_t_ge_one
  have hf_ge : ((f.order : ℤ) : WithTop ℤ) ≤ f.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf]
  obtain ⟨hge, hc⟩ := hnorm.orderTop_Dt_sq_and_coeff hf_ge
  have hc_ne : (M.Dt (M.Dt f)).coeff (f.order - 2 * M.m_t) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
          (Int.cast_ne_zero.mpr hne0))
        (Int.cast_ne_zero.mpr (by omega)))
      (HahnSeries.coeff_order_eq_zero.not.mpr hf)
  obtain ⟨hDt_ne, hDt_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc_ne⟩
  exact ⟨hDt_ne, hDt_ord, hc, hc_ne⟩

/-- Under `M.IsNormalizedTime`, any holomorphic `f` (`0 ≤ f.orderTop`) satisfies
`1 - 2 * M.m_t ≤ (M.Dt (M.Dt f)).orderTop` (`p = 0` is killed by `(0 : κ)`, `0 sorry`). -/
lemma IsNormalizedTime.orderTop_Dt_sq_of_holo {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ}
    (hf : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    ((1 - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop := by
  obtain ⟨h0, hc0⟩ := hnorm.orderTop_Dt_sq_and_coeff hf
  rw [zero_sub] at h0 hc0
  rw [show (1 - 2 * M.m_t : ℤ) = -(2 * M.m_t) + 1 by omega]
  refine succ_le_orderTop_of_coeff_eq_zero h0 ?_
  rw [hc0]; simp

/-- Under `M.IsNormalizedTime`, if `M.m_t ≤ f.orderTop`, then
`1 - M.m_t ≤ (M.Dt (M.Dt f)).orderTop` (`p = M.m_t` is killed by `(p - M.m_t : κ)`, `0 sorry`). -/
lemma IsNormalizedTime.orderTop_Dt_sq_of_ge_m_t' {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ}
    (hf : ((M.m_t : ℤ) : WithTop ℤ) ≤ f.orderTop) :
    ((1 - M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop := by
  obtain ⟨h0, hc0⟩ := hnorm.orderTop_Dt_sq_and_coeff hf
  have hidx : M.m_t - 2 * M.m_t = -M.m_t := by omega
  rw [hidx] at h0 hc0
  have h1 : (1 - M.m_t : ℤ) = -M.m_t + 1 := by omega
  rw [h1]
  refine succ_le_orderTop_of_coeff_eq_zero h0 ?_
  rw [hc0, sub_self, Int.cast_zero, mul_zero, zero_mul]

/-- Inverse `Dt²` order extraction under `M.IsNormalizedTime`: if `0 ≤ f.orderTop`,
`f.coeff 0 = 0`, `E ≤ (M.Dt (M.Dt f)).orderTop`, and `(M.Dt (M.Dt f)).coeff E ≠ 0`, then
`h := E + 2 * M.m_t` satisfies `1 ≤ h`, `h ≠ M.m_t`, `f.coeff h ≠ 0`, and `min M.m_t h ≤ f.orderTop`
(so if `h < M.m_t`, `f ≠ 0 ∧ f.order = h`!). -/
lemma IsNormalizedTime.orderTop_of_Dt_sq_order {M : FiniteInertialLaurentModel κ}
    (hnorm : M.IsNormalizedTime) {f : LaurentSeries κ} {E : ℤ}
    (hf0 : ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hc0 : f.coeff 0 = 0)
    (hE_ge : ((E : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt f)).orderTop)
    (hE_ne : (M.Dt (M.Dt f)).coeff E ≠ 0) :
    1 ≤ E + 2 * M.m_t ∧
    E + 2 * M.m_t ≠ M.m_t ∧
    f.coeff (E + 2 * M.m_t) ≠ 0 ∧
    (((min M.m_t (E + 2 * M.m_t) : ℤ) : WithTop ℤ) ≤ f.orderTop) := by
  have hmt_pos : 1 ≤ M.m_t := M.m_t_ge_one
  have h1_le : 1 - 2 * M.m_t ≤ E := by
    by_contra hlt
    exact hE_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : E < 1 - 2 * M.m_t)).trans_le
        (hnorm.orderTop_Dt_sq_of_holo hf0)))
  have hE_eq := hnorm.coeff_Dt_sq f E
  have hne_mt : E + 2 * M.m_t ≠ M.m_t := fun heq => by
    have hsub : E + M.m_t = 0 := by omega
    rw [hsub, Int.cast_zero, mul_zero, zero_mul] at hE_eq
    exact hE_ne hE_eq
  have hfh_ne : f.coeff (E + 2 * M.m_t) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hE_eq
    exact hE_ne hE_eq
  refine ⟨by omega, hne_mt, hfh_ne, ?_⟩
  rw [le_orderTop_iff_coeff_eq_zero]
  intro j hj
  by_cases hj_neg : j < 0
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj_neg).trans_le hf0)
  · by_cases hj0 : j = 0
    · rwa [hj0]
    · have hj_lt_mt : j < M.m_t := lt_of_lt_of_le hj (min_le_left _ _)
      have hj_lt_h : j < E + 2 * M.m_t := lt_of_lt_of_le hj (min_le_right _ _)
      have hDt_j0 : (M.Dt (M.Dt f)).coeff (j - 2 * M.m_t) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : j - 2 * M.m_t < E)).trans_le hE_ge)
      rw [hnorm.coeff_Dt_sq f (j - 2 * M.m_t),
          show (j - 2 * M.m_t + 2 * M.m_t : ℤ) = j by omega,
          show (j - 2 * M.m_t + M.m_t : ℤ) = j - M.m_t by omega] at hDt_j0
      exact (mul_eq_zero.mp hDt_j0).resolve_left
        (mul_ne_zero
          (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
            (Int.cast_ne_zero.mpr hj0))
          (Int.cast_ne_zero.mpr (by omega)))

end NormalizedDtHelpers

/-! ## 2. Exclusion of `5` Vanishing Distances (`saari_equal_mass.tex:4021–4102`, `0 sorry`) -/

section FiveZeros

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

set_option maxHeartbeats 800000 in
/-- Core subcase IIb exclusion for `5` zeros: `s 0 = s 1 = s_max`, `s 2, s 3, s 4 < s_max`,
`s 5 = 0`, `M.IsNormalizedTime`, `uP(0) = uM(0) = 0`, `vP(0) ≠ 0`, `vM(0) = 0`, `wP(0) = 0`,
`wM(0) ≠ 0` (`saari_equal_mass.tex:4056–4100`, `0 sorry`). -/
private lemma no_canonical_five_zeros_subcase_IIb (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hz2 : 1 ≤ (M.d 2).order)
    (hz3 : 1 ≤ (M.d 3).order) (hz4 : 1 ≤ (M.d 4).order) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0) (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0) (_hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (hwP0 : (M.qP 3 - M.qP 0).coeff 0 = 0) (hwM0 : (M.qM 3 - M.qM 0).coeff 0 ≠ 0)
    (hs01 : (M.d 0).order = (M.d 1).order)
    (hs2_lt : (M.d 2).order < (M.d 0).order)
    (hs3_lt : (M.d 3).order < (M.d 0).order)
    (hs4_lt : (M.d 4).order < (M.d 0).order) : False := by
  let s := (M.d 0).order
  let s2 := (M.d 2).order
  let s3 := (M.d 3).order
  let s4 := (M.d 4).order
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let wP := M.qP 3 - M.qP 0; let wM := M.qM 3 - M.qM 0
  let B : κ := vP.coeff 0
  let Dw : κ := wM.coeff 0
  have hB_ne : B ≠ 0 := hvP0
  have hDw_ne : Dw ≠ 0 := hwM0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 0)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 0)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 0)
  -- Unpack Newton equations once at the top:
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      M.Dt (M.Dt (q 1 - q 0)) =
        -2 * (M.r 0) ^ 3 * (q 1 - q 0) + (M.r 3) ^ 3 * (q 2 - q 1) - (M.r 1) ^ 3 * (q 2 - q 0) +
          (M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0) ∧
      M.Dt (M.Dt (q 2 - q 0)) =
        -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 3) ^ 3 * (q 2 - q 1) -
          (M.r 2) ^ 3 * (q 3 - q 0) + (M.r 5) ^ 3 * (q 3 - q 2) ∧
      M.Dt (M.Dt (q 3 - q 0)) =
        -(M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) - 2 * (M.r 2) ^ 3 * (q 3 - q 0) -
          (M.r 4) ^ 3 * (q 3 - q 1) + (M.r 5) ^ 3 * (q 2 - q 3) := by
    intro q hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2; have h3 := hN 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_30, edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_31, edgeOfPair_23,
      edgeOfPair_32] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    exact ⟨by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
           by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring,
           by rw [M.Dt_sub, M.Dt_sub, h3, h0]; ring⟩
  obtain ⟨hNP_u, _, hNP_w⟩ := hNewt M.qP M.hNewton_plus
  obtain ⟨hNM_u, hNM_v, _⟩ := hNewt M.qM M.hNewton_minus
  -- Orders of `uP, uM, vM, vM - uM, wP, wP - uP`:
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hw_prod : wP * wM = M.ZL 2 := (M.ZL_eq_qP_sub_mul_qM_sub 2).symm
  have hv3_prod : (vP - uP) * (vM - uM) = M.ZL 3 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 3]
    dsimp only [sqDistPair, Matrix.cons_val, uP, uM, vP, vM]; ring
  have hw4_prod : (wP - uP) * (wM - uM) = M.ZL 4 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 4]
    dsimp only [sqDistPair, Matrix.cons_val, uP, uM, wP, wM]; ring
  have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hB_ne⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hDw_ne⟩
  have hvuP_c0 : (vP - uP).coeff 0 = B := by rw [HahnSeries.coeff_sub, huP0, sub_zero]
  have hwuM_c0 : (wM - uM).coeff 0 = Dw := by rw [HahnSeries.coeff_sub, huM0, sub_zero]
  obtain ⟨hvuP_ne, hvuP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨orderTop_sub_ge hvP_nn huP_nn, by rw [hvuP_c0]; exact hB_ne⟩
  obtain ⟨hwuM_ne, hwuM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨orderTop_sub_ge hwM_nn huM_nn, by rw [hwuM_c0]; exact hDw_ne⟩
  let a := uP.order
  let b := uM.order
  have ha_pos : 1 ≤ a := by
    have hge := succ_le_orderTop_of_coeff_eq_zero huP_nn huP0
    dsimp only [a]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at hge
  have hb_pos : 1 ≤ b := by
    have hge := succ_le_orderTop_of_coeff_eq_zero huM_nn huM0
    dsimp only [b]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at hge
  have hab_2s : a + b = 2 * s := by
    have ho := congrArg HahnSeries.orderTop hu_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0),
        (M.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at ho
    exact ho
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨hvM_ge, hvM_c⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hvuM_ge, hvuM_c⟩ := orderTop_and_coeff_of_mul_eq hvuP_ne hvuP_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, hwP_c⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 2)
    (by rw [mul_comm]; exact hw_prod)
  obtain ⟨hwuP_ge, hwuP_c⟩ := orderTop_and_coeff_of_mul_eq hwuM_ne hwuM_ord0 (hZ_ge 4)
    (by rw [mul_comm]; exact hw4_prod)
  rw [sub_zero, ← hs01] at hvM_ge hvM_c
  rw [sub_zero] at hvuM_ge hvuM_c hwP_ge hwP_c hwuP_ge hwuP_c
  let κe : Fin 6 → κ := fun e => (M.r e).coeff (-(M.d e).order)
  have hκe_ne : ∀ e : Fin 6, κe e ≠ 0 := fun e => by
    dsimp only [κe]; rw [← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have hvM_ne_c : vM.coeff (2 * s) ≠ 0 := by
    rw [hvM_c, hs01, (M.order_ZL_and_coeff 1).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 1))) (inv_ne_zero hB_ne)
  have hvuM_ne_c : (vM - uM).coeff (2 * s3) ≠ 0 := by
    rw [hvuM_c, (M.order_ZL_and_coeff 3).2, hvuP_c0]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 3))) (inv_ne_zero hB_ne)
  have hwP_ne_c : wP.coeff (2 * s2) ≠ 0 := by
    rw [hwP_c, (M.order_ZL_and_coeff 2).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 2))) (inv_ne_zero hDw_ne)
  have hwuP_ne_c : (wP - uP).coeff (2 * s4) ≠ 0 := by
    rw [hwuP_c, (M.order_ZL_and_coeff 4).2, hwuM_c0]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 4))) (inv_ne_zero hDw_ne)
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hvM_ne_c⟩
  obtain ⟨hvuM_ne, hvuM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvuM_ge, hvuM_ne_c⟩
  obtain ⟨hwP_ne, hwP_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwP_ge, hwP_ne_c⟩
  -- Since `uM = vM - (vM - uM)` and `2 * s3 < 2 * s`, `b = 2 * s3`:
  have hb_eq_2s3 : b = 2 * s3 := by
    have huM_rew : uM = -(vM - uM) + vM := by ring
    have hge : ((2 * s3 : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
      rw [huM_rew, show (-(vM - uM) + vM) = vM - (vM - uM) by ring]
      exact orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by omega : 2 * s3 ≤ 2 * s)).trans hvM_ge) hvuM_ge
    have hc : uM.coeff (2 * s3) ≠ 0 := by
      rw [huM_rew, HahnSeries.coeff_add, HahnSeries.coeff_neg,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : 2 * s3 < 2 * s)).trans_le hvM_ge),
          add_zero]
      exact neg_ne_zero.mpr hvuM_ne_c
    exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2
  -- Potential cancellation at `-s`: `κe 0 + κe 1 = 0`:
  have hκ1_eq : κe 1 = -κe 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ (e : Fin 6), (M.d e).order < s → (M.r e).coeff (-s) = 0 := fun e hlt => by
      have hge : ((1 - s : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, WithTop.coe_le_coe]; omega
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -s < 1 - s)).trans_le hge)
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 2 hs2_lt, ho 3 hs3_lt, ho 4 hs4_lt,
      ho 5 (by rw [hn5]; omega), add_zero, hrhs] at hc
    have h1c : (M.r 1).coeff (-s) = κe 1 := by dsimp only [κe]; rw [← hs01]
    rw [h1c] at hc
    change κe 0 + κe 1 = 0 at hc
    linear_combination hc
  have hr_pow3 : ∀ e : Fin 6,
      (((-3 * (M.d e).order : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * (M.d e).order) = (κe e) ^ 3 := by
    intro e
    let se := (M.d e).order
    have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * se) = (κe e) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * se : ℤ) = -2 * se + -se by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
      rw [hcm]; dsimp only [κe, se]; ring
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  have huP_ge : ((a : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
    dsimp only [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
  have huM_ge : ((b : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
    dsimp only [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
  -- 1. `Dt^2 uP` has dominant term `-r_1^3 * vP` at `-3 * s` with coeff `(κe 0)^3 * B`:
  have hDt_uP : (((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop) ∧
      (M.Dt (M.Dt uP)).coeff (-3 * s) = (κe 0) ^ 3 * B := by
    have hrem : ((1 - 3 * s : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
          (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) - (M.r 2) ^ 3 * wP).orderTop := by
      refine orderTop_sub_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) ?_
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ (0 + -3 * s) + a)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge (hr_pow3 3).1 (orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)))
      · rw [show M.qP 3 - M.qP 1 = wP - uP by dsimp only [wP, uP]; ring]
        exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ -3 * s4 + 2 * s4)).trans
          (orderTop_mul_ge (hr_pow3 4).1 hwuP_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ -3 * s2 + 2 * s2)).trans
          (orderTop_mul_ge (hr_pow3 2).1 hwP_ge)
    have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
      have h := (hr_pow3 1).1; rwa [← hs01] at h
    have hr1_c : ((M.r 1) ^ 3).coeff (-3 * s) = -(κe 0) ^ 3 := by
      have h := (hr_pow3 1).2; rw [← hs01, hκ1_eq] at h; rw [h]; ring
    have hdom_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * vP).orderTop := by
      rw [orderTop_neg_mul_eq, show (-3 * s : ℤ) = -3 * s + 0 by omega]
      exact orderTop_mul_ge hr1_ge hvP_nn
    have hdom_c : (-(M.r 1) ^ 3 * vP).coeff (-3 * s) = (κe 0) ^ 3 * B := by
      have hcm := coeff_mul_at_sum_orderTop hr1_ge hvP_nn
      rw [add_zero, hr1_c] at hcm
      rw [coeff_neg_mul, hcm]; dsimp only [B]; ring
    have hrew : M.Dt (M.Dt uP) = -(M.r 1) ^ 3 * vP +
        (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
          (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) - (M.r 2) ^ 3 * wP) := by
      dsimp only [uP, vP, wP] at hNP_u ⊢; rw [hNP_u]; ring
    have hDt_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega : -3 * s ≤ 1 - 3 * s)).trans hrem)
    refine ⟨hDt_ge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * s < 1 - 3 * s)).trans_le hrem), add_zero]
  have hdom_uP_ne : (M.Dt (M.Dt uP)).coeff (-3 * s) ≠ 0 := by
    rw [hDt_uP.2]; exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 0)) hB_ne
  obtain ⟨_, h3s_ne_mt, huP_ch_ne, huP_min_ge⟩ :=
    hnorm.orderTop_of_Dt_sq_order huP_nn huP0 hDt_uP.1 hdom_uP_ne
  have ha_ge_min : min M.m_t (-3 * s + 2 * M.m_t) ≤ a := by
    dsimp only [a]
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at huP_min_ge
  -- Could `-3 * s + 2 * M.m_t > M.m_t`? Then `a ≥ M.m_t > 3 * s > 2 * s = a + b`, impossible!
  have ha_eq : a = 2 * M.m_t - 3 * s := by
    have hlt_mt : -3 * s + 2 * M.m_t < M.m_t := by
      by_contra hge
      have hgt : M.m_t < -3 * s + 2 * M.m_t := by omega
      have ha_mt : M.m_t ≤ a := by rw [min_eq_left hgt.le] at ha_ge_min; exact ha_ge_min
      omega
    rw [min_eq_right hlt_mt.le] at huP_min_ge
    have hord := (order_eq_iff_orderTop_and_coeff.mpr ⟨huP_min_ge, huP_ch_ne⟩).2
    dsimp only [a]; omega
  -- Leading `Dt^2 uP` balance at `a - 2 * M.m_t = -3 * s`:
  let A_u : κ := uP.coeff a
  let C_u : κ := uM.coeff b
  let E_v : κ := vM.coeff (2 * s)
  have huP_bal :
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ))) * A_u =
        (κe 0) ^ 3 * B := by
    have hc := (hnorm.orderTop_Dt_sq_and_coeff huP_ge).2
    rw [show a - 2 * M.m_t = -3 * s by omega, hDt_uP.2] at hc
    exact hc.symm
  -- Products `A_u * C_u * (κe 0)^2 = 1` and `B * E_v * (κe 0)^2 = 1`:
  have hprod_0 : A_u * C_u * (κe 0) ^ 2 = 1 := by
    have hcm := coeff_mul_at_sum_orderTop huP_ge huM_ge
    rw [hu_prod, hab_2s, (M.order_ZL_and_coeff 0).2] at hcm
    change ((κe 0)⁻¹) ^ 2 = A_u * C_u at hcm
    rw [← hcm, ← mul_pow, inv_mul_cancel₀ (hκe_ne 0), one_pow]
  have hprod_1 : B * E_v * (κe 0) ^ 2 = 1 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    change (vP * vM).coeff (0 + 2 * s) = B * E_v at hcm
    dsimp only [s] at hcm
    rw [hv_prod, zero_add, hs01, (M.order_ZL_and_coeff 1).2] at hcm
    change ((κe 1)⁻¹) ^ 2 = B * E_v at hcm
    rw [hκ1_eq, ← neg_one_mul (κe 0), mul_inv, show (-1 : κ)⁻¹ = -1 by norm_num, neg_one_mul] at hcm
    have hcm' : ((κe 0)⁻¹) ^ 2 = B * E_v := by rw [← hcm]; ring
    rw [← hcm', ← mul_pow, inv_mul_cancel₀ (hκe_ne 0), one_pow]
  -- Helper: whenever `-3 * s2 > 2 * s - 2 * M.m_t` (`-3 * s + b = 2 * s - 2 * M.m_t`),
  -- `-r_0^3 * uM` uniquely dominates `Dt^2 vM` at `2 * s - 2 * M.m_t`!
  have hidx_vM : -3 * s + b = 2 * s - 2 * M.m_t := by omega
  have hvM_dom_of_s2 : -3 * s2 > 2 * s - 2 * M.m_t →
      ((2 * s - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop ∧
      (M.Dt (M.Dt vM)).coeff (2 * s - 2 * M.m_t) = -(κe 0) ^ 3 * C_u := by
    intro hs2_gt
    have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
      have h := (hr_pow3 1).1; rwa [← hs01] at h
    have hr5_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
      have h := (hr_pow3 5).1; rwa [hn5, mul_zero] at h
    have hrem : ((2 * s - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
          (M.r 2) ^ 3 * wM + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)).orderTop := by
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : 2 * s - 2 * M.m_t + 1 ≤ (0 + -3 * s) + 2 * s)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvM_ge)
      · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
        exact (WithTop.coe_le_coe.mpr (by omega : 2 * s - 2 * M.m_t + 1 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : 2 * s - 2 * M.m_t + 1 ≤ -3 * s2 + 0)).trans
          (orderTop_mul_ge (hr_pow3 2).1 hwM_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : 2 * s - 2 * M.m_t + 1 ≤ 0 + 0)).trans
          (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
    have hdom_ge : ((2 * s - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (-(M.r 0) ^ 3 * uM).orderTop := by
      rw [← hidx_vM, orderTop_neg_mul_eq]
      exact orderTop_mul_ge (hr_pow3 0).1 huM_ge
    have hdom_c : (-(M.r 0) ^ 3 * uM).coeff (2 * s - 2 * M.m_t) = -(κe 0) ^ 3 * C_u := by
      rw [← hidx_vM, coeff_neg_mul]
      have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huM_ge
      rw [(hr_pow3 0).2] at hcm; rw [hcm]; dsimp only [C_u]; ring
    have hrew : M.Dt (M.Dt vM) = -(M.r 0) ^ 3 * uM +
        (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
          (M.r 2) ^ 3 * wM + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
      dsimp only [uM, vM, wM] at hNM_v ⊢; rw [hNM_v]; ring
    have hDt_ge : ((2 * s - 2 * M.m_t : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hDt_ge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
  -- Also whenever `-3 * s2 > 2 * s - 2 * M.m_t`, balancing `huP_bal` with `Dt^2 vM` gives
  -- `(11 * s - 4 * M.m_t)^2 = 17 * s^2`, hence `False` by `no_square_eq_17_mul_sq`!
  have hkill_of_s2_gt : -3 * s2 > 2 * s - 2 * M.m_t → False := fun hs2_gt => by
    obtain ⟨_, hvM_rhs_c⟩ := hvM_dom_of_s2 hs2_gt
    have hvM_bal := (hnorm.orderTop_Dt_sq_and_coeff hvM_ge).2
    change (M.Dt (M.Dt vM)).coeff (2 * s - 2 * M.m_t) =
      ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * s : ℤ) : κ) * (((2 * s - M.m_t : ℤ) : κ))) * E_v at hvM_bal
    rw [hvM_rhs_c] at hvM_bal
    have hmt_ne : ((M.m_t : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by have := M.m_t_ge_one; omega)
    have hquad_κ :
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2) *
          (((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ)) +
            (((2 * s : ℤ) : κ) * (((2 * s - M.m_t : ℤ) : κ)))) = 0 := by
      linear_combination
        (C_u * (κe 0) ^ 2) * huP_bal - (B * (κe 0) ^ 2) * hvM_bal -
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((a : ℤ) : κ) * (((a - M.m_t : ℤ) : κ))) * hprod_0 -
        ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * s : ℤ) : κ) * (((2 * s - M.m_t : ℤ) : κ))) * hprod_1
    have hquad_Z_κ :
        (((a * (a - M.m_t) + 2 * s * (2 * s - M.m_t) : ℤ) : κ)) = 0 := by
      have h0 := (mul_eq_zero.mp hquad_κ).resolve_left (pow_ne_zero 2 (inv_ne_zero hmt_ne))
      push_cast at h0 ⊢; exact h0
    have hquad_Z : a * (a - M.m_t) + 2 * s * (2 * s - M.m_t) = 0 :=
      Int.cast_eq_zero.mp hquad_Z_κ
    rw [ha_eq] at hquad_Z
    have h17 : (11 * s - 4 * M.m_t) ^ 2 = 17 * s ^ 2 := by
      have hdiff : (11 * s - 4 * M.m_t) ^ 2 - 17 * s ^ 2 =
          8 * ((2 * M.m_t - 3 * s) * (2 * M.m_t - 3 * s - M.m_t) + 2 * s * (2 * s - M.m_t)) := by
        ring
      omega
    have hs0 := no_square_eq_17_mul_sq (11 * s - 4 * M.m_t) s h17
    omega
  -- Now split on `b = M.m_t` vs `b ≠ M.m_t`:
  by_cases hb_mt : b = M.m_t
  · -- Branch 1 (`b = M.m_t`, `3 * M.m_t = 5 * s`):
    have h5s_3mt : 5 * s = 3 * M.m_t := by omega
    rcases lt_trichotomy (-3 * s2) (2 * s - 2 * M.m_t) with hlt | heq | hgt
    · -- `-3 * s2 < 2 * s - 2 * M.m_t`: `-r_2^3 * wM` uniquely dominates `Dt^2 vM` at `-3 * s2 < 2 * s - 2 * M.m_t`, contradicting `2 * s - 2 * M.m_t ≤ (Dt^2 vM).orderTop`!
      have hlhs_ge := (hnorm.orderTop_Dt_sq_and_coeff hvM_ge).1
      have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
        have h := (hr_pow3 1).1; rwa [← hs01] at h
      have hr5_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
        have h := (hr_pow3 5).1; rwa [hn5, mul_zero] at h
      have hrem : ((-3 * s2 + 1 : ℤ) : WithTop ℤ) ≤
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
        · rw [orderTop_neg_mul_eq]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ -3 * s + b)).trans
            (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
        · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ (0 + -3 * s) + 2 * s)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvM_ge)
        · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ -3 * s3 + 2 * s3)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
        · exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ 0 + 0)).trans
            (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
      have hdom_c : (-(M.r 2) ^ 3 * wM).coeff (-3 * s2) = -(κe 2) ^ 3 * Dw := by
        rw [coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 2).1 hwM_nn
        rw [add_zero, (hr_pow3 2).2] at hcm; rw [hcm]; dsimp only [Dw]; ring
      have hrew : M.Dt (M.Dt vM) = -(M.r 2) ^ 3 * wM +
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
        dsimp only [uM, vM, wM] at hNM_v ⊢; rw [hNM_v]; ring
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr hlt).trans_le hlhs_ge)
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero] at hc0
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 2))) hDw_ne hc0
    · -- `-3 * s2 = 2 * s - 2 * M.m_t`: look at `Dt^2 wP` where `-r_1^3 * vP` uniquely dominates at `-3 * s`!
      have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
        have h := (hr_pow3 1).1; rwa [← hs01] at h
      have hr1_c : ((M.r 1) ^ 3).coeff (-3 * s) = -(κe 0) ^ 3 := by
        have h := (hr_pow3 1).2; rw [← hs01, hκ1_eq] at h; rw [h]; ring
      have hr5_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
        have h := (hr_pow3 5).1; rwa [hn5, mul_zero] at h
      have hrem_w : ((1 - 3 * s : ℤ) : WithTop ℤ) ≤
          (-(M.r 0) ^ 3 * uP - 2 * (M.r 2) ^ 3 * wP - (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) +
            (M.r 5) ^ 3 * (M.qP 2 - M.qP 3)).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
        · rw [orderTop_neg_mul_eq]
          exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ -3 * s + a)).trans
            (orderTop_mul_ge (hr_pow3 0).1 huP_ge)
        · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
          exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ (0 + -3 * s2) + 2 * s2)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 2).1) hwP_ge)
        · rw [show M.qP 3 - M.qP 1 = wP - uP by dsimp only [wP, uP]; ring]
          exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ -3 * s4 + 2 * s4)).trans
            (orderTop_mul_ge (hr_pow3 4).1 hwuP_ge)
        · exact (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * s ≤ 0 + 0)).trans
            (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 3)))
      have hdom_w_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * vP).orderTop := by
        rw [orderTop_neg_mul_eq, show (-3 * s : ℤ) = -3 * s + 0 by omega]
        exact orderTop_mul_ge hr1_ge hvP_nn
      have hdom_w_c : (-(M.r 1) ^ 3 * vP).coeff (-3 * s) = (κe 0) ^ 3 * B := by
        have hcm := coeff_mul_at_sum_orderTop hr1_ge hvP_nn
        rw [add_zero, hr1_c] at hcm; rw [coeff_neg_mul, hcm]; dsimp only [B]; ring
      have hrew_w : M.Dt (M.Dt wP) = -(M.r 1) ^ 3 * vP +
          (-(M.r 0) ^ 3 * uP - 2 * (M.r 2) ^ 3 * wP - (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) +
            (M.r 5) ^ 3 * (M.qP 2 - M.qP 3)) := by
        dsimp only [uP, vP, wP] at hNP_w ⊢; rw [hNP_w]; ring
      have hw_rhs_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt wP)).orderTop := by
        rw [hrew_w]; exact orderTop_add_ge hdom_w_ge
          ((WithTop.coe_le_coe.mpr (by omega)).trans hrem_w)
      have hw_rhs_ne : (M.Dt (M.Dt wP)).coeff (-3 * s) ≠ 0 := by
        rw [hrew_w, HahnSeries.coeff_add, hdom_w_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem_w), add_zero]
        exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 0)) hB_ne
      obtain ⟨_, _, hw_ch_ne, hw_min_ge⟩ :=
        hnorm.orderTop_of_Dt_sq_order hwP_nn hwP0 hw_rhs_ge hw_rhs_ne
      rw [min_eq_right (by omega : -3 * s + 2 * M.m_t ≤ M.m_t)] at hw_min_ge
      have hw_ord_eq := (order_eq_iff_orderTop_and_coeff.mpr ⟨hw_min_ge, hw_ch_ne⟩).2
      rw [hwP_ord] at hw_ord_eq
      omega
    · exact hkill_of_s2_gt hgt
  · -- Branch 2 (`b ≠ M.m_t`):
    obtain ⟨_, hDt_uM_ord, _, hDt_uM_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t huM_ne (by omega) hb_mt
    -- In `Dt^2 uM`, `-2 * r_0^3 * uM` (`-3*s + b`), `r_3^3 * (vM - uM)` (`-s3`), `-r_1^3 * vM` (`-s`)
    -- all have order `> b - 2 * M.m_t`, so `min (-3 * s2) (-3 * s4) ≤ b - 2 * M.m_t`!
    let sq_max := max s2 s4
    have hrem_uM : ((b - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM).orderTop := by
      have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
        have h := (hr_pow3 1).1; rwa [← hs01] at h
      refine orderTop_sub_ge (orderTop_add_ge ?_ ?_) ?_
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by omega : b - 2 * M.m_t + 1 ≤ (0 + -3 * s) + b)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huM_ge)
      · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
        exact (WithTop.coe_le_coe.mpr (by omega : b - 2 * M.m_t + 1 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : b - 2 * M.m_t + 1 ≤ -3 * s + 2 * s)).trans
          (orderTop_mul_ge hr1_ge hvM_ge)
    have h3sq_le : -3 * sq_max ≤ b - 2 * M.m_t := by
      by_contra hgt
      have hrhs_ge : ((b - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
        have h24 : ((b - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤
            ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) - (M.r 2) ^ 3 * wM).orderTop :=
          orderTop_sub_ge
            ((WithTop.coe_le_coe.mpr (by dsimp only [sq_max] at hgt; omega :
                b - 2 * M.m_t + 1 ≤ -3 * s4 + 0)).trans
              (orderTop_mul_ge (hr_pow3 4).1
                (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 1))))
            ((WithTop.coe_le_coe.mpr (by dsimp only [sq_max] at hgt; omega :
                b - 2 * M.m_t + 1 ≤ -3 * s2 + 0)).trans
              (orderTop_mul_ge (hr_pow3 2).1 hwM_nn))
        have hrew : M.Dt (M.Dt uM) =
            (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM) +
            ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) - (M.r 2) ^ 3 * wM) := by
          dsimp only [uM, vM, wM] at hNM_u ⊢; rw [hNM_u]; ring
        rw [hrew]; exact orderTop_add_ge hrem_uM h24
      exact hDt_uM_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrhs_ge))
    -- From `-3 * sq_max ≤ b - 2 * M.m_t`, deduce `2 * sq_max > a`, so `s2 ≠ s4` and `2 * min s2 s4 = a`!
    have h2sq_gt_a : a < 2 * sq_max := by omega
    have hs2_ne_s4 : s2 ≠ s4 := by
      intro heq
      have hmin_ge : ((2 * s2 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
        have hrew : uP = wP - (wP - uP) := by ring
        rw [hrew]
        exact orderTop_sub_ge hwP_ge
          ((WithTop.coe_le_coe.mpr (by dsimp only [s2, s4] at heq ⊢; omega)).trans hwuP_ge)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at hmin_ge
      change 2 * s2 ≤ a at hmin_ge
      have hsq : sq_max = s2 := by dsimp only [sq_max]; rw [heq, max_self]
      omega
    -- Could `s2 > s4`? Then `s2 = sq_max`, `-3 * s2 = b - 2 * M.m_t < 2 * s - 2 * M.m_t`,
    -- which forces `-r_2^3 * wM` to dominate `Dt^2 vM` at `-3 * s2 < 2 * s - 2 * M.m_t`!
    rcases lt_or_gt_of_ne hs2_ne_s4 with hs2_lt_s4 | hs4_lt_s2
    · -- `s2 < s4`: `uP = wP - (wP - uP)` has `a = 2 * s2`, so `-3 * s2 > 2 * s - 2 * M.m_t`!
      have ha_eq_2s2 : a = 2 * s2 := by
        have hrew : uP = wP - (wP - uP) := by ring
        have hge : ((2 * s2 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
          rw [hrew]
          exact orderTop_sub_ge hwP_ge
            ((WithTop.coe_le_coe.mpr (by omega : 2 * s2 ≤ 2 * s4)).trans hwuP_ge)
        have hc : uP.coeff (2 * s2) ≠ 0 := by
          rw [hrew, HahnSeries.coeff_sub,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega : 2 * s2 < 2 * s4)).trans_le hwuP_ge),
              sub_zero]
          exact hwP_ne_c
        exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2
      exact hkill_of_s2_gt (by omega)
    · -- `s4 < s2` (`sq_max = s2`):
      have hsq_eq : sq_max = s2 := max_eq_left hs4_lt_s2.le
      have h3s2_eq : -3 * s2 = b - 2 * M.m_t := by
        have hge_uM : ((-3 * s2 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
          have hrew : M.Dt (M.Dt uM) = -(M.r 2) ^ 3 * wM +
              ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) +
                (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM)) := by
            dsimp only [uM, vM, wM] at hNM_u ⊢; rw [hNM_u]; ring
          rw [hrew]
          refine orderTop_add_ge
            (by rw [orderTop_neg_mul_eq, show (-3 * s2 : ℤ) = -3 * s2 + 0 by omega]
                exact orderTop_mul_ge (hr_pow3 2).1 hwM_nn)
            (orderTop_add_ge
              ((WithTop.coe_le_coe.mpr (by omega : -3 * s2 ≤ -3 * s4 + 0)).trans
                (orderTop_mul_ge (hr_pow3 4).1
                  (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 1))))
              ((WithTop.coe_le_coe.mpr (by omega : -3 * s2 ≤ b - 2 * M.m_t + 1)).trans hrem_uM))
        have hc_uM : (M.Dt (M.Dt uM)).coeff (-3 * s2) ≠ 0 := by
          have hrew : M.Dt (M.Dt uM) = -(M.r 2) ^ 3 * wM +
              ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) +
                (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM)) := by
            dsimp only [uM, vM, wM] at hNM_u ⊢; rw [hNM_u]; ring
          have hrem2 : ((-3 * s2 + 1 : ℤ) : WithTop ℤ) ≤
              ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) +
                (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM)).orderTop :=
            orderTop_add_ge
              ((WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ -3 * s4 + 0)).trans
                (orderTop_mul_ge (hr_pow3 4).1
                  (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 1))))
              ((WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ b - 2 * M.m_t + 1)).trans hrem_uM)
          have hdom_c : (-(M.r 2) ^ 3 * wM).coeff (-3 * s2) = -(κe 2) ^ 3 * Dw := by
            rw [coeff_neg_mul]
            have hcm := coeff_mul_at_sum_orderTop (hr_pow3 2).1 hwM_nn
            rw [add_zero, (hr_pow3 2).2] at hcm; rw [hcm]; dsimp only [Dw]; ring
          rw [hrew, HahnSeries.coeff_add, hdom_c,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem2), add_zero]
          exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 2))) hDw_ne
        exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge_uM, hc_uM⟩).2.symm.trans hDt_uM_ord
      -- Now `-3 * s2 = b - 2 * M.m_t < 2 * s - 2 * M.m_t`, so `Dt^2 vM` has `(Dt^2 vM).coeff (-3 * s2) ≠ 0`,
      -- contradicting `2 * s - 2 * M.m_t ≤ (Dt^2 vM).orderTop`!
      have hlhs_vM_ge := (hnorm.orderTop_Dt_sq_and_coeff hvM_ge).1
      have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3).orderTop := by
        have h := (hr_pow3 1).1; rwa [← hs01] at h
      have hr5_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
        have h := (hr_pow3 5).1; rwa [hn5, mul_zero] at h
      have hrem_vM : ((-3 * s2 + 1 : ℤ) : WithTop ℤ) ≤
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
        · rw [orderTop_neg_mul_eq]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ -3 * s + b)).trans
            (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
        · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ (0 + -3 * s) + 2 * s)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvM_ge)
        · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ -3 * s3 + 2 * s3)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
        · exact (WithTop.coe_le_coe.mpr (by omega : -3 * s2 + 1 ≤ 0 + 0)).trans
            (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
      have hdom_c : (-(M.r 2) ^ 3 * wM).coeff (-3 * s2) = -(κe 2) ^ 3 * Dw := by
        rw [coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 2).1 hwM_nn
        rw [add_zero, (hr_pow3 2).2] at hcm; rw [hcm]; dsimp only [Dw]; ring
      have hrew_vM : M.Dt (M.Dt vM) = -(M.r 2) ^ 3 * wM +
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
        dsimp only [uM, vM, wM] at hNM_v ⊢; rw [hNM_v]; ring
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s2 < 2 * s - 2 * M.m_t)).trans_le hlhs_vM_ge)
      rw [hrew_vM, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem_vM), add_zero] at hc0
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 2))) hDw_ne hc0

set_option maxHeartbeats 800000 in
/-- Core subcases I and IIa for `5` zeros: `s 1 = s_max`, `s 3 < s_max`, `max s2 s4 = s_max`,
`min s2 s4 < s_max`, `s 0 ≤ s_max`, `s 5 = 0` (`saari_equal_mass.tex:4035–4055`, `0 sorry`). -/
private lemma no_canonical_five_zeros_subcase_I_IIa (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hz2 : 1 ≤ (M.d 2).order)
    (hz3 : 1 ≤ (M.d 3).order) (hz4 : 1 ≤ (M.d 4).order) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0) (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0) (_hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (_hwP0 : (M.qP 3 - M.qP 0).coeff 0 = 0) (hwM0 : (M.qM 3 - M.qM 0).coeff 0 ≠ 0)
    (hs0_le : (M.d 0).order ≤ (M.d 1).order)
    (hs3_lt : (M.d 3).order < (M.d 1).order)
    (hs24_max : max (M.d 2).order (M.d 4).order = (M.d 1).order)
    (hs24_min : min (M.d 2).order (M.d 4).order < (M.d 1).order) : False := by
  -- First, if `s 0 < s 1` and `s 2 = s 1` (`s 4 < s 1`), edges `1 = (0, 2)` and `2 = (0, 3)` are
  -- the sole maximal edges of opposite circular types, excluded by `no_canonical_adj_maximal_opposite`!
  by_cases hadj_opp : (M.d 0).order < (M.d 1).order ∧ (M.d 2).order = (M.d 1).order
  · obtain ⟨hs0_lt, hs2_eq⟩ := hadj_opp
    have hs4_lt : (M.d 4).order < (M.d 1).order := by omega
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 3 := by decide
    have hσ3 : σ 3 = 1 := by decide
    apply (M.perm σ).no_canonical_adj_maximal_opposite hz1
    · change (M.d (edgeOfPair (σ 0) (σ 1))).order = (M.d 1).order
      rw [hσ0, hσ1]; rfl
    · change (M.d (edgeOfPair (σ 0) (σ 2))).order = (M.d 1).order
      rw [hσ0, hσ2]; exact hs2_eq
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · change (M.d (edgeOfPair (σ 0) (σ 3))).order < (M.d 1).order
        rw [hσ0, hσ3]; exact hs0_lt
      · rcases Finset.mem_insert.mp he with rfl | he
        · change (M.d (edgeOfPair (σ 1) (σ 2))).order < (M.d 1).order
          rw [hσ1, hσ2, edgeOfPair_23, hn5]; omega
        · rcases Finset.mem_insert.mp he with rfl | he
          · change (M.d (edgeOfPair (σ 1) (σ 3))).order < (M.d 1).order
            rw [hσ1, hσ3, edgeOfPair_21]; exact hs3_lt
          · rcases Finset.mem_singleton.mp he with rfl
            change (M.d (edgeOfPair (σ 2) (σ 3))).order < (M.d 1).order
            rw [hσ2, hσ3, edgeOfPair_31]; exact hs4_lt
    · refine Or.inl ⟨?_, ?_⟩
      · change (M.qP (σ 1) - M.qP (σ 0)).coeff 0 ≠ 0
        rw [hσ1, hσ0]; exact hvP0
      · change (M.qM (σ 2) - M.qM (σ 0)).coeff 0 ≠ 0
        rw [hσ2, hσ0]; exact hwM0
  -- Otherwise either `s 0 < s 1 ∧ s 4 = s 1 ∧ s 2 < s 1` (Case I) or `s 0 = s 1` (Subcase IIa):
  let sm := (M.d 1).order
  let s0 := (M.d 0).order
  let s2 := (M.d 2).order
  let s3 := (M.d 3).order
  let s4 := (M.d 4).order
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let wP := M.qP 3 - M.qP 0; let wM := M.qM 3 - M.qM 0
  let B : κ := vP.coeff 0; let Dw : κ := wM.coeff 0
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have huM_nn : ((0 : ℤ) : WithTop ℤ) ≤ uM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ vM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 2) (M.qM_orderTop_nonneg 0)
  have hwP_nn : ((0 : ℤ) : WithTop ℤ) ≤ wP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 3) (M.qP_orderTop_nonneg 0)
  have hwM_nn : ((0 : ℤ) : WithTop ℤ) ≤ wM.orderTop :=
    orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 0)
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      M.Dt (M.Dt (q 1 - q 0)) =
        -2 * (M.r 0) ^ 3 * (q 1 - q 0) + (M.r 3) ^ 3 * (q 2 - q 1) - (M.r 1) ^ 3 * (q 2 - q 0) +
          (M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0) ∧
      M.Dt (M.Dt (q 2 - q 0)) =
        -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) - (M.r 3) ^ 3 * (q 2 - q 1) -
          (M.r 2) ^ 3 * (q 3 - q 0) + (M.r 5) ^ 3 * (q 3 - q 2) := by
    intro q hN
    have h0 := hN 0; have h1 := hN 1; have h2 := hN 2
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_23] at h0 h1 h2
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    exact ⟨by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
           by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring⟩
  obtain ⟨hNP_u, _⟩ := hNewt M.qP M.hNewton_plus
  obtain ⟨hNM_u, hNM_v⟩ := hNewt M.qM M.hNewton_minus
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hw_prod : wP * wM = M.ZL 2 := (M.ZL_eq_qP_sub_mul_qM_sub 2).symm
  have hv3_prod : (vP - uP) * (vM - uM) = M.ZL 3 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 3]; dsimp only [sqDistPair, Matrix.cons_val, uP, uM, vP, vM]; ring
  have hw4_prod : (wP - uP) * (wM - uM) = M.ZL 4 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub 4]; dsimp only [sqDistPair, Matrix.cons_val, uP, uM, wP, wM]; ring
  have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_nn, hwM0⟩
  have hvuP_c0 : (vP - uP).coeff 0 = B := by rw [HahnSeries.coeff_sub, huP0, sub_zero]
  have hwuM_c0 : (wM - uM).coeff 0 = Dw := by rw [HahnSeries.coeff_sub, huM0, sub_zero]
  obtain ⟨hvuP_ne, hvuP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨orderTop_sub_ge hvP_nn huP_nn, by rw [hvuP_c0]; exact hvP0⟩
  obtain ⟨hwuM_ne, hwuM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
    ⟨orderTop_sub_ge hwM_nn huM_nn, by rw [hwuM_c0]; exact hwM0⟩
  let a := uP.order; let b := uM.order
  have ha_pos : 1 ≤ a := by
    have hge := succ_le_orderTop_of_coeff_eq_zero huP_nn huP0
    dsimp only [a]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at hge
  have hb_pos : 1 ≤ b := by
    have hge := succ_le_orderTop_of_coeff_eq_zero huM_nn huM0
    dsimp only [b]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at hge
  have hab_2s0 : a + b = 2 * s0 := by
    have ho := congrArg HahnSeries.orderTop hu_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0),
        (M.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at ho
    exact ho
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨hvM_ge, hvM_c⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hvuM_ge, hvuM_c⟩ := orderTop_and_coeff_of_mul_eq hvuP_ne hvuP_ord0 (hZ_ge 3) hv3_prod
  obtain ⟨hwP_ge, hwP_c⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 2)
    (by rw [mul_comm]; exact hw_prod)
  obtain ⟨hwuP_ge, hwuP_c⟩ := orderTop_and_coeff_of_mul_eq hwuM_ne hwuM_ord0 (hZ_ge 4)
    (by rw [mul_comm]; exact hw4_prod)
  rw [sub_zero] at hvM_ge hvM_c hvuM_ge hvuM_c hwP_ge hwP_c hwuP_ge hwuP_c
  let κe : Fin 6 → κ := fun e => (M.r e).coeff (-(M.d e).order)
  have hκe_ne : ∀ e : Fin 6, κe e ≠ 0 := fun e => by
    dsimp only [κe]; rw [← (M.order_r_and_coeff e).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  have hvM_ne_c : vM.coeff (2 * sm) ≠ 0 := by
    rw [hvM_c, (M.order_ZL_and_coeff 1).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 1))) (inv_ne_zero hvP0)
  have hvuM_ne_c : (vM - uM).coeff (2 * s3) ≠ 0 := by
    rw [hvuM_c, (M.order_ZL_and_coeff 3).2, hvuP_c0]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 3))) (inv_ne_zero hvP0)
  have hwP_ne_c : wP.coeff (2 * s2) ≠ 0 := by
    rw [hwP_c, (M.order_ZL_and_coeff 2).2]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 2))) (inv_ne_zero hwM0)
  have hwuP_ne_c : (wP - uP).coeff (2 * s4) ≠ 0 := by
    rw [hwuP_c, (M.order_ZL_and_coeff 4).2, hwuM_c0]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (hκe_ne 4))) (inv_ne_zero hwM0)
  obtain ⟨hvM_ne, hvM_ord⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge, hvM_ne_c⟩
  have hb_eq_2s3 : b = 2 * s3 := by
    have huM_rew : uM = -(vM - uM) + vM := by ring
    have hge : ((2 * s3 : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
      rw [huM_rew, show (-(vM - uM) + vM) = vM - (vM - uM) by ring]
      exact orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by omega : 2 * s3 ≤ 2 * sm)).trans hvM_ge) hvuM_ge
    have hc : uM.coeff (2 * s3) ≠ 0 := by
      rw [huM_rew, HahnSeries.coeff_add, HahnSeries.coeff_neg,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega : 2 * s3 < 2 * sm)).trans_le hvM_ge), add_zero]
      exact neg_ne_zero.mpr hvuM_ne_c
    exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2
  have ha_eq_2min : a = 2 * min s2 s4 := by
    have hrew : uP = wP - (wP - uP) := by ring
    have hs2_ne_s4 : s2 ≠ s4 := by dsimp only [s2, s4, sm] at hs24_max hs24_min ⊢; omega
    rcases lt_or_gt_of_ne hs2_ne_s4 with hlt | hgt
    · rw [min_eq_left hlt.le]
      have hge : ((2 * s2 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
        rw [hrew]; exact orderTop_sub_ge hwP_ge
          ((WithTop.coe_le_coe.mpr (by omega : 2 * s2 ≤ 2 * s4)).trans hwuP_ge)
      have hc : uP.coeff (2 * s2) ≠ 0 := by
        rw [hrew, HahnSeries.coeff_sub,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : 2 * s2 < 2 * s4)).trans_le hwuP_ge), sub_zero]
        exact hwP_ne_c
      exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2
    · rw [min_eq_right hgt.le]
      have hge : ((2 * s4 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
        rw [hrew]; exact orderTop_sub_ge
          ((WithTop.coe_le_coe.mpr (by omega : 2 * s4 ≤ 2 * s2)).trans hwP_ge) hwuP_ge
      have hc : uP.coeff (2 * s4) ≠ 0 := by
        rw [hrew, HahnSeries.coeff_sub,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega : 2 * s4 < 2 * s2)).trans_le hwP_ge), zero_sub]
        exact neg_ne_zero.mpr hwuP_ne_c
      exact (order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2
  have hr_pow3 : ∀ e : Fin 6,
      (((-3 * (M.d e).order : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * (M.d e).order) = (κe e) ^ 3 := by
    intro e
    let se := (M.d e).order
    have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * se) = (κe e) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * se : ℤ) = -2 * se + -se by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
      rw [hcm]; dsimp only [κe, se]; ring
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  have huP_ge : ((a : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
    dsimp only [a]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
  have huM_ge : ((b : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
    dsimp only [b]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
  -- Both `Dt^2 uP` and `Dt^2 uM` have exact order `-3 * sm`!
  have hDt_uP : (((-3 * sm : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop) ∧
      (M.Dt (M.Dt uP)).coeff (-3 * sm) ≠ 0 := by
    have hrem : ((1 - 3 * sm : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
          (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) - (M.r 2) ^ 3 * wP).orderTop := by
      refine orderTop_sub_ge (orderTop_add_ge (orderTop_add_ge ?_ ?_) ?_) ?_
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, sm] at hs0_le ⊢; omega :
            1 - 3 * sm ≤ (0 + -3 * s0) + a)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s3, sm] at hs3_lt ⊢; omega :
            1 - 3 * sm ≤ -3 * s3 + 0)).trans
          (orderTop_mul_ge (hr_pow3 3).1 (orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)))
      · rw [show M.qP 3 - M.qP 1 = wP - uP by dsimp only [wP, uP]; ring]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s2, s4, sm] at hs24_max hz1 ⊢; omega :
            1 - 3 * sm ≤ -3 * s4 + 2 * s4)).trans
          (orderTop_mul_ge (hr_pow3 4).1 hwuP_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [s2, s4, sm] at hs24_max hz1 ⊢; omega :
            1 - 3 * sm ≤ -3 * s2 + 2 * s2)).trans
          (orderTop_mul_ge (hr_pow3 2).1 hwP_ge)
    have hdom_ge : ((-3 * sm : ℤ) : WithTop ℤ) ≤ (-(M.r 1) ^ 3 * vP).orderTop := by
      rw [orderTop_neg_mul_eq, show (-3 * sm : ℤ) = -3 * sm + 0 by omega]
      exact orderTop_mul_ge (hr_pow3 1).1 hvP_nn
    have hdom_c : (-(M.r 1) ^ 3 * vP).coeff (-3 * sm) = -(κe 1) ^ 3 * B := by
      rw [coeff_neg_mul]
      have hcm := coeff_mul_at_sum_orderTop (hr_pow3 1).1 hvP_nn
      rw [add_zero, (hr_pow3 1).2] at hcm; rw [hcm]; dsimp only [B]; ring
    have hrew : M.Dt (M.Dt uP) = -(M.r 1) ^ 3 * vP +
        (-2 * (M.r 0) ^ 3 * uP + (M.r 3) ^ 3 * (M.qP 2 - M.qP 1) +
          (M.r 4) ^ 3 * (M.qP 3 - M.qP 1) - (M.r 2) ^ 3 * wP) := by
      dsimp only [uP, vP, wP] at hNP_u ⊢; rw [hNP_u]; ring
    have hDt_ge : ((-3 * sm : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uP)).orderTop := by
      rw [hrew]; exact orderTop_add_ge hdom_ge
        ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hDt_ge, ?_⟩
    rw [hrew, HahnSeries.coeff_add, hdom_c,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 1))) hvP0
  have hDt_uM : (((-3 * sm : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop) ∧
      (M.Dt (M.Dt uM)).coeff (-3 * sm) ≠ 0 := by
    have hrem : ((1 - 3 * sm : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM).orderTop := by
      refine orderTop_sub_ge (orderTop_add_ge ?_ ?_) ?_
      · rw [hneg2]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, sm] at hs0_le ⊢; omega :
            1 - 3 * sm ≤ (0 + -3 * s0) + b)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huM_ge)
      · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
        exact (WithTop.coe_le_coe.mpr (by dsimp only [s3, sm] at hs3_lt hz3 ⊢; omega :
            1 - 3 * sm ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
      · exact (WithTop.coe_le_coe.mpr (by dsimp only [sm] at hz1 ⊢; omega :
            1 - 3 * sm ≤ -3 * sm + 2 * sm)).trans
          (orderTop_mul_ge (hr_pow3 1).1 hvM_ge)
    have h24 : (((-3 * sm : ℤ) : WithTop ℤ) ≤
        ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) - (M.r 2) ^ 3 * wM).orderTop) ∧
        ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) - (M.r 2) ^ 3 * wM).coeff (-3 * sm) ≠ 0 := by
      have hs2_ne_s4 : s2 ≠ s4 := by dsimp only [s2, s4, sm] at hs24_max hs24_min ⊢; omega
      rcases lt_or_gt_of_ne hs2_ne_s4 with hlt | hgt
      · have hs4_eq : s4 = sm := by dsimp only [s2, s4, sm] at hs24_max hlt ⊢; omega
        have hs2_lt : s2 < sm := by omega
        have hdom_ge : ((-3 * sm : ℤ) : WithTop ℤ) ≤
            ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1)).orderTop := by
          rw [← hs4_eq, show (-3 * s4 : ℤ) = -3 * s4 + 0 by omega]
          exact orderTop_mul_ge (hr_pow3 4).1
            (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 1))
        have hsub_ge : ((1 - 3 * sm : ℤ) : WithTop ℤ) ≤ ((M.r 2) ^ 3 * wM).orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * sm ≤ -3 * s2 + 0)).trans
            (orderTop_mul_ge (hr_pow3 2).1 hwM_nn)
        refine ⟨orderTop_sub_ge hdom_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hsub_ge), ?_⟩
        rw [HahnSeries.coeff_sub,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hsub_ge), sub_zero,
            ← hs4_eq, show M.qM 3 - M.qM 1 = wM - uM by dsimp only [wM, uM]; ring]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 4).1 (orderTop_sub_ge hwM_nn huM_nn)
        rw [add_zero, (hr_pow3 4).2, hwuM_c0] at hcm; rw [hcm]
        exact mul_ne_zero (pow_ne_zero 3 (hκe_ne 4)) hwM0
      · have hs2_eq : s2 = sm := by dsimp only [s2, s4, sm] at hs24_max hgt ⊢; omega
        have hs4_lt : s4 < sm := by omega
        have hdom_ge : ((-3 * sm : ℤ) : WithTop ℤ) ≤ ((M.r 2) ^ 3 * wM).orderTop := by
          rw [← hs2_eq, show (-3 * s2 : ℤ) = -3 * s2 + 0 by omega]
          exact orderTop_mul_ge (hr_pow3 2).1 hwM_nn
        have hsub_ge : ((1 - 3 * sm : ℤ) : WithTop ℤ) ≤
            ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1)).orderTop :=
          (WithTop.coe_le_coe.mpr (by omega : 1 - 3 * sm ≤ -3 * s4 + 0)).trans
            (orderTop_mul_ge (hr_pow3 4).1
              (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 1)))
        refine ⟨orderTop_sub_ge ((WithTop.coe_le_coe.mpr (by omega)).trans hsub_ge) hdom_ge, ?_⟩
        rw [HahnSeries.coeff_sub,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hsub_ge), zero_sub, ← hs2_eq]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 2).1 hwM_nn
        rw [add_zero, (hr_pow3 2).2] at hcm; rw [hcm]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 (hκe_ne 2)) hwM0)
    have hrew : M.Dt (M.Dt uM) =
        ((M.r 4) ^ 3 * (M.qM 3 - M.qM 1) - (M.r 2) ^ 3 * wM) +
        (-2 * (M.r 0) ^ 3 * uM + (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) - (M.r 1) ^ 3 * vM) := by
      dsimp only [uM, vM, wM] at hNM_u ⊢; rw [hNM_u]; ring
    have hDt_ge : ((-3 * sm : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt uM)).orderTop := by
      rw [hrew]; exact orderTop_add_ge h24.1
        ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
    refine ⟨hDt_ge, ?_⟩
    rw [hrew, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
    exact h24.2
  obtain ⟨_, h3s_ne_mt, huP_ch, huP_min⟩ :=
    hnorm.orderTop_of_Dt_sq_order huP_nn huP0 hDt_uP.1 hDt_uP.2
  obtain ⟨_, _, huM_ch, huM_min⟩ :=
    hnorm.orderTop_of_Dt_sq_order huM_nn huM0 hDt_uM.1 hDt_uM.2
  have ha_ge_min : min M.m_t (-3 * sm + 2 * M.m_t) ≤ a := by
    dsimp only [a]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at huP_min
  have hb_ge_min : min M.m_t (-3 * sm + 2 * M.m_t) ≤ b := by
    dsimp only [b]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at huM_min
  have hlt_mt : -3 * sm + 2 * M.m_t < M.m_t := by
    by_contra hge
    have hgt : M.m_t < -3 * sm + 2 * M.m_t := by omega
    rw [min_eq_left hgt.le] at ha_ge_min hb_ge_min
    dsimp only [s0, sm] at ha_ge_min hb_ge_min hab_2s0 ⊢
    omega
  rw [min_eq_right hlt_mt.le] at huP_min huM_min
  have ha_eq : a = 2 * M.m_t - 3 * sm := by
    have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨huP_min, huP_ch⟩).2
    dsimp only [a]; omega
  have hb_eq : b = 2 * M.m_t - 3 * sm := by
    have ho := (order_eq_iff_orderTop_and_coeff.mpr ⟨huM_min, huM_ch⟩).2
    dsimp only [b]; omega
  -- Now inspect `Dt^2 vM` in Case I (`s0 < sm`, `s4 = sm`, `2 * s2 = a`) vs Subcase IIa (`s0 = sm`):
  have hr5_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r 5) ^ 3).orderTop := by
    have h := (hr_pow3 5).1; rwa [hn5, mul_zero] at h
  rcases lt_or_eq_of_le hs0_le with hs0_lt | hs0_eq
  · -- Case I (`s0 < sm`): `¬(s0 < sm ∧ s2 = sm)` forces `s2 < sm`, so `s4 = sm` and `2 * s2 = a`!
    have hs2_ne : s2 ≠ sm := fun heq => hadj_opp ⟨hs0_lt, heq⟩
    have hs2_lt : s2 < sm := by dsimp only [s2, s4, sm] at hs24_max hs24_min hs2_ne ⊢; omega
    have ha_2s2 : a = 2 * s2 := by rw [ha_eq_2min, min_eq_left (by dsimp only [s2, s4, sm] at hs24_max hs2_lt ⊢; omega)]
    have hs0_a : s0 = a := by omega
    have h2sm_gt_mt : M.m_t < 2 * sm := by dsimp only [s0, sm] at hs0_a ha_eq hb_eq hab_2s0 ⊢; omega
    obtain ⟨_, _, _, hvM_Dt_ne⟩ := hnorm.order_Dt_sq_of_ne_m_t hvM_ne (by rw [hvM_ord]; omega)
      (by rw [hvM_ord]; dsimp only [sm] at h2sm_gt_mt; omega)
    rw [hvM_ord] at hvM_Dt_ne
    have hrhs_ge : ((2 * sm - 2 * M.m_t + 1 : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      have hrew : M.Dt (M.Dt vM) =
          -(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
            (M.r 2) ^ 3 * wM + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2) := hNM_v
      rw [hrew]
      refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_) ?_
      · rw [orderTop_neg_mul_eq]
        exact (WithTop.coe_le_coe.mpr (by omega : 2 * sm - 2 * M.m_t + 1 ≤ -3 * s0 + b)).trans
          (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
      · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
        exact (WithTop.coe_le_coe.mpr (by omega : 2 * sm - 2 * M.m_t + 1 ≤ (0 + -3 * sm) + 2 * sm)).trans
          (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 1).1) hvM_ge)
      · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
        exact (WithTop.coe_le_coe.mpr (by omega : 2 * sm - 2 * M.m_t + 1 ≤ -3 * s3 + 2 * s3)).trans
          (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
      · exact (WithTop.coe_le_coe.mpr (by omega : 2 * sm - 2 * M.m_t + 1 ≤ -3 * s2 + 0)).trans
          (orderTop_mul_ge (hr_pow3 2).1 hwM_nn)
      · exact (WithTop.coe_le_coe.mpr (by omega : 2 * sm - 2 * M.m_t + 1 ≤ 0 + 0)).trans
          (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
    exact hvM_Dt_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by dsimp only [sm]; omega)).trans_le hrhs_ge))
  · -- Subcase IIa (`s0 = sm`): `2 * sm = a + b = 4 * M.m_t - 6 * sm → M.m_t = 2 * sm, a = b = sm`!
    have hmt_2sm : M.m_t = 2 * sm := by dsimp only [s0, sm] at ha_eq hb_eq hab_2s0 ⊢; omega
    have ha_sm : a = sm := by omega
    have hb_sm : b = sm := by omega
    have hlhs_vM_ge : ((1 - 2 * sm : ℤ) : WithTop ℤ) ≤ (M.Dt (M.Dt vM)).orderTop := by
      rw [← hmt_2sm]; exact hnorm.orderTop_Dt_sq_of_ge_m_t' (by rwa [hmt_2sm])
    by_cases hs2_sm : s2 = sm
    · -- `s2 = sm`: `-r_2^3 * wM` uniquely dominates `Dt^2 vM` at `-3 * sm < 1 - 2 * sm`!
      have hrem : ((-3 * sm + 1 : ℤ) : WithTop ℤ) ≤
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
        · rw [orderTop_neg_mul_eq]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s0, sm] at ha_sm hb_sm ⊢; omega :
              -3 * sm + 1 ≤ -3 * s0 + b)).trans
            (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
        · rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [sm]; omega :
              -3 * sm + 1 ≤ (0 + -3 * sm) + 2 * sm)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 1).1) hvM_ge)
        · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s3, sm]; omega :
              -3 * sm + 1 ≤ -3 * s3 + 2 * s3)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [sm]; omega :
              -3 * sm + 1 ≤ 0 + 0)).trans
            (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
      have hdom_c : (-(M.r 2) ^ 3 * wM).coeff (-3 * sm) = -(κe 2) ^ 3 * Dw := by
        rw [← hs2_sm, coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 2).1 hwM_nn
        rw [add_zero, (hr_pow3 2).2] at hcm; rw [hcm]; dsimp only [Dw]; ring
      have hrew : M.Dt (M.Dt vM) = -(M.r 2) ^ 3 * wM +
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) +
            (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
        dsimp only [uM, vM, wM] at hNM_v ⊢; rw [hNM_v]; ring
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [sm]; omega : -3 * sm < 1 - 2 * sm)).trans_le
          hlhs_vM_ge)
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero] at hc0
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 2))) hwM0 hc0
    · -- `s2 < sm` (`s4 = sm`, `2 * s2 = a = sm`): `-r_0^3 * uM` uniquely dominates `Dt^2 vM` at `-2 * sm < 1 - 2 * sm`!
      have hs2_lt : s2 < sm := by dsimp only [s2, s4, sm] at hs24_max hs2_sm ⊢; omega
      have h2s2_sm : 2 * s2 = sm := by
        have hm : min s2 s4 = s2 := min_eq_left (by dsimp only [s2, s4, sm] at hs24_max hs2_lt ⊢; omega)
        rw [hm] at ha_eq_2min; omega
      have hrem : ((-2 * sm + 1 : ℤ) : WithTop ℤ) ≤
          (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
            (M.r 2) ^ 3 * wM + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)).orderTop := by
        refine orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge ?_ ?_) ?_) ?_
        · rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [sm] at hz1 ⊢; omega :
              -2 * sm + 1 ≤ (0 + -3 * sm) + 2 * sm)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 1).1) hvM_ge)
        · rw [show M.qM 2 - M.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
          exact (WithTop.coe_le_coe.mpr (by dsimp only [s3, sm] at hs3_lt hz3 ⊢; omega :
              -2 * sm + 1 ≤ -3 * s3 + 2 * s3)).trans
            (orderTop_mul_ge (hr_pow3 3).1 hvuM_ge)
        · exact (WithTop.coe_le_coe.mpr (by omega : -2 * sm + 1 ≤ -3 * s2 + 0)).trans
            (orderTop_mul_ge (hr_pow3 2).1 hwM_nn)
        · exact (WithTop.coe_le_coe.mpr (by dsimp only [sm] at hz1 ⊢; omega :
              -2 * sm + 1 ≤ 0 + 0)).trans
            (orderTop_mul_ge hr5_ge (orderTop_sub_ge (M.qM_orderTop_nonneg 3) (M.qM_orderTop_nonneg 2)))
      have hdom_c : (-(M.r 0) ^ 3 * uM).coeff (-2 * sm) = -(κe 0) ^ 3 * uM.coeff b := by
        have hidx : (-2 * sm : ℤ) = -3 * s0 + b := by dsimp only [s0, sm] at hs0_eq ⊢; omega
        rw [hidx, coeff_neg_mul]
        have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huM_ge
        rw [(hr_pow3 0).2] at hcm; rw [hcm]; ring
      have hrew : M.Dt (M.Dt vM) = -(M.r 0) ^ 3 * uM +
          (-2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * (M.qM 2 - M.qM 1) -
            (M.r 2) ^ 3 * wM + (M.r 5) ^ 3 * (M.qM 3 - M.qM 2)) := by
        dsimp only [uM, vM, wM] at hNM_v ⊢; rw [hNM_v]; ring
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -2 * sm < 1 - 2 * sm)).trans_le hlhs_vM_ge)
      rw [hrew, HahnSeries.coeff_add, hdom_c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero] at hc0
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hκe_ne 0)))
        (HahnSeries.coeff_order_eq_zero.not.mpr huM_ne) hc0

/-- Oriented canonical `5`-zero exclusion (`{0, 1, 2, 3, 4}` vanish, `5 = (2, 3)` order `0`,
`M.IsNormalizedTime`, `(0, 1)` true pair, `(0, 2), (1, 2)` `+`-nonvanishing,
`(0, 3), (1, 3)` `-`-nonvanishing, `saari_equal_mass.tex:4029–4102`, `0 sorry`). -/
lemma no_canonical_five_zeros_oriented (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hz2 : 1 ≤ (M.d 2).order)
    (hz3 : 1 ≤ (M.d 3).order) (hz4 : 1 ≤ (M.d 4).order) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0) (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0) (hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0)
    (hwP0 : (M.qP 3 - M.qP 0).coeff 0 = 0) (hwM0 : (M.qM 3 - M.qM 0).coeff 0 ≠ 0) : False := by
  -- Helper assuming `(M.d 3).order ≤ (M.d 1).order` and `max (s 2) (s 4) ≤ max (s 0) (s 1)`:
  have hstep1 : ∀ (N : FiniteInertialLaurentModel κ),
      N.IsNormalizedTime →
      1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → 1 ≤ (N.d 2).order →
      1 ≤ (N.d 3).order → 1 ≤ (N.d 4).order → (N.d 5).order = 0 →
      (N.qP 1 - N.qP 0).coeff 0 = 0 → (N.qM 1 - N.qM 0).coeff 0 = 0 →
      (N.qP 2 - N.qP 0).coeff 0 ≠ 0 → (N.qM 2 - N.qM 0).coeff 0 = 0 →
      (N.qP 3 - N.qP 0).coeff 0 = 0 → (N.qM 3 - N.qM 0).coeff 0 ≠ 0 →
      max (N.d 2).order (N.d 4).order ≤ max (N.d 0).order (max (N.d 1).order (N.d 3).order) →
      (N.d 3).order ≤ (N.d 1).order →
      False := by
    intro N hnN g0 g1 g2 g3 g4 gn5 guP guM gvP gvM gwP gwM h24_le h31_le
    -- Prove `min s1 s3 < max s0 s1` and `min s2 s4 < max s0 s1`:
    let uP := N.qP 1 - N.qP 0; let uM := N.qM 1 - N.qM 0
    let vP := N.qP 2 - N.qP 0; let vM := N.qM 2 - N.qM 0
    let wP := N.qP 3 - N.qP 0; let wM := N.qM 3 - N.qM 0
    have hu_prod : uP * uM = N.ZL 0 := (N.ZL_eq_qP_sub_mul_qM_sub 0).symm
    have hv_prod : vP * vM = N.ZL 1 := (N.ZL_eq_qP_sub_mul_qM_sub 1).symm
    have hw_prod : wP * wM = N.ZL 2 := (N.ZL_eq_qP_sub_mul_qM_sub 2).symm
    have hv3_prod : (vP - uP) * (vM - uM) = N.ZL 3 := by
      rw [N.ZL_eq_qP_sub_mul_qM_sub 3]; dsimp only [sqDistPair, Matrix.cons_val, uP, uM, vP, vM]; ring
    have hw4_prod : (wP - uP) * (wM - uM) = N.ZL 4 := by
      rw [N.ZL_eq_qP_sub_mul_qM_sub 4]; dsimp only [sqDistPair, Matrix.cons_val, uP, uM, wP, wM]; ring
    have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact N.ZL_ne_zero 0 hu_prod.symm
    have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact N.ZL_ne_zero 0 hu_prod.symm
    have huP_pos : 1 ≤ uP.order := by
      have hge := succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge (N.qP_orderTop_nonneg 1) (N.qP_orderTop_nonneg 0)) guP
      rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at hge
    have huM_pos : 1 ≤ uM.order := by
      have hge := succ_le_orderTop_of_coeff_eq_zero
        (orderTop_sub_ge (N.qM_orderTop_nonneg 1) (N.qM_orderTop_nonneg 0)) guM
      rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at hge
    have hab : uP.order + uM.order = 2 * (N.d 0).order := by
      have ho := congrArg HahnSeries.orderTop hu_prod
      rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
          ← HahnSeries.order_eq_orderTop_of_ne_zero (N.ZL_ne_zero 0),
          (N.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at ho
      exact ho
    obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨orderTop_sub_ge (N.qP_orderTop_nonneg 2) (N.qP_orderTop_nonneg 0), gvP⟩
    obtain ⟨hwM_ne, hwM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨orderTop_sub_ge (N.qM_orderTop_nonneg 3) (N.qM_orderTop_nonneg 0), gwM⟩
    obtain ⟨hvuP_ne, hvuP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨orderTop_sub_ge (orderTop_sub_ge (N.qP_orderTop_nonneg 2) (N.qP_orderTop_nonneg 0))
        (orderTop_sub_ge (N.qP_orderTop_nonneg 1) (N.qP_orderTop_nonneg 0)),
       by rw [HahnSeries.coeff_sub, guP, sub_zero]; exact gvP⟩
    obtain ⟨hwuM_ne, hwuM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr
      ⟨orderTop_sub_ge (orderTop_sub_ge (N.qM_orderTop_nonneg 3) (N.qM_orderTop_nonneg 0))
        (orderTop_sub_ge (N.qM_orderTop_nonneg 1) (N.qM_orderTop_nonneg 0)),
       by rw [HahnSeries.coeff_sub, guM, sub_zero]; exact gwM⟩
    have hZ_ge : ∀ e : Fin 6, ((2 * (N.d e).order : ℤ) : WithTop ℤ) ≤ (N.ZL e).orderTop := fun e => by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.ZL_ne_zero e), (N.order_ZL_and_coeff e).1]
    obtain ⟨hvM_ge, _⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
    obtain ⟨hvuM_ge, _⟩ := orderTop_and_coeff_of_mul_eq hvuP_ne hvuP_ord0 (hZ_ge 3) hv3_prod
    obtain ⟨hwP_ge, _⟩ := orderTop_and_coeff_of_mul_eq hwM_ne hwM_ord0 (hZ_ge 2)
      (by rw [mul_comm]; exact hw_prod)
    obtain ⟨hwuP_ge, _⟩ := orderTop_and_coeff_of_mul_eq hwuM_ne hwuM_ord0 (hZ_ge 4)
      (by rw [mul_comm]; exact hw4_prod)
    rw [sub_zero] at hvM_ge hvuM_ge hwP_ge hwuP_ge
    have hs3_lt_max : 2 * (N.d 3).order ≤ uM.order := by
      have hge : ((2 * (N.d 3).order : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
        rw [show uM = vM - (vM - uM) by ring]
        exact orderTop_sub_ge
          ((WithTop.coe_le_coe.mpr (by omega : 2 * (N.d 3).order ≤ 2 * (N.d 1).order)).trans hvM_ge)
          hvuM_ge
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at hge
    have hmin24_le_a : 2 * min (N.d 2).order (N.d 4).order ≤ uP.order := by
      have hge : ((2 * min (N.d 2).order (N.d 4).order : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
        rw [show uP = wP - (wP - uP) by ring]
        exact orderTop_sub_ge
          ((WithTop.coe_le_coe.mpr (by omega)).trans hwP_ge)
          ((WithTop.coe_le_coe.mpr (by omega)).trans hwuP_ge)
      rwa [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at hge
    rw [max_eq_left h31_le] at h24_le
    -- Compare `(N.d 0).order` and `(N.d 1).order`:
    rcases lt_trichotomy (N.d 0).order (N.d 1).order with h0_lt_1 | h0_eq_1 | h1_lt_0
    · -- `s0 < s1`: by `no_unique_maximal_vanishing_edge`, `max s2 s4 = s1`!
      rw [max_eq_right h0_lt_1.le] at h24_le
      have h24_eq : max (N.d 2).order (N.d 4).order = (N.d 1).order := by
        rcases lt_or_eq_of_le h24_le with hlt | heq
        · exfalso
          apply N.no_unique_maximal_vanishing_edge g1 rfl
          intro e he
          fin_cases e
          · exact h0_lt_1
          · exact absurd rfl he
          · change (N.d 2).order < (N.d 1).order; omega
          · change (N.d 3).order < (N.d 1).order; omega
          · change (N.d 4).order < (N.d 1).order; omega
          · change (N.d 5).order < (N.d 1).order; omega
        · exact heq
      exact N.no_canonical_five_zeros_subcase_I_IIa hnN g0 g1 g2 g3 g4 gn5
        guP guM gvP gvM gwP gwM h0_lt_1.le (by omega) h24_eq (by omega)
    · -- `s0 = s1`: either `max s2 s4 = s1` (Subcase IIa) or `max s2 s4 < s1` (Subcase IIb)!
      rw [h0_eq_1, max_self] at h24_le
      rcases lt_or_eq_of_le h24_le with h24_lt | h24_eq
      · exact N.no_canonical_five_zeros_subcase_IIb hnN g0 g1 g2 g3 g4 gn5
          guP guM gvP gvM gwP gwM h0_eq_1 (by omega) (by omega) (by omega)
      · exact N.no_canonical_five_zeros_subcase_I_IIa hnN g0 g1 g2 g3 g4 gn5
          guP guM gvP gvM gwP gwM h0_eq_1.le (by omega) h24_eq (by omega)
    · -- `s1 < s0`: `s2, s3, s4, s5 < s0` violates `no_unique_maximal_vanishing_edge` at `0`!
      rw [max_eq_left h1_lt_0.le] at h24_le
      have h24_eq : max (N.d 2).order (N.d 4).order = (N.d 0).order := by
        rcases lt_or_eq_of_le h24_le with hlt | heq
        · exfalso
          apply N.no_unique_maximal_vanishing_edge g0 rfl
          intro e he
          fin_cases e
          · exact absurd rfl he
          · exact h1_lt_0
          · change (N.d 2).order < (N.d 0).order; omega
          · change (N.d 3).order < (N.d 0).order; omega
          · change (N.d 4).order < (N.d 0).order; omega
          · change (N.d 5).order < (N.d 0).order; omega
        · exact heq
      -- Swap `{1, 3} ↔ {2, 4}` via `N.chiralSwap.perm (Equiv.swap 2 3)`, where `max s'1 s'3 = s'0`!
      -- Actually wait: if `max s2 s4 = s0` and `s1 < s0`, after `chiralSwap.perm (swap 2 3)` and `swap 0 1`
      -- we have `s'0 = s'1` and `max s'2 s'4 < s'0` (Subcase IIb)!
      let N1 := N.chiralSwap.perm (Equiv.swap 2 3)
      by_cases h42 : (N.d 4).order ≤ (N.d 2).order
      · have hs2_eq : (N.d 2).order = (N.d 0).order := by omega
        exact N1.no_canonical_five_zeros_subcase_IIb hnN
          (by change 1 ≤ (N.d 0).order; exact g0)
          (by change 1 ≤ (N.d 2).order; exact g2)
          (by change 1 ≤ (N.d 1).order; exact g1)
          (by change 1 ≤ (N.d 4).order; exact g4)
          (by change 1 ≤ (N.d 3).order; exact g3)
          (by change (N.d 5).order = 0; exact gn5)
          (by change (N.qM 1 - N.qM 0).coeff 0 = 0; exact guM)
          (by change (N.qP 1 - N.qP 0).coeff 0 = 0; exact guP)
          (by change (N.qM 3 - N.qM 0).coeff 0 ≠ 0; exact gwM)
          (by change (N.qP 3 - N.qP 0).coeff 0 = 0; exact gwP)
          (by change (N.qM 2 - N.qM 0).coeff 0 = 0; exact gvM)
          (by change (N.qP 2 - N.qP 0).coeff 0 ≠ 0; exact gvP)
          (by change (N.d 0).order = (N.d 2).order; exact hs2_eq.symm)
          (by change (N.d 1).order < (N.d 0).order; exact h1_lt_0)
          (by change (N.d 4).order < (N.d 0).order; omega)
          (by change (N.d 3).order < (N.d 0).order; omega)
      · have hs4_eq : (N.d 4).order = (N.d 0).order := by omega
        let N2 := N1.perm (Equiv.swap 0 1)
        exact N2.no_canonical_five_zeros_subcase_IIb hnN
          (by change 1 ≤ (N.d 0).order; exact g0)
          (by change 1 ≤ (N.d 4).order; exact g4)
          (by change 1 ≤ (N.d 3).order; exact g3)
          (by change 1 ≤ (N.d 2).order; exact g2)
          (by change 1 ≤ (N.d 1).order; exact g1)
          (by change (N.d 5).order = 0; exact gn5)
          (by change (N.qM 0 - N.qM 1).coeff 0 = 0
              rw [show N.qM 0 - N.qM 1 = -(N.qM 1 - N.qM 0) by ring, HahnSeries.coeff_neg, guM, neg_zero])
          (by change (N.qP 0 - N.qP 1).coeff 0 = 0
              rw [show N.qP 0 - N.qP 1 = -(N.qP 1 - N.qP 0) by ring, HahnSeries.coeff_neg, guP, neg_zero])
          (by change (N.qM 3 - N.qM 1).coeff 0 ≠ 0
              rw [show N.qM 3 - N.qM 1 = (N.qM 3 - N.qM 0) - (N.qM 1 - N.qM 0) by ring,
                  HahnSeries.coeff_sub, guM, sub_zero]; exact gwM)
          (by change (N.qP 3 - N.qP 1).coeff 0 = 0
              rw [show N.qP 3 - N.qP 1 = (N.qP 3 - N.qP 0) - (N.qP 1 - N.qP 0) by ring,
                  HahnSeries.coeff_sub, gwP, guP, sub_zero])
          (by change (N.qM 2 - N.qM 1).coeff 0 = 0
              rw [show N.qM 2 - N.qM 1 = (N.qM 2 - N.qM 0) - (N.qM 1 - N.qM 0) by ring,
                  HahnSeries.coeff_sub, gvM, guM, sub_zero])
          (by change (N.qP 2 - N.qP 1).coeff 0 ≠ 0
              rw [show N.qP 2 - N.qP 1 = (N.qP 2 - N.qP 0) - (N.qP 1 - N.qP 0) by ring,
                  HahnSeries.coeff_sub, guP, sub_zero]; exact gvP)
          (by change (N.d 0).order = (N.d 4).order; exact hs4_eq.symm)
          (by change (N.d 3).order < (N.d 0).order; omega)
          (by change (N.d 2).order < (N.d 0).order; omega)
          (by change (N.d 1).order < (N.d 0).order; exact h1_lt_0)
  -- Helper ordering `(N.d 3).order ≤ (N.d 1).order` via `Equiv.swap 0 1`:
  have hstep2 : ∀ (N : FiniteInertialLaurentModel κ),
      N.IsNormalizedTime →
      1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → 1 ≤ (N.d 2).order →
      1 ≤ (N.d 3).order → 1 ≤ (N.d 4).order → (N.d 5).order = 0 →
      (N.qP 1 - N.qP 0).coeff 0 = 0 → (N.qM 1 - N.qM 0).coeff 0 = 0 →
      (N.qP 2 - N.qP 0).coeff 0 ≠ 0 → (N.qM 2 - N.qM 0).coeff 0 = 0 →
      (N.qP 3 - N.qP 0).coeff 0 = 0 → (N.qM 3 - N.qM 0).coeff 0 ≠ 0 →
      max (N.d 2).order (N.d 4).order ≤ max (N.d 0).order (max (N.d 1).order (N.d 3).order) →
      False := by
    intro N hnN g0 g1 g2 g3 g4 gn5 guP guM gvP gvM gwP gwM h24_le
    by_cases h31 : (N.d 3).order ≤ (N.d 1).order
    · exact hstep1 N hnN g0 g1 g2 g3 g4 gn5 guP guM gvP gvM gwP gwM h24_le h31
    · exact hstep1 (N.perm (Equiv.swap 0 1)) hnN
        (by change 1 ≤ (N.d 0).order; exact g0)
        (by change 1 ≤ (N.d 3).order; exact g3)
        (by change 1 ≤ (N.d 4).order; exact g4)
        (by change 1 ≤ (N.d 1).order; exact g1)
        (by change 1 ≤ (N.d 2).order; exact g2)
        (by change (N.d 5).order = 0; exact gn5)
        (by change (N.qP 0 - N.qP 1).coeff 0 = 0
            rw [show N.qP 0 - N.qP 1 = -(N.qP 1 - N.qP 0) by ring, HahnSeries.coeff_neg, guP, neg_zero])
        (by change (N.qM 0 - N.qM 1).coeff 0 = 0
            rw [show N.qM 0 - N.qM 1 = -(N.qM 1 - N.qM 0) by ring, HahnSeries.coeff_neg, guM, neg_zero])
        (by change (N.qP 2 - N.qP 1).coeff 0 ≠ 0
            rw [show N.qP 2 - N.qP 1 = (N.qP 2 - N.qP 0) - (N.qP 1 - N.qP 0) by ring,
                HahnSeries.coeff_sub, guP, sub_zero]; exact gvP)
        (by change (N.qM 2 - N.qM 1).coeff 0 = 0
            rw [show N.qM 2 - N.qM 1 = (N.qM 2 - N.qM 0) - (N.qM 1 - N.qM 0) by ring,
                HahnSeries.coeff_sub, gvM, guM, sub_zero])
        (by change (N.qP 3 - N.qP 1).coeff 0 = 0
            rw [show N.qP 3 - N.qP 1 = (N.qP 3 - N.qP 0) - (N.qP 1 - N.qP 0) by ring,
                HahnSeries.coeff_sub, gwP, guP, sub_zero])
        (by change (N.qM 3 - N.qM 1).coeff 0 ≠ 0
            rw [show N.qM 3 - N.qM 1 = (N.qM 3 - N.qM 0) - (N.qM 1 - N.qM 0) by ring,
                HahnSeries.coeff_sub, guM, sub_zero]; exact gwM)
        (by change max (N.d 4).order (N.d 2).order ≤
              max (N.d 0).order (max (N.d 3).order (N.d 1).order); omega)
        (by change (N.d 1).order ≤ (N.d 3).order; omega)
  by_cases h24_le :
      max (M.d 2).order (M.d 4).order ≤ max (M.d 0).order (max (M.d 1).order (M.d 3).order)
  · exact hstep2 M hnorm hz0 hz1 hz2 hz3 hz4 hn5 huP0 huM0 hvP0 hvM0 hwP0 hwM0 h24_le
  · exact hstep2 (M.chiralSwap.perm (Equiv.swap 2 3)) hnorm
      (by change 1 ≤ (M.d 0).order; exact hz0)
      (by change 1 ≤ (M.d 2).order; exact hz2)
      (by change 1 ≤ (M.d 1).order; exact hz1)
      (by change 1 ≤ (M.d 4).order; exact hz4)
      (by change 1 ≤ (M.d 3).order; exact hz3)
      (by change (M.d 5).order = 0; exact hn5)
      (by change (M.qM 1 - M.qM 0).coeff 0 = 0; exact huM0)
      (by change (M.qP 1 - M.qP 0).coeff 0 = 0; exact huP0)
      (by change (M.qM 3 - M.qM 0).coeff 0 ≠ 0; exact hwM0)
      (by change (M.qP 3 - M.qP 0).coeff 0 = 0; exact hwP0)
      (by change (M.qM 2 - M.qM 0).coeff 0 = 0; exact hvM0)
      (by change (M.qP 2 - M.qP 0).coeff 0 ≠ 0; exact hvP0)
      (by change max (M.d 1).order (M.d 3).order ≤
            max (M.d 0).order (max (M.d 2).order (M.d 4).order); omega)

/-- **Master `5`-Zero Exclusion (`saari_equal_mass.tex:4021–4102`, `0 sorry`):**
No finite-shape `FiniteInertialLaurentModel κ` can have `5` vanishing distances. -/
theorem no_five_zeros [IsAlgClosed κ] (M : FiniteInertialLaurentModel κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (M.d e).order)
    (hmc5 : maskCount (fun e => decide (1 ≤ (M.d e).order)) = 5) : False := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_maskCount_eq_five hmc5
  obtain ⟨M', _, hnorm, _, _, _, hΦ_ord, _, _, _, hΦ_Zrd⟩ :=
    (M.perm σ).exists_normalizedTime
  have hd_eq : ∀ e : Fin 6, (M'.d e).order = ((M.perm σ).d e).order :=
    fun e => by rw [(hΦ_Zrd e).2.2, hΦ_ord]
  have hmask : ∀ e : Fin 6, decide (1 ≤ (M'.d e).order) = decide (e ≠ 5) := fun e => by
    rw [hd_eq e]; exact hσ e
  have hz0 : 1 ≤ (M'.d 0).order := of_decide_eq_true (by rw [hmask 0]; decide)
  have hz1 : 1 ≤ (M'.d 1).order := of_decide_eq_true (by rw [hmask 1]; decide)
  have hz2 : 1 ≤ (M'.d 2).order := of_decide_eq_true (by rw [hmask 2]; decide)
  have hz3 : 1 ≤ (M'.d 3).order := of_decide_eq_true (by rw [hmask 3]; decide)
  have hz4 : 1 ≤ (M'.d 4).order := of_decide_eq_true (by rw [hmask 4]; decide)
  have hn5 : (M'.d 5).order = 0 := by
    have hnot : ¬(1 ≤ (M'.d 5).order) := of_decide_eq_false (by rw [hmask 5]; decide)
    have hf : 0 ≤ (M'.d 5).order := by rw [hd_eq 5, M.perm_d]; exact hfin _
    omega
  -- Circular equality partition on `M'`:
  obtain ⟨_, _, _, hiff⟩ := M'.limiting_circular_invariants
  dsimp only at hiff
  let P0 := fun i : Fin 4 => (M'.qP i).coeff 0
  let M0 := fun i : Fin 4 => (M'.qM i).coeff 0
  have hn5' := (hiff 5 (by omega)).not.mp (by omega)
  have hz0' := (hiff 0 (by omega)).mp hz0
  have hz1' := (hiff 1 (by omega)).mp hz1
  have hz2' := (hiff 2 (by omega)).mp hz2
  have hz3' := (hiff 3 (by omega)).mp hz3
  have hz4' := (hiff 4 (by omega)).mp hz4
  dsimp only [sqDistPair, Matrix.cons_val] at hn5' hz0' hz1' hz2' hz3' hz4'
  push Not at hn5'
  change (P0 3 - P0 2 ≠ 0) ∧ (M0 3 - M0 2 ≠ 0) at hn5'
  change P0 1 - P0 0 = 0 ∨ M0 1 - M0 0 = 0 at hz0'
  change P0 2 - P0 0 = 0 ∨ M0 2 - M0 0 = 0 at hz1'
  change P0 3 - P0 0 = 0 ∨ M0 3 - M0 0 = 0 at hz2'
  change P0 2 - P0 1 = 0 ∨ M0 2 - M0 1 = 0 at hz3'
  change P0 3 - P0 1 = 0 ∨ M0 3 - M0 1 = 0 at hz4'
  rcases hz1' with hP20 | hM20
  · -- `P0 2 = P0 0`: since `P0 3 ≠ P0 2`, `P0 3 ≠ P0 0`, so `M0 3 = M0 0`, and `M0 2 ≠ M0 3 = M0 0`.
    have hP30_ne : P0 3 - P0 0 ≠ 0 := fun h => hn5'.1 (by linear_combination h - hP20)
    have hM30 : M0 3 - M0 0 = 0 := hz2'.resolve_left hP30_ne
    have hM20_ne : M0 2 - M0 0 ≠ 0 := fun h => hn5'.2 (by linear_combination hM30 - h)
    -- Now check body `1` against `{2, 3}`:
    have hP21_M31 : P0 1 - P0 0 = 0 ∧ M0 1 - M0 0 = 0 := by
      rcases hz3' with hP21 | hM21 <;> rcases hz4' with hP31 | hM31
      · exact absurd (by linear_combination hP31 - hP21) hn5'.1
      · exact ⟨by linear_combination hP20 - hP21, by linear_combination hM30 - hM31⟩
      · exfalso
        have hP10_ne : P0 1 - P0 0 ≠ 0 := fun h => hP30_ne (by linear_combination hP31 + h)
        have hM10_ne : M0 1 - M0 0 ≠ 0 := fun h => hM20_ne (by linear_combination hM21 + h)
        exact hz0'.elim hP10_ne hM10_ne
      · exact absurd (by linear_combination hM31 - hM21) hn5'.2
    -- Apply `no_canonical_five_zeros_oriented` to `M'.chiralSwap`:
    exact M'.chiralSwap.no_canonical_five_zeros_oriented hnorm hz0 hz1 hz2 hz3 hz4 hn5
      (by change M0 1 - M0 0 = 0; rw [← HahnSeries.coeff_sub]; exact hP21_M31.2)
      (by change P0 1 - P0 0 = 0; rw [← HahnSeries.coeff_sub]; exact hP21_M31.1)
      (by change (M'.qM 2 - M'.qM 0).coeff 0 ≠ 0; rw [HahnSeries.coeff_sub]; exact hM20_ne)
      (by change (M'.qP 2 - M'.qP 0).coeff 0 = 0; rw [HahnSeries.coeff_sub]; exact hP20)
      (by change (M'.qM 3 - M'.qM 0).coeff 0 = 0; rw [HahnSeries.coeff_sub]; exact hM30)
      (by change (M'.qP 3 - M'.qP 0).coeff 0 ≠ 0; rw [HahnSeries.coeff_sub]; exact hP30_ne)
  · -- `M0 2 = M0 0`: since `M0 3 ≠ M0 2`, `M0 3 ≠ M0 0`, so `P0 3 = P0 0`, and `P0 2 ≠ P0 3 = P0 0`.
    have hM30_ne : M0 3 - M0 0 ≠ 0 := fun h => hn5'.2 (by linear_combination h - hM20)
    have hP30 : P0 3 - P0 0 = 0 := hz2'.resolve_right hM30_ne
    have hP20_ne : P0 2 - P0 0 ≠ 0 := fun h => hn5'.1 (by linear_combination hP30 - h)
    have hP10_M10 : P0 1 - P0 0 = 0 ∧ M0 1 - M0 0 = 0 := by
      rcases hz3' with hP21 | hM21 <;> rcases hz4' with hP31 | hM31
      · exact absurd (by linear_combination hP31 - hP21) hn5'.1
      · exfalso
        have hP10_ne : P0 1 - P0 0 ≠ 0 := fun h => hP20_ne (by linear_combination hP21 + h)
        have hM10_ne : M0 1 - M0 0 ≠ 0 := fun h => hM30_ne (by linear_combination hM31 + h)
        exact hz0'.elim hP10_ne hM10_ne
      · exact ⟨by linear_combination hP30 - hP31, by linear_combination hM20 - hM21⟩
      · exact absurd (by linear_combination hM31 - hM21) hn5'.2
    exact M'.no_canonical_five_zeros_oriented hnorm hz0 hz1 hz2 hz3 hz4 hn5
      (by rw [HahnSeries.coeff_sub]; exact hP10_M10.1)
      (by rw [HahnSeries.coeff_sub]; exact hP10_M10.2)
      (by rw [HahnSeries.coeff_sub]; exact hP20_ne)
      (by rw [HahnSeries.coeff_sub]; exact hM20)
      (by rw [HahnSeries.coeff_sub]; exact hP30)
      (by rw [HahnSeries.coeff_sub]; exact hM30_ne)

end FiveZeros

/-! ## 3. Reduction of `3` Vanishing Distances to `k = 1` Normalized True Triple or Order-`1/2` Nontrue Triangle (`0 sorry`) -/

/-- Helper transferring `(q j - q i).order = k * c` across `exists_deflatedTime` (`0 sorry`). -/
private lemma order_sub_of_coeff_mul_eq {κ : Type*} [Field κ] {f0 f : LaurentSeries κ} {k c : ℤ}
    (hk : 1 ≤ k)
    (hf_ne : f ≠ 0) (hf_ord : f.order = k * c)
    (hc_eq : ∀ n : ℤ, f0.coeff n = f.coeff (k * n)) :
    f0 ≠ 0 ∧ f0.order = c := by
  have hf_ge : (((k * c : ℤ)) : WithTop ℤ) ≤ f.orderTop := by
    rw [← hf_ord, ← HahnSeries.order_eq_orderTop_of_ne_zero hf_ne]
  have hf0_ge : ((c : ℤ) : WithTop ℤ) ≤ f0.orderTop := by
    rw [le_orderTop_iff_coeff_eq_zero]
    intro n hn
    rw [hc_eq n]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (mul_lt_mul_of_pos_left hn (by omega : (0 : ℤ) < k))).trans_le hf_ge)
  have hf0_c : f0.coeff c ≠ 0 := by
    rw [hc_eq c, ← hf_ord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf_ne
  exact order_eq_iff_orderTop_and_coeff.mpr ⟨hf0_ge, hf0_c⟩

/-- Reconstructs `(q i).coeff l = 0` for all `i : Fin 4` from `∑ i, q i = 0` and
`(q 3).coeff l = (q 1 - q 0).coeff l = (q 2 - q 0).coeff l = 0` (`0 sorry`). -/
private lemma q_coeff_zero_of_rel_zero {κ : Type*} [Field κ] [CharZero κ]
    {q : Fin 4 → LaurentSeries κ}
    (hsum : (∑ i : Fin 4, q i) = 0) {l : ℤ}
    (h3 : (q 3).coeff l = 0) (hu : (q 1 - q 0).coeff l = 0) (hv : (q 2 - q 0).coeff l = 0) :
    ∀ i : Fin 4, (q i).coeff l = 0 := by
  have hs := congrArg (fun f : LaurentSeries κ => f.coeff l) hsum
  rw [Fin.sum_univ_four] at hs
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hs
  rw [HahnSeries.coeff_sub] at hu hv
  have h0 : (q 0).coeff l = 0 := by
    apply mul_left_cancel₀ (by norm_num : (3 : κ) ≠ 0)
    linear_combination hs - hu - hv - h3
  intro i
  fin_cases i
  · exact h0
  · change (q 1).coeff l = 0; linear_combination hu + h0
  · change (q 2).coeff l = 0; linear_combination hv + h0
  · exact h3

section ThreeZeros

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ]

/-- Helper for order-`0` exterior edges: if `(M.d e).order = 0` and all `M.qP i, M.qM i` vanish
below `N` off multiples of `k`, then `0 ≤ ((M.r e)^3).orderTop` and `((M.r e)^3)` vanishes below `N`
off multiples of `k` (`0 sorry`). -/
private lemma r_pow3_order0_van_below (M : FiniteInertialLaurentModel κ)
    {e : Fin 6} (he0 : (M.d e).order = 0) {k N : ℤ}
    (hqP_v : ∀ (i : Fin 4) (l : ℤ), l < N → ¬(k ∣ l) → (M.qP i).coeff l = 0)
    (hqM_v : ∀ (i : Fin 4) (l : ℤ), l < N → ¬(k ∣ l) → (M.qM i).coeff l = 0) :
    (((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
    (∀ l : ℤ, l < N → ¬(k ∣ l) → ((M.r e) ^ 3).coeff l = 0) := by
  have hr_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
        (M.order_r_and_coeff e).1, he0, neg_zero]
  have hr3_ge : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := by
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr_ge hr_ge
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr_ge
  let κe : κ := (M.r e).coeff 0
  have hκe_ne : κe ≠ 0 := by
    dsimp only [κe]
    have ho : (M.r e).order = 0 := by rw [(M.order_r_and_coeff e).1, he0, neg_zero]
    rw [← ho]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
  let δ : LaurentSeries κ := HahnSeries.C (κe ^ 2) * M.ZL e - 1
  let ρ : LaurentSeries κ := HahnSeries.C (κe⁻¹) * M.r e - 1
  have hZ_ge : ((0 : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e),
        (M.order_ZL_and_coeff e).1, he0, mul_zero]
  have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
    rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
  have hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δ.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + 0)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hZ_ge)) h1_nn) ?_
    have hZc0 : (M.ZL e).coeff 0 = (κe⁻¹) ^ 2 := by
      have hc := (M.order_ZL_and_coeff e).2; rwa [he0, mul_zero, neg_zero] at hc
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hZc0,
        ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
        ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
        HahnSeries.coeff_single_same, sub_self]
  have hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρ.orderTop := by
    refine succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge
        ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + 0)).trans
          (orderTop_mul_ge (orderTop_C_nonneg _) hr_ge)) h1_nn) ?_
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    change κe⁻¹ * κe - (1 : LaurentSeries κ).coeff 0 = 0
    rw [inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
        HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  have hrel : (1 + δ) * (1 + ρ) ^ 2 = 1 := by
    dsimp only [δ, ρ]
    have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
    have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
    calc (1 + (HahnSeries.C (κe ^ 2) * M.ZL e - 1)) * (1 + (HahnSeries.C κe⁻¹ * M.r e - 1)) ^ 2
        = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) * (M.ZL e * (M.r e) ^ 2) := by ring
      _ = 1 := by rw [h1, hZr, mul_one]
  have hZ_v : ∀ l : ℤ, l < N → ¬(k ∣ l) → (M.ZL e).coeff l = 0 := by
    rw [M.ZL_eq_qP_sub_mul_qM_sub e]
    let i := (sqDistPair e).1; let j := (sqDistPair e).2
    exact coeff_mul_eq_zero_of_not_dvd_below
      (orderTop_sub_ge (M.qP_orderTop_nonneg j) (M.qP_orderTop_nonneg i))
      (orderTop_sub_ge (M.qM_orderTop_nonneg j) (M.qM_orderTop_nonneg i))
      (fun l hl hndl => by rw [HahnSeries.coeff_sub, hqP_v j l hl hndl, hqP_v i l hl hndl, sub_zero])
      (fun l hl hndl => by rw [HahnSeries.coeff_sub, hqM_v j l hl hndl, hqM_v i l hl hndl, sub_zero])
  have hδ_v : ∀ l : ℤ, l < N → ¬(k ∣ l) → δ.coeff l = 0 := fun l hl hndl => by
    have hl0 : l ≠ 0 := fun h0 => hndl (by rw [h0]; exact dvd_zero k)
    dsimp only [δ]
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        hZ_v l hl hndl, mul_zero, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hl0, sub_zero]
  obtain ⟨_, h1p3_v⟩ := coeff_inv_sqrt_eq_zero_of_not_dvd_below hδ1 hρ1 hrel hδ_v
  have hr3_rew : (M.r e) ^ 3 = HahnSeries.C (κe ^ 3) * (1 + ρ) ^ 3 := by
    have hr_rew : M.r e = HahnSeries.C κe * (1 + ρ) := by
      dsimp only [ρ]; rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκe_ne, map_one, one_mul]
    rw [hr_rew, mul_pow, ← map_pow]
  refine ⟨hr3_ge, fun l hl hndl => ?_⟩
  rw [hr3_rew, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, h1p3_v l hl hndl, mul_zero]

/-- Helper splitting both `+` and `-` Newton equations on `{0, 1, 2}` when exterior edges `{2, 4, 5}`
have order `0` (`0 sorry`). -/
private lemma tri_newton_split_pm (N : FiniteInertialLaurentModel κ)
    (gn2 : (N.d 2).order = 0) (gn4 : (N.d 4).order = 0) (gn5 : (N.d 5).order = 0) :
    ∃ EuP EvP EuM EvM : LaurentSeries κ,
      (((0 : ℤ) : WithTop ℤ) ≤ EuP.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EvP.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EuM.orderTop) ∧
      (((0 : ℤ) : WithTop ℤ) ≤ EvM.orderTop) ∧
      N.Dt (N.Dt (N.qP 1 - N.qP 0)) =
        -2 * (N.r 0) ^ 3 * (N.qP 1 - N.qP 0) - (N.r 1) ^ 3 * (N.qP 2 - N.qP 0) +
          (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EuP ∧
      N.Dt (N.Dt (N.qP 2 - N.qP 0)) =
        -(N.r 0) ^ 3 * (N.qP 1 - N.qP 0) - 2 * (N.r 1) ^ 3 * (N.qP 2 - N.qP 0) -
          (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EvP ∧
      N.Dt (N.Dt (N.qM 1 - N.qM 0)) =
        -2 * (N.r 0) ^ 3 * (N.qM 1 - N.qM 0) - (N.r 1) ^ 3 * (N.qM 2 - N.qM 0) +
          (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EuM ∧
      N.Dt (N.Dt (N.qM 2 - N.qM 0)) =
        -(N.r 0) ^ 3 * (N.qM 1 - N.qM 0) - 2 * (N.r 1) ^ 3 * (N.qM 2 - N.qM 0) -
          (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EvM := by
  have hr_ext_nn : ∀ e ∈ ({2, 4, 5} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((N.r e) ^ 3).orderTop := by
    intro e he
    have he0 : (N.d e).order = 0 := by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact gn2
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact gn4
        · rcases Finset.mem_singleton.mp he with rfl; exact gn5
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (N.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero e),
          (N.order_r_and_coeff e).1, he0, neg_zero]
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((N.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    rw [show (N.r e) ^ 3 = (N.r e) ^ 2 * N.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      (∀ i : Fin 4, N.Dt (N.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (N.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        N.Dt (N.Dt (q 1 - q 0)) =
          -2 * (N.r 0) ^ 3 * (q 1 - q 0) - (N.r 1) ^ 3 * (q 2 - q 0) +
            (N.r 3) ^ 3 * (q 2 - q 1) + Eu ∧
        N.Dt (N.Dt (q 2 - q 0)) =
          -(N.r 0) ^ 3 * (q 1 - q 0) - 2 * (N.r 1) ^ 3 * (q 2 - q 0) -
            (N.r 3) ^ 3 * (q 2 - q 1) + Ev := by
    intro q hq hNw
    have h0 := hNw 0; have h1 := hNw 1; have h2 := hNw 2
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_23] at h0 h1 h2
    change N.Dt (N.Dt (q 0)) = _ at h0
    change N.Dt (N.Dt (q 1)) = _ at h1
    change N.Dt (N.Dt (q 2)) = _ at h2
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 4, 5} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((N.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_ext_nn e he) (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(N.r 4) ^ 3 * (q 3 - q 1) - (N.r 2) ^ 3 * (q 3 - q 0),
      (N.r 5) ^ 3 * (q 3 - q 2) - (N.r 2) ^ 3 * (q 3 - q 0),
      orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (hterm 5 (by decide) 3 2) (hterm 2 (by decide) 3 0),
      by rw [N.Dt_sub, N.Dt_sub, h1, h0]; ring,
      by rw [N.Dt_sub, N.Dt_sub, h2, h0]; ring⟩
  obtain ⟨EuP, EvP, hEuP, hEvP, hNP_u, hNP_v⟩ := hNewt N.qP N.qP_orderTop_nonneg N.hNewton_plus
  obtain ⟨EuM, EvM, hEuM, hEvM, hNM_u, hNM_v⟩ := hNewt N.qM N.qM_orderTop_nonneg N.hNewton_minus
  exact ⟨EuP, EvP, EuM, EvM, hEuP, hEvP, hEuM, hEvM, hNP_u, hNP_v, hNM_u, hNM_v⟩

set_option maxHeartbeats 600000 in
/-- Step A1 of True Triple reduction: in a normalized True Triple on `{0, 1, 3}`
(`{2, 4, 5}` order `0`, all circular differences on `{0, 1, 2}` vanish at `z = 0`),
all three vanishing edge orders coincide (`s 0 = s 1 ∧ s 1 = s 3`,
`saari_equal_mass.tex:3460–3476`, `0 sorry`). -/
private lemma true_triple_equal_edge_orders (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0) (hvP0 : (M.qP 2 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0) (hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0) :
    (M.d 0).order = (M.d 1).order ∧ (M.d 1).order = (M.d 3).order := by
  -- Core contradiction when `s 0 = s 1 > s 3`:
  have hkill_two_max : ∀ (N : FiniteInertialLaurentModel κ),
      N.IsNormalizedTime →
      1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → (N.d 2).order = 0 →
      1 ≤ (N.d 3).order → (N.d 4).order = 0 → (N.d 5).order = 0 →
      (N.qP 1 - N.qP 0).coeff 0 = 0 → (N.qP 2 - N.qP 0).coeff 0 = 0 →
      (N.qM 1 - N.qM 0).coeff 0 = 0 → (N.qM 2 - N.qM 0).coeff 0 = 0 →
      (N.d 0).order = (N.d 1).order → (N.d 3).order < (N.d 0).order → False := by
    -- Further assume `(N.qP 1 - N.qP 0).order ≤ (N.qP 2 - N.qP 0).order` via `Equiv.swap 1 2`:
    have hkill_ord : ∀ (N : FiniteInertialLaurentModel κ),
        N.IsNormalizedTime →
        1 ≤ (N.d 0).order → 1 ≤ (N.d 1).order → (N.d 2).order = 0 →
        1 ≤ (N.d 3).order → (N.d 4).order = 0 → (N.d 5).order = 0 →
        (N.qP 1 - N.qP 0).coeff 0 = 0 → (N.qP 2 - N.qP 0).coeff 0 = 0 →
        (N.qM 1 - N.qM 0).coeff 0 = 0 → (N.qM 2 - N.qM 0).coeff 0 = 0 →
        (N.d 0).order = (N.d 1).order → (N.d 3).order < (N.d 0).order →
        (N.qP 1 - N.qP 0).order ≤ (N.qP 2 - N.qP 0).order → False := by
      intro N hnN g0 g1 gn2 g3 gn4 gn5 guP gvP guM gvM hs01 hs3_lt ha01_le
      obtain ⟨EuP, EvP, EuM, EvM, hEuP, hEvP, hEuM, hEvM, hNP_u, hNP_v, hNM_u, hNM_v⟩ :=
        N.tri_newton_split_pm gn2 gn4 gn5
      let s := (N.d 0).order
      let s3 := (N.d 3).order
      let uP := N.qP 1 - N.qP 0; let uM := N.qM 1 - N.qM 0
      let vP := N.qP 2 - N.qP 0; let vM := N.qM 2 - N.qM 0
      have hu_prod : uP * uM = N.ZL 0 := (N.ZL_eq_qP_sub_mul_qM_sub 0).symm
      have hv_prod : vP * vM = N.ZL 1 := (N.ZL_eq_qP_sub_mul_qM_sub 1).symm
      have hw_prod : (vP - uP) * (vM - uM) = N.ZL 3 := by
        rw [N.ZL_eq_qP_sub_mul_qM_sub 3]; dsimp only [sqDistPair, Matrix.cons_val, uP, uM, vP, vM]; ring
      have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact N.ZL_ne_zero 0 hu_prod.symm
      have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact N.ZL_ne_zero 0 hu_prod.symm
      have hvP_ne : vP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv_prod; exact N.ZL_ne_zero 1 hv_prod.symm
      have hvM_ne : vM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv_prod; exact N.ZL_ne_zero 1 hv_prod.symm
      have hwP_ne : vP - uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hw_prod; exact N.ZL_ne_zero 3 hw_prod.symm
      have hwM_ne : vM - uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hw_prod; exact N.ZL_ne_zero 3 hw_prod.symm
      let a0 := uP.order; let b0 := uM.order
      let a1 := vP.order; let b1 := vM.order
      let a3 := (vP - uP).order; let b3 := (vM - uM).order
      have ha0_pos : 1 ≤ a0 := by
        have h := succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge (N.qP_orderTop_nonneg 1) (N.qP_orderTop_nonneg 0)) guP
        dsimp only [a0]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at h
      have hb0_pos : 1 ≤ b0 := by
        have h := succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge (N.qM_orderTop_nonneg 1) (N.qM_orderTop_nonneg 0)) guM
        dsimp only [b0]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at h
      have ha1_pos : 1 ≤ a1 := by
        have h := succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge (N.qP_orderTop_nonneg 2) (N.qP_orderTop_nonneg 0)) gvP
        dsimp only [a1]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne, WithTop.coe_le_coe] at h
      have hb1_pos : 1 ≤ b1 := by
        have h := succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge (N.qM_orderTop_nonneg 2) (N.qM_orderTop_nonneg 0)) gvM
        dsimp only [b1]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne, WithTop.coe_le_coe] at h
      have hab0 : a0 + b0 = 2 * s := by
        have ho := congrArg HahnSeries.orderTop hu_prod
        rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero (N.ZL_ne_zero 0),
            (N.order_ZL_and_coeff 0).1, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
      have hab1 : a1 + b1 = 2 * s := by
        have ho := congrArg HahnSeries.orderTop hv_prod
        rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero (N.ZL_ne_zero 1),
            (N.order_ZL_and_coeff 1).1, ← hs01, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
      have hab3 : a3 + b3 = 2 * s3 := by
        have ho := congrArg HahnSeries.orderTop hw_prod
        rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hwP_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero hwM_ne,
            ← HahnSeries.order_eq_orderTop_of_ne_zero (N.ZL_ne_zero 3),
            (N.order_ZL_and_coeff 3).1, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
      have huP_ge : ((a0 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
        dsimp only [a0]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
      have hvP_ge : ((a1 : ℤ) : WithTop ℤ) ≤ vP.orderTop := by
        dsimp only [a1]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne]
      have hwP_ge : ((a3 : ℤ) : WithTop ℤ) ≤ (vP - uP).orderTop := by
        dsimp only [a3]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hwP_ne]
      have huM_ge : ((b0 : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
        dsimp only [b0]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
      have hvM_ge : ((b1 : ℤ) : WithTop ℤ) ≤ vM.orderTop := by
        dsimp only [b1]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne]
      have hwM_ge : ((b3 : ℤ) : WithTop ℤ) ≤ (vM - uM).orderTop := by
        dsimp only [b3]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hwM_ne]
      have ha3_ge_min : min a0 a1 ≤ a3 := by
        have h := orderTop_sub_ge
          ((WithTop.coe_le_coe.mpr (min_le_right a0 a1)).trans hvP_ge)
          ((WithTop.coe_le_coe.mpr (min_le_left a0 a1)).trans huP_ge)
        dsimp only [a3]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hwP_ne, WithTop.coe_le_coe] at h
      have hb3_ge_min : min b0 b1 ≤ b3 := by
        have h := orderTop_sub_ge
          ((WithTop.coe_le_coe.mpr (min_le_right b0 b1)).trans hvM_ge)
          ((WithTop.coe_le_coe.mpr (min_le_left b0 b1)).trans huM_ge)
        dsimp only [b3]; rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hwM_ne, WithTop.coe_le_coe] at h
      -- `a0 = a1` is impossible because `a3 ≥ a0` and `b3 ≥ b0` would give `2 * s3 ≥ 2 * s`:
      have ha0_lt_a1 : a0 < a1 := by
        change a0 ≤ a1 at ha01_le
        change s3 < s at hs3_lt
        omega
      have hb1_lt_b0 : b1 < b0 := by omega
      have ha3_ge : a0 ≤ a3 := by omega
      have hb3_ge : b1 ≤ b3 := by omega
      have hr_pow3 : ∀ e : Fin 6,
          (((-3 * (N.d e).order : ℤ) : WithTop ℤ) ≤ ((N.r e) ^ 3).orderTop) ∧
          ((N.r e) ^ 3).coeff (-3 * (N.d e).order) = ((N.r e).coeff (-(N.d e).order)) ^ 3 := by
        intro e
        let se := (N.d e).order
        have h1 : ((-se : ℤ) : WithTop ℤ) ≤ (N.r e).orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (N.r_ne_zero e), (N.order_r_and_coeff e).1]
        have h2 : ((-2 * se : ℤ) : WithTop ℤ) ≤ ((N.r e) ^ 2).orderTop := by
          rw [sq, show (-2 * se : ℤ) = -se + -se by omega]; exact orderTop_mul_ge h1 h1
        have h2c : ((N.r e) ^ 2).coeff (-2 * se) = ((N.r e).coeff (-se)) ^ 2 := by
          have hcm := coeff_mul_at_sum_orderTop h1 h1
          rw [← sq, ← sq, show (-se + -se : ℤ) = -2 * se by omega] at hcm; exact hcm
        refine ⟨?_, ?_⟩
        · rw [show (N.r e) ^ 3 = (N.r e) ^ 2 * N.r e by ring,
              show (-3 * se : ℤ) = -2 * se + -se by omega]
          exact orderTop_mul_ge h2 h1
        · have hcm := coeff_mul_at_sum_orderTop h2 h1
          rw [show (N.r e) ^ 2 * N.r e = (N.r e) ^ 3 by ring,
              show (-2 * se + -se : ℤ) = -3 * se by omega, h2c] at hcm
          rw [hcm]; ring
      have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
        rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
            map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
      let κ0 : κ := (N.r 0).coeff (-s)
      let κ1 : κ := (N.r 1).coeff (-s)
      have hκ0_ne : κ0 ≠ 0 := by
        dsimp only [κ0, s]; rw [← (N.order_r_and_coeff 0).1]
        exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero 0)
      have hκ1_ne : κ1 ≠ 0 := by
        dsimp only [κ1, s]; rw [hs01, ← (N.order_r_and_coeff 1).1]
        exact HahnSeries.coeff_order_eq_zero.not.mpr (N.r_ne_zero 1)
      have hr1_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((N.r 1) ^ 3).orderTop := by
        have h := (hr_pow3 1).1; rwa [← hs01] at h
      have hr1_c : ((N.r 1) ^ 3).coeff (-3 * s) = κ1 ^ 3 := by
        have h := (hr_pow3 1).2; rwa [← hs01] at h
      -- Both `Dt^2 uP` and `Dt^2 vP` have exact order `-3 * s + a0`:
      have hDt_uP : (N.Dt (N.Dt uP)).order = -3 * s + a0 ∧
          ((-3 * s + a0 : ℤ) : WithTop ℤ) ≤ (N.Dt (N.Dt uP)).orderTop ∧
          (N.Dt (N.Dt uP)).coeff (-3 * s + a0) ≠ 0 := by
        have hrem : ((-3 * s + a0 + 1 : ℤ) : WithTop ℤ) ≤
            (-(N.r 1) ^ 3 * vP + (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EuP).orderTop := by
          refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
            ((WithTop.coe_le_coe.mpr (by omega : -3 * s + a0 + 1 ≤ 0)).trans hEuP)
          · rw [orderTop_neg_mul_eq]
            exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + a0 + 1 ≤ -3 * s + a1)).trans
              (orderTop_mul_ge hr1_ge hvP_ge)
          · rw [show N.qP 2 - N.qP 1 = vP - uP by dsimp only [vP, uP]; ring]
            exact (WithTop.coe_le_coe.mpr (by dsimp only [s, s3] at hab0 hab1 hab3 ⊢; omega :
                -3 * s + a0 + 1 ≤ -3 * s3 + a3)).trans
              (orderTop_mul_ge (hr_pow3 3).1 hwP_ge)
        have hdom_ge : ((-3 * s + a0 : ℤ) : WithTop ℤ) ≤ (-2 * (N.r 0) ^ 3 * uP).orderTop := by
          rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + a0 ≤ (0 + -3 * s) + a0)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huP_ge)
        have hdom_c : (-2 * (N.r 0) ^ 3 * uP).coeff (-3 * s + a0) = -2 * κ0 ^ 3 * uP.coeff a0 := by
          rw [hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huP_ge
          rw [(hr_pow3 0).2] at hcm; rw [hcm]; ring
        have hrew : N.Dt (N.Dt uP) = -2 * (N.r 0) ^ 3 * uP +
            (-(N.r 1) ^ 3 * vP + (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EuP) := by
          dsimp only [uP, vP] at hNP_u ⊢; rw [hNP_u]; ring
        have hge : ((-3 * s + a0 : ℤ) : WithTop ℤ) ≤ (N.Dt (N.Dt uP)).orderTop := by
          rw [hrew]; exact orderTop_add_ge hdom_ge
            ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
        have hc : (N.Dt (N.Dt uP)).coeff (-3 * s + a0) ≠ 0 := by
          rw [hrew, HahnSeries.coeff_add, hdom_c,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ0_ne))
            (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne)
        exact ⟨(order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2, hge, hc⟩
      have hDt_vP : (N.Dt (N.Dt vP)).order = -3 * s + a0 ∧
          (N.Dt (N.Dt vP)).coeff (-3 * s + a0) ≠ 0 := by
        have hrem : ((-3 * s + a0 + 1 : ℤ) : WithTop ℤ) ≤
            (-2 * (N.r 1) ^ 3 * vP - (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EvP).orderTop := by
          refine orderTop_add_ge (orderTop_sub_ge ?_ ?_)
            ((WithTop.coe_le_coe.mpr (by omega : -3 * s + a0 + 1 ≤ 0)).trans hEvP)
          · rw [hneg2]
            exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + a0 + 1 ≤ (0 + -3 * s) + a1)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvP_ge)
          · rw [show N.qP 2 - N.qP 1 = vP - uP by dsimp only [vP, uP]; ring]
            exact (WithTop.coe_le_coe.mpr (by dsimp only [s, s3] at hab0 hab1 hab3 ⊢; omega :
                -3 * s + a0 + 1 ≤ -3 * s3 + a3)).trans
              (orderTop_mul_ge (hr_pow3 3).1 hwP_ge)
        have hdom_ge : ((-3 * s + a0 : ℤ) : WithTop ℤ) ≤ (-(N.r 0) ^ 3 * uP).orderTop := by
          rw [orderTop_neg_mul_eq]; exact orderTop_mul_ge (hr_pow3 0).1 huP_ge
        have hdom_c : (-(N.r 0) ^ 3 * uP).coeff (-3 * s + a0) = -κ0 ^ 3 * uP.coeff a0 := by
          rw [coeff_neg_mul]
          have hcm := coeff_mul_at_sum_orderTop (hr_pow3 0).1 huP_ge
          rw [(hr_pow3 0).2] at hcm; rw [hcm]; ring
        have hrew : N.Dt (N.Dt vP) = -(N.r 0) ^ 3 * uP +
            (-2 * (N.r 1) ^ 3 * vP - (N.r 3) ^ 3 * (N.qP 2 - N.qP 1) + EvP) := by
          dsimp only [uP, vP] at hNP_v ⊢; rw [hNP_v]; ring
        have hge : ((-3 * s + a0 : ℤ) : WithTop ℤ) ≤ (N.Dt (N.Dt vP)).orderTop := by
          rw [hrew]; exact orderTop_add_ge hdom_ge
            ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
        have hc : (N.Dt (N.Dt vP)).coeff (-3 * s + a0) ≠ 0 := by
          rw [hrew, HahnSeries.coeff_add, hdom_c,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
          exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hκ0_ne))
            (HahnSeries.coeff_order_eq_zero.not.mpr huP_ne)
        exact ⟨(order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2, hc⟩
      -- Deduce `a0 = N.m_t` (`a0 < a1` prevents both `a0, a1 ≠ N.m_t` and `a1 = N.m_t`):
      have ha0_mt : a0 = N.m_t := by
        by_contra hne
        have hu_ord := (hnN.order_Dt_sq_of_ne_m_t huP_ne (by omega) hne).2.1
        change (N.Dt (N.Dt uP)).order = a0 - 2 * N.m_t at hu_ord
        have hv_ge := (hnN.orderTop_Dt_sq_and_coeff hvP_ge).1
        exact hDt_vP.2 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * s + a0 < a1 - 2 * N.m_t)).trans_le hv_ge))
      -- Symmetrically on `Dt^2 vM` and `Dt^2 uM` (`b1 < b0`), deduce `b1 = N.m_t`:
      have hDt_vM : (N.Dt (N.Dt vM)).order = -3 * s + b1 ∧
          (N.Dt (N.Dt vM)).coeff (-3 * s + b1) ≠ 0 := by
        have hrem : ((-3 * s + b1 + 1 : ℤ) : WithTop ℤ) ≤
            (-(N.r 0) ^ 3 * uM - (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EvM).orderTop := by
          refine orderTop_add_ge (orderTop_sub_ge ?_ ?_)
            ((WithTop.coe_le_coe.mpr (by omega : -3 * s + b1 + 1 ≤ 0)).trans hEvM)
          · rw [orderTop_neg_mul_eq]
            exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + b1 + 1 ≤ -3 * s + b0)).trans
              (orderTop_mul_ge (hr_pow3 0).1 huM_ge)
          · rw [show N.qM 2 - N.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
            exact (WithTop.coe_le_coe.mpr (by dsimp only [s, s3] at hab0 hab1 hab3 ⊢; omega :
                -3 * s + b1 + 1 ≤ -3 * s3 + b3)).trans
              (orderTop_mul_ge (hr_pow3 3).1 hwM_ge)
        have hdom_ge : ((-3 * s + b1 : ℤ) : WithTop ℤ) ≤ (-2 * (N.r 1) ^ 3 * vM).orderTop := by
          rw [hneg2]
          exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + b1 ≤ (0 + -3 * s) + b1)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) hr1_ge) hvM_ge)
        have hdom_c : (-2 * (N.r 1) ^ 3 * vM).coeff (-3 * s + b1) = -2 * κ1 ^ 3 * vM.coeff b1 := by
          rw [hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
          have hcm := coeff_mul_at_sum_orderTop hr1_ge hvM_ge
          rw [hr1_c] at hcm; rw [hcm]; ring
        have hrew : N.Dt (N.Dt vM) = -2 * (N.r 1) ^ 3 * vM +
            (-(N.r 0) ^ 3 * uM - (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EvM) := by
          dsimp only [uM, vM] at hNM_v ⊢; rw [hNM_v]; ring
        have hge : ((-3 * s + b1 : ℤ) : WithTop ℤ) ≤ (N.Dt (N.Dt vM)).orderTop := by
          rw [hrew]; exact orderTop_add_ge hdom_ge
            ((WithTop.coe_le_coe.mpr (by omega)).trans hrem)
        have hc : (N.Dt (N.Dt vM)).coeff (-3 * s + b1) ≠ 0 := by
          rw [hrew, HahnSeries.coeff_add, hdom_c,
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ1_ne))
            (HahnSeries.coeff_order_eq_zero.not.mpr hvM_ne)
        exact ⟨(order_eq_iff_orderTop_and_coeff.mpr ⟨hge, hc⟩).2, hc⟩
      have hDt_uM_ne : (N.Dt (N.Dt uM)).coeff (-3 * s + b1) ≠ 0 := by
        have hrem : ((-3 * s + b1 + 1 : ℤ) : WithTop ℤ) ≤
            (-2 * (N.r 0) ^ 3 * uM + (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EuM).orderTop := by
          refine orderTop_add_ge (orderTop_add_ge ?_ ?_)
            ((WithTop.coe_le_coe.mpr (by omega : -3 * s + b1 + 1 ≤ 0)).trans hEuM)
          · rw [hneg2]
            exact (WithTop.coe_le_coe.mpr (by omega : -3 * s + b1 + 1 ≤ (0 + -3 * s) + b0)).trans
              (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) (hr_pow3 0).1) huM_ge)
          · rw [show N.qM 2 - N.qM 1 = vM - uM by dsimp only [vM, uM]; ring]
            exact (WithTop.coe_le_coe.mpr (by dsimp only [s, s3] at hab0 hab1 hab3 ⊢; omega :
                -3 * s + b1 + 1 ≤ -3 * s3 + b3)).trans
              (orderTop_mul_ge (hr_pow3 3).1 hwM_ge)
        have hdom_c : (-(N.r 1) ^ 3 * vM).coeff (-3 * s + b1) = -κ1 ^ 3 * vM.coeff b1 := by
          rw [coeff_neg_mul]
          have hcm := coeff_mul_at_sum_orderTop hr1_ge hvM_ge
          rw [hr1_c] at hcm; rw [hcm]; ring
        have hrew : N.Dt (N.Dt uM) = -(N.r 1) ^ 3 * vM +
            (-2 * (N.r 0) ^ 3 * uM + (N.r 3) ^ 3 * (N.qM 2 - N.qM 1) + EuM) := by
          dsimp only [uM, vM] at hNM_u ⊢; rw [hNM_u]; ring
        rw [hrew, HahnSeries.coeff_add, hdom_c,
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hrem), add_zero]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hκ1_ne))
          (HahnSeries.coeff_order_eq_zero.not.mpr hvM_ne)
      have hb1_mt : b1 = N.m_t := by
        by_contra hne
        have hv_ord := (hnN.order_Dt_sq_of_ne_m_t hvM_ne (by omega) hne).2.1
        change (N.Dt (N.Dt vM)).order = b1 - 2 * N.m_t at hv_ord
        have hu_ge := (hnN.orderTop_Dt_sq_and_coeff huM_ge).1
        exact hDt_uM_ne (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * s + b1 < b0 - 2 * N.m_t)).trans_le hu_ge))
      -- Now `a0 = N.m_t` and `b1 = N.m_t`, so `2 * s = a1 + b1 > 2 * N.m_t → s > N.m_t`,
      -- contradicting `1 - N.m_t ≤ (Dt^2 uP).orderTop` (`-3 * s + a0 < 1 - N.m_t`)!
      have hs_gt_mt : N.m_t < s := by omega
      have huP_Dt_ge := hnN.orderTop_Dt_sq_of_ge_m_t' (by rwa [← ha0_mt])
      exact hDt_uP.2.2 (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -3 * s + a0 < 1 - N.m_t)).trans_le huP_Dt_ge))
    intro N hnN g0 g1 gn2 g3 gn4 gn5 guP gvP guM gvM hs01 hs3_lt
    by_cases hle : (N.qP 1 - N.qP 0).order ≤ (N.qP 2 - N.qP 0).order
    · exact hkill_ord N hnN g0 g1 gn2 g3 gn4 gn5 guP gvP guM gvM hs01 hs3_lt hle
    · exact hkill_ord (N.perm (Equiv.swap 1 2)) hnN
        (by change 1 ≤ (N.d 1).order; exact g1)
        (by change 1 ≤ (N.d 0).order; exact g0)
        (by change (N.d 2).order = 0; exact gn2)
        (by change 1 ≤ (N.d 3).order; exact g3)
        (by change (N.d 5).order = 0; exact gn5)
        (by change (N.d 4).order = 0; exact gn4)
        (by change (N.qP 2 - N.qP 0).coeff 0 = 0; exact gvP)
        (by change (N.qP 1 - N.qP 0).coeff 0 = 0; exact guP)
        (by change (N.qM 2 - N.qM 0).coeff 0 = 0; exact gvM)
        (by change (N.qM 1 - N.qM 0).coeff 0 = 0; exact guM)
        (by change (N.d 1).order = (N.d 0).order; exact hs01.symm)
        (by change (N.d 3).order < (N.d 1).order; omega)
        (by change (N.qP 2 - N.qP 0).order ≤ (N.qP 1 - N.qP 0).order; omega)
  -- Now conclude `(M.d 0).order = (M.d 1).order ∧ (M.d 1).order = (M.d 3).order` by `no_unique_maximal_vanishing_edge`:
  by_contra hnot
  let sm := max (M.d 0).order (max (M.d 1).order (M.d 3).order)
  -- Not all three equal `sm`, and no single one can be `< sm` for the other two (`no_unique_maximal_vanishing_edge`):
  by_cases h0m : (M.d 0).order = sm
  · by_cases h1m : (M.d 1).order = sm
    · have h3_lt : (M.d 3).order < sm := by dsimp only [sm] at h0m h1m; omega
      exact hkill_two_max M hnorm hz0 hz1 hn2 hz3 hn4 hn5 huP0 hvP0 huM0 hvM0
        (h0m.trans h1m.symm) (by rwa [h0m])
    · have h1_lt : (M.d 1).order < sm := by dsimp only [sm] at h0m h1m; omega
      have h3m : (M.d 3).order = sm := by
        by_contra h3_ne
        apply M.no_unique_maximal_vanishing_edge hz0 rfl
        intro e he
        fin_cases e
        · exact absurd rfl he
        · change (M.d 1).order < (M.d 0).order; omega
        · change (M.d 2).order < (M.d 0).order; omega
        · change (M.d 3).order < (M.d 0).order; dsimp only [sm] at h0m; omega
        · change (M.d 4).order < (M.d 0).order; omega
        · change (M.d 5).order < (M.d 0).order; omega
      -- `s0 = s3 = sm > s1`: apply `Equiv.swap 0 1`!
      exact hkill_two_max (M.perm (Equiv.swap 0 1)) hnorm
        (by change 1 ≤ (M.d 0).order; exact hz0)
        (by change 1 ≤ (M.d 3).order; exact hz3)
        (by change (M.d 4).order = 0; exact hn4)
        (by change 1 ≤ (M.d 1).order; exact hz1)
        (by change (M.d 2).order = 0; exact hn2)
        (by change (M.d 5).order = 0; exact hn5)
        (by change (M.qP 0 - M.qP 1).coeff 0 = 0
            rw [show M.qP 0 - M.qP 1 = -(M.qP 1 - M.qP 0) by ring, HahnSeries.coeff_neg, huP0, neg_zero])
        (by change (M.qP 2 - M.qP 1).coeff 0 = 0
            rw [show M.qP 2 - M.qP 1 = (M.qP 2 - M.qP 0) - (M.qP 1 - M.qP 0) by ring,
                HahnSeries.coeff_sub, hvP0, huP0, sub_zero])
        (by change (M.qM 0 - M.qM 1).coeff 0 = 0
            rw [show M.qM 0 - M.qM 1 = -(M.qM 1 - M.qM 0) by ring, HahnSeries.coeff_neg, huM0, neg_zero])
        (by change (M.qM 2 - M.qM 1).coeff 0 = 0
            rw [show M.qM 2 - M.qM 1 = (M.qM 2 - M.qM 0) - (M.qM 1 - M.qM 0) by ring,
                HahnSeries.coeff_sub, hvM0, huM0, sub_zero])
        (by change (M.d 0).order = (M.d 3).order; exact h0m.trans h3m.symm)
        (by change (M.d 1).order < (M.d 0).order; omega)
  · have h0_lt : (M.d 0).order < sm := by dsimp only [sm] at h0m ⊢; omega
    have h1m : (M.d 1).order = sm := by
      by_contra h1_ne
      have h3m : (M.d 3).order = sm := by dsimp only [sm] at h0_lt h1_ne ⊢; omega
      apply M.no_unique_maximal_vanishing_edge hz3 rfl
      intro e he
      fin_cases e
      · change (M.d 0).order < (M.d 3).order; omega
      · change (M.d 1).order < (M.d 3).order; dsimp only [sm] at h3m; omega
      · change (M.d 2).order < (M.d 3).order; omega
      · exact absurd rfl he
      · change (M.d 4).order < (M.d 3).order; omega
      · change (M.d 5).order < (M.d 3).order; omega
    have h3m : (M.d 3).order = sm := by
      by_contra h3_ne
      apply M.no_unique_maximal_vanishing_edge hz1 rfl
      intro e he
      fin_cases e
      · change (M.d 0).order < (M.d 1).order; omega
      · exact absurd rfl he
      · change (M.d 2).order < (M.d 1).order; omega
      · change (M.d 3).order < (M.d 1).order; dsimp only [sm] at h1m; omega
      · change (M.d 4).order < (M.d 1).order; omega
      · change (M.d 5).order < (M.d 1).order; omega
    -- `s1 = s3 = sm > s0`: apply `Equiv.swap 0 2`!
    exact hkill_two_max (M.perm (Equiv.swap 0 2)) hnorm
      (by change 1 ≤ (M.d 3).order; exact hz3)
      (by change 1 ≤ (M.d 1).order; exact hz1)
      (by change (M.d 5).order = 0; exact hn5)
      (by change 1 ≤ (M.d 0).order; exact hz0)
      (by change (M.d 4).order = 0; exact hn4)
      (by change (M.d 2).order = 0; exact hn2)
      (by change (M.qP 1 - M.qP 2).coeff 0 = 0
          rw [show M.qP 1 - M.qP 2 = (M.qP 1 - M.qP 0) - (M.qP 2 - M.qP 0) by ring,
              HahnSeries.coeff_sub, huP0, hvP0, sub_zero])
      (by change (M.qP 0 - M.qP 2).coeff 0 = 0
          rw [show M.qP 0 - M.qP 2 = -(M.qP 2 - M.qP 0) by ring, HahnSeries.coeff_neg, hvP0, neg_zero])
      (by change (M.qM 1 - M.qM 2).coeff 0 = 0
          rw [show M.qM 1 - M.qM 2 = (M.qM 1 - M.qM 0) - (M.qM 2 - M.qM 0) by ring,
              HahnSeries.coeff_sub, huM0, hvM0, sub_zero])
      (by change (M.qM 0 - M.qM 2).coeff 0 = 0
          rw [show M.qM 0 - M.qM 2 = -(M.qM 2 - M.qM 0) by ring, HahnSeries.coeff_neg, hvM0, neg_zero])
      (by change (M.d 3).order = (M.d 1).order; exact h3m.trans h1m.symm)
      (by change (M.d 0).order < (M.d 3).order; omega)

set_option maxHeartbeats 1200000 in
/-- **Normalized True Triple Classification & Root-Time Deflation (`k ↦ 1`, `0 sorry`):**
Any normalized True Triple on `{0, 1, 3}` (`{2, 4, 5}` order `0`) has `s 0 = s 1 = s 3 = 2 * k`,
`M.m_t = 3 * k`, all circular differences on `{0, 1, 2}` of order `2 * k`, equal inverse-distance
cubes `2 / 27`, and deflates via `exists_deflatedTime` to a `k = 1` Normalized True Triple `M0`
(`M0.m_t = 3`, `saari_equal_mass.tex:3476–3512`). -/
lemma canonical_true_triple_normalized (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 = 0) (hvP0 : (M.qP 2 - M.qP 0).coeff 0 = 0)
    (huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0) (hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0) :
    ∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      M0.L0 = M.L0 ∧
      M0.m_t = 3 ∧
      (M0.d 0).order = 2 ∧ (M0.d 1).order = 2 ∧ (M0.d 3).order = 2 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).order = 2 ∧ (M0.qP 2 - M0.qP 0).order = 2 ∧
      (M0.qP 2 - M0.qP 1).order = 2 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧ (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2 ∧
      ((M0.r 0).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 1).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 3).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      (M0.r 0).coeff (-2) + (M0.r 1).coeff (-2) + (M0.r 3).coeff (-2) = 0 := by
  -- Step A1: equal edge orders `s := (M.d 0).order = (M.d 1).order = (M.d 3).order`:
  obtain ⟨hs01, hs13⟩ := M.true_triple_equal_edge_orders hnorm hz0 hz1 hn2 hz3 hn4 hn5
    huP0 hvP0 huM0 hvM0
  let s := (M.d 0).order
  have hs0_eq : (M.d 0).order = s := rfl
  have hs1_eq : (M.d 1).order = s := hs01.symm
  have hs3_eq : (M.d 3).order = s := (hs01.trans hs13).symm
  -- Unpack Newton equations once at the top (including `q 3`):
  have hr_ext_nn : ∀ e ∈ ({2, 4, 5} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := by
    intro e he
    have he0 : (M.d e).order = 0 := by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hn2
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hn4
        · rcases Finset.mem_singleton.mp he with rfl; exact hn5
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, he0, neg_zero]
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        M.Dt (M.Dt (q 1 - q 0)) =
          -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
            (M.r 3) ^ 3 * (q 2 - q 1) + Eu ∧
        M.Dt (M.Dt (q 2 - q 0)) =
          -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) -
            (M.r 3) ^ 3 * (q 2 - q 1) + Ev ∧
        M.Dt (M.Dt (q 3)) =
          (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) + (M.r 5) ^ 3 * (q 2 - q 3) ∧
        Eu = (M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0) ∧
        Ev = (M.r 5) ^ 3 * (q 3 - q 2) - (M.r 2) ^ 3 * (q 3 - q 0) := by
    intro q hq hNw
    have h0 := hNw 0; have h1 := hNw 1; have h2 := hNw 2; have h3 := hNw 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_30, edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_31, edgeOfPair_23,
      edgeOfPair_32] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 4, 5} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_ext_nn e he) (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0),
      (M.r 5) ^ 3 * (q 3 - q 2) - (M.r 2) ^ 3 * (q 3 - q 0),
      orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (hterm 5 (by decide) 3 2) (hterm 2 (by decide) 3 0),
      by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring,
      by rw [h3]; ring, rfl, rfl⟩
  obtain ⟨EuP, EvP, hEuP, hEvP, hNP_u, hNP_v, hNP_3, hEuP_def, hEvP_def⟩ :=
    hNewt M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨EuM, EvM, hEuM, hEvM, hNM_u, hNM_v, hNM_3, hEuM_def, hEvM_def⟩ :=
    hNewt M.qM M.qM_orderTop_nonneg M.hNewton_minus
  -- Step A2: equal `+` orders `p` and equal `-` orders `q` (`p + q = 2 * s`):
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let w3P := M.qP 2 - M.qP 1; let w3M := M.qM 2 - M.qM 1
  have hw3P_eq : w3P = vP - uP := by dsimp only [w3P, vP, uP]; ring
  have hw3M_eq : w3M = vM - uM := by dsimp only [w3M, vM, uM]; ring
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hw_prod : w3P * w3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have huP_ne : uP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have huM_ne : uM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu_prod; exact M.ZL_ne_zero 0 hu_prod.symm
  have hvP_ne : vP ≠ 0 := fun h0 => by rw [h0, zero_mul] at hv_prod; exact M.ZL_ne_zero 1 hv_prod.symm
  have hvM_ne : vM ≠ 0 := fun h0 => by rw [h0, mul_zero] at hv_prod; exact M.ZL_ne_zero 1 hv_prod.symm
  have hw3P_ne : w3P ≠ 0 := fun h0 => by rw [h0, zero_mul] at hw_prod; exact M.ZL_ne_zero 3 hw_prod.symm
  have hw3M_ne : w3M ≠ 0 := fun h0 => by rw [h0, mul_zero] at hw_prod; exact M.ZL_ne_zero 3 hw_prod.symm
  let a0 := uP.order; let b0 := uM.order
  let a1 := vP.order; let b1 := vM.order
  let a3 := w3P.order; let b3 := w3M.order
  have ha0_pos : 1 ≤ a0 := by
    have h := succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)) huP0
    dsimp only [a0]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at h
  have hb0_pos : 1 ≤ b0 := by
    have h := succ_le_orderTop_of_coeff_eq_zero
      (orderTop_sub_ge (M.qM_orderTop_nonneg 1) (M.qM_orderTop_nonneg 0)) huM0
    dsimp only [b0]; rwa [zero_add, ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at h
  have hab0 : a0 + b0 = 2 * s := by
    have ho := congrArg HahnSeries.orderTop hu_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 0),
        (M.order_ZL_and_coeff 0).1, hs0_eq, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
  have hab1 : a1 + b1 = 2 * s := by
    have ho := congrArg HahnSeries.orderTop hv_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 1),
        (M.order_ZL_and_coeff 1).1, hs1_eq, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
  have hab3 : a3 + b3 = 2 * s := by
    have ho := congrArg HahnSeries.orderTop hw_prod
    rw [HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hw3P_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hw3M_ne,
        ← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero 3),
        (M.order_ZL_and_coeff 3).1, hs3_eq, ← WithTop.coe_add, WithTop.coe_inj] at ho; exact ho
  have huP_ge0 : ((a0 : ℤ) : WithTop ℤ) ≤ uP.orderTop := by
    dsimp only [a0]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne]
  have hvP_ge0 : ((a1 : ℤ) : WithTop ℤ) ≤ vP.orderTop := by
    dsimp only [a1]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne]
  have hwP_ge0 : ((a3 : ℤ) : WithTop ℤ) ≤ w3P.orderTop := by
    dsimp only [a3]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw3P_ne]
  have huM_ge0 : ((b0 : ℤ) : WithTop ℤ) ≤ uM.orderTop := by
    dsimp only [b0]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne]
  have hvM_ge0 : ((b1 : ℤ) : WithTop ℤ) ≤ vM.orderTop := by
    dsimp only [b1]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne]
  have hwM_ge0 : ((b3 : ℤ) : WithTop ℤ) ≤ w3M.orderTop := by
    dsimp only [b3]; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hw3M_ne]
  have ha3_min : min a0 a1 ≤ a3 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (min_le_right a0 a1)).trans hvP_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_left a0 a1)).trans huP_ge0)
    rw [← hw3P_eq, ← HahnSeries.order_eq_orderTop_of_ne_zero hw3P_ne, WithTop.coe_le_coe] at h
    exact h
  have hb3_min : min b0 b1 ≤ b3 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (min_le_right b0 b1)).trans hvM_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_left b0 b1)).trans huM_ge0)
    rw [← hw3M_eq, ← HahnSeries.order_eq_orderTop_of_ne_zero hw3M_ne, WithTop.coe_le_coe] at h
    exact h
  have ha1_min : min a0 a3 ≤ a1 := by
    have h := orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (min_le_left a0 a3)).trans huP_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_right a0 a3)).trans hwP_ge0)
    rw [show uP + w3P = vP by rw [hw3P_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvP_ne, WithTop.coe_le_coe] at h
    exact h
  have hb1_min : min b0 b3 ≤ b1 := by
    have h := orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (min_le_left b0 b3)).trans huM_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_right b0 b3)).trans hwM_ge0)
    rw [show uM + w3M = vM by rw [hw3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne, WithTop.coe_le_coe] at h
    exact h
  have ha0_min : min a1 a3 ≤ a0 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (min_le_left a1 a3)).trans hvP_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_right a1 a3)).trans hwP_ge0)
    rw [show vP - w3P = uP by rw [hw3P_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huP_ne, WithTop.coe_le_coe] at h
    exact h
  have hb0_min : min b1 b3 ≤ b0 := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (min_le_left b1 b3)).trans hvM_ge0)
      ((WithTop.coe_le_coe.mpr (min_le_right b1 b3)).trans hwM_ge0)
    rw [show vM - w3M = uM by rw [hw3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, WithTop.coe_le_coe] at h
    exact h
  have ha_all : a1 = a0 ∧ a3 = a0 ∧ b1 = b0 ∧ b3 = b0 := by omega
  let p := a0
  let q := b0
  have hvP_ge : ((p : ℤ) : WithTop ℤ) ≤ vP.orderTop := by dsimp only [p]; rwa [← ha_all.1]
  have hwP_ge : ((p : ℤ) : WithTop ℤ) ≤ w3P.orderTop := by dsimp only [p]; rwa [← ha_all.2.1]
  have hvM_ge : ((q : ℤ) : WithTop ℤ) ≤ vM.orderTop := by dsimp only [q]; rwa [← ha_all.2.2.1]
  have hwM_ge : ((q : ℤ) : WithTop ℤ) ≤ w3M.orderTop := by dsimp only [q]; rwa [← ha_all.2.2.2]
  -- Step A3: `3 * s = 2 * M.m_t`, `p = q = 2 * k`, `κ_e^3 = 2 / 27`:
  let κ0 : κ := (M.r 0).coeff (-s)
  let κ1 : κ := (M.r 1).coeff (-s)
  let κ3 : κ := (M.r 3).coeff (-s)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp only [κ0, s]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp only [κ1]; rw [← hs1_eq, ← (M.order_r_and_coeff 1).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp only [κ3]; rw [← hs3_eq, ← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ_sum : κ0 + κ1 + κ3 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by dsimp only [s]; omega)]
    have ho : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-s) = 0 := fun e he0 => by
      have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, he0, neg_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by dsimp only [s]; omega : -s < 0)).trans_le hge)
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 2 hn2, ho 4 hn4, ho 5 hn5, add_zero, hrhs] at hc
    exact hc
  let xu : κ := uP.coeff p; let xv : κ := vP.coeff p
  let yu : κ := uM.coeff q; let yv : κ := vM.coeff q
  have hxu_ne : xu ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr huP_ne
  have hyu_ne : yu ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr huM_ne
  have hprod0 : xu * yu = (κ0⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop huP_ge0 huM_ge0
    rw [hu_prod, hab0, (M.order_ZL_and_coeff 0).2] at hcm
    exact hcm.symm
  have hprod1 : xv * yv = (κ1⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_ge hvM_ge
    change (vP * vM).coeff (p + q) = xv * yv at hcm
    rw [hv_prod, hab0, ← hs1_eq, (M.order_ZL_and_coeff 1).2, hs1_eq] at hcm
    exact hcm.symm
  have hprod3 : (xv - xu) * (yv - yu) = (κ3⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hwP_ge hwM_ge
    have hwP_c : w3P.coeff p = xv - xu := by rw [hw3P_eq, HahnSeries.coeff_sub]
    have hwM_c : w3M.coeff q = yv - yu := by rw [hw3M_eq, HahnSeries.coeff_sub]
    rw [hwP_c, hwM_c] at hcm
    change (w3P * w3M).coeff (p + q) = (xv - xu) * (yv - yu) at hcm
    rw [hw_prod, hab0, ← hs3_eq, (M.order_ZL_and_coeff 3).2, hs3_eq] at hcm
    exact hcm.symm
  have hr_tri3 : ∀ (e : Fin 6), (M.d e).order = s →
      (((-3 * s : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * s) = ((M.r e).coeff (-s)) ^ 3 := by
    intro e hse
    have h1 : ((-s : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * s : ℤ) = -s + -s by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * s) = ((M.r e).coeff (-s)) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-s + -s : ℤ) = -2 * s by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * s : ℤ) = -2 * s + -s by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * s + -s : ℤ) = -3 * s by omega, h2c] at hcm
      rw [hcm]; ring
  have hr0_3 := hr_tri3 0 hs0_eq
  have hr1_3 := hr_tri3 1 hs1_eq
  have hr3_3 := hr_tri3 3 hs3_eq
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  -- Helper evaluating RHS of `(Dt^2 u, Dt^2 v)` at `-3 * s + m`:
  have htri_rhs : ∀ (u v w E1 E2 : LaurentSeries κ) (m : ℤ),
      m < 3 * s →
      w = v - u →
      ((m : ℤ) : WithTop ℤ) ≤ u.orderTop →
      ((m : ℤ) : WithTop ℤ) ≤ v.orderTop →
      ((m : ℤ) : WithTop ℤ) ≤ w.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ E1.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ E2.orderTop →
      (((-3 * s + m : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * u - (M.r 1) ^ 3 * v + (M.r 3) ^ 3 * w + E1).orderTop) ∧
      (-2 * (M.r 0) ^ 3 * u - (M.r 1) ^ 3 * v + (M.r 3) ^ 3 * w + E1).coeff (-3 * s + m) =
        triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) (u.coeff m) (v.coeff m) ∧
      (((-3 * s + m : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * u - 2 * (M.r 1) ^ 3 * v - (M.r 3) ^ 3 * w + E2).orderTop) ∧
      (-(M.r 0) ^ 3 * u - 2 * (M.r 1) ^ 3 * v - (M.r 3) ^ 3 * w + E2).coeff (-3 * s + m) =
        triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) (u.coeff m) (v.coeff m) := by
    intro u v w E1 E2 m hm_lt hw_eq hu_m hv_m hw_m hE1 hE2
    have h0g : ((-3 * s + m : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3 * u).orderTop :=
      orderTop_mul_ge hr0_3.1 hu_m
    have h1g : ((-3 * s + m : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3 * v).orderTop :=
      orderTop_mul_ge hr1_3.1 hv_m
    have h3g : ((-3 * s + m : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * w).orderTop :=
      orderTop_mul_ge hr3_3.1 hw_m
    have h0c : ((M.r 0) ^ 3 * u).coeff (-3 * s + m) = κ0 ^ 3 * u.coeff m := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 hu_m; rwa [hr0_3.2] at hcm
    have h1c : ((M.r 1) ^ 3 * v).coeff (-3 * s + m) = κ1 ^ 3 * v.coeff m := by
      have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hv_m; rwa [hr1_3.2] at hcm
    have h3c : ((M.r 3) ^ 3 * w).coeff (-3 * s + m) = κ3 ^ 3 * (v.coeff m - u.coeff m) := by
      have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hw_m
      rw [hr3_3.2] at hcm; rw [hcm, hw_eq, HahnSeries.coeff_sub]
    have h2u_g : ((-3 * s + m : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * u).orderTop := by
      rw [hneg2, mul_assoc]; exact (WithTop.coe_le_coe.mpr (by omega)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) h0g)
    have h2v_g : ((-3 * s + m : ℤ) : WithTop ℤ) ≤ (2 * (M.r 1) ^ 3 * v).orderTop := by
      rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, mul_assoc]
      exact (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_mul_ge (orderTop_C_nonneg _) h1g)
    have h2u_c : (-2 * (M.r 0) ^ 3 * u).coeff (-3 * s + m) = -2 * κ0 ^ 3 * u.coeff m := by
      rw [hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, h0c]; ring
    have h2v_c : (2 * (M.r 1) ^ 3 * v).coeff (-3 * s + m) = 2 * κ1 ^ 3 * v.coeff m := by
      rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, mul_assoc,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, h1c]; ring
    refine ⟨orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge h2u_g h1g) h3g)
        ((WithTop.coe_le_coe.mpr (by omega)).trans hE1),
      ?_,
      orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge
        (by rw [orderTop_neg_mul_eq]; exact h0g) h2v_g) h3g)
        ((WithTop.coe_le_coe.mpr (by omega)).trans hE2),
      ?_⟩
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
          h2u_c, h1c, h3c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hE1),
          add_zero]; dsimp only [triFu]
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          coeff_neg_mul, h0c, h2v_c, h3c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hE2),
          add_zero]; dsimp only [triFv]; ring
  obtain ⟨hrhs_uP_ge, hrhs_uP_c, hrhs_vP_ge, hrhs_vP_c⟩ :=
    htri_rhs uP vP w3P EuP EvP p (by omega)
      hw3P_eq huP_ge0 hvP_ge hwP_ge hEuP hEvP
  obtain ⟨hrhs_uM_ge, hrhs_uM_c, hrhs_vM_ge, hrhs_vM_c⟩ :=
    htri_rhs uM vM w3M EuM EvM q (by omega)
      hw3M_eq huM_ge0 hvM_ge hwM_ge hEuM hEvM
  rw [← hNP_u] at hrhs_uP_ge hrhs_uP_c
  rw [← hNP_v] at hrhs_vP_ge hrhs_vP_c
  rw [← hNM_u] at hrhs_uM_ge hrhs_uM_c
  rw [← hNM_v] at hrhs_vM_ge hrhs_vM_c
  obtain ⟨hlhs_uP_ge, hlhs_uP_c⟩ := hnorm.orderTop_Dt_sq_and_coeff huP_ge0
  obtain ⟨hlhs_vP_ge, hlhs_vP_c⟩ := hnorm.orderTop_Dt_sq_and_coeff hvP_ge
  obtain ⟨hlhs_uM_ge, hlhs_uM_c⟩ := hnorm.orderTop_Dt_sq_and_coeff huM_ge0
  obtain ⟨hlhs_vM_ge, hlhs_vM_c⟩ := hnorm.orderTop_Dt_sq_and_coeff hvM_ge
  have h3s_eq_2mt : 3 * s = 2 * M.m_t := by
    rcases lt_trichotomy (3 * s) (2 * M.m_t) with hlt | heq | hgt
    · exfalso
      by_cases hp_mt : p = M.m_t
      · have hq_ne : q ≠ M.m_t := by omega
        have hne := (hnorm.order_Dt_sq_of_ne_m_t huM_ne (by omega) hq_ne).2.2.2
        exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [q]; omega)).trans_le hrhs_uM_ge))
      · have hne := (hnorm.order_Dt_sq_of_ne_m_t huP_ne (by omega) hp_mt).2.2.2
        exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by dsimp only [p]; omega)).trans_le hrhs_uP_ge))
    · exact heq
    · exfalso
      have hFuP : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = 0 := by
        rw [← hrhs_uP_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_uP_ge)
      have hFvP : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = 0 := by
        rw [← hrhs_vP_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_vP_ge)
      have hFuM : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = 0 := by
        rw [← hrhs_uM_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_uM_ge)
      have hFvM : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = 0 := by
        rw [← hrhs_vM_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_vM_ge)
      exact no_both_tri_zero_force hκ0_ne hκ1_ne hκ3_ne hprod0 hprod1 hprod3 hFuP hFvP hFuM hFvM
  let k : ℤ := M.m_t - s
  have hk_pos : 1 ≤ k := by dsimp only [k, s] at h3s_eq_2mt hz0 ⊢; omega
  have hs_2k : s = 2 * k := by dsimp only [k]; omega
  have hmt_3k : M.m_t = 3 * k := by dsimp only [k]; omega
  let lamP : κ := ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((p : ℤ) : κ) * (((p - M.m_t : ℤ) : κ)))
  let lamM : κ := ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((q : ℤ) : κ) * (((q - M.m_t : ℤ) : κ)))
  have hFuP_eq : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = lamP * xu := by
    rw [← hrhs_uP_c, show -3 * s + p = p - 2 * M.m_t by omega, hlhs_uP_c]
  have hFvP_eq : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = lamP * xv := by
    rw [← hrhs_vP_c, show -3 * s + p = p - 2 * M.m_t by omega, hlhs_vP_c]
  have hFuM_eq : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = lamM * yu := by
    rw [← hrhs_uM_c, show -3 * s + q = q - 2 * M.m_t by omega, hlhs_uM_c]
  have hFvM_eq : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = lamM * yv := by
    rw [← hrhs_vM_c, show -3 * s + q = q - 2 * M.m_t by omega, hlhs_vM_c]
  have hIP_zero : (κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2 = 0 := by
    have hIP_val : triIP xu xv yu yv = (κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2 := by
      dsimp only [triIP]; rw [hprod0, hprod1, hprod3]
    have h1 := triIP_triFu_triFv_left (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv yu yv
    have h2 := triIP_triFu_triFv_right (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv yu yv
    have hrhs0 : κ0 ^ 3 * (xu * yu) + κ1 ^ 3 * (xv * yv) + κ3 ^ 3 * ((xv - xu) * (yv - yu)) = 0 := by
      rw [hprod0, hprod1, hprod3]
      have hc0 : κ0 ^ 3 * (κ0⁻¹) ^ 2 = κ0 := by
        calc κ0 ^ 3 * (κ0⁻¹) ^ 2 = (κ0 * κ0⁻¹) ^ 2 * κ0 := by ring
          _ = κ0 := by rw [mul_inv_cancel₀ hκ0_ne]; ring
      have hc1 : κ1 ^ 3 * (κ1⁻¹) ^ 2 = κ1 := by
        calc κ1 ^ 3 * (κ1⁻¹) ^ 2 = (κ1 * κ1⁻¹) ^ 2 * κ1 := by ring
          _ = κ1 := by rw [mul_inv_cancel₀ hκ1_ne]; ring
      have hc3 : κ3 ^ 3 * (κ3⁻¹) ^ 2 = κ3 := by
        calc κ3 ^ 3 * (κ3⁻¹) ^ 2 = (κ3 * κ3⁻¹) ^ 2 * κ3 := by ring
          _ = κ3 := by rw [mul_inv_cancel₀ hκ3_ne]; ring
      rw [hc0, hc1, hc3, hκ_sum]
    rw [hFuP_eq, hFvP_eq, hrhs0, mul_zero,
        show triIP (lamP * xu) (lamP * xv) yu yv = lamP * triIP xu xv yu yv by
          dsimp only [triIP]; ring] at h1
    rw [hFuM_eq, hFvM_eq, hrhs0, mul_zero,
        show triIP xu xv (lamM * yu) (lamM * yv) = lamM * triIP xu xv yu yv by
          dsimp only [triIP]; ring] at h2
    rw [← hIP_val]
    by_cases hlamP : lamP = 0
    · have hp_mt : p = M.m_t := by
        dsimp only [lamP] at hlamP
        rcases mul_eq_zero.mp hlamP with h10 | h20
        · rcases mul_eq_zero.mp h10 with h11 | h12
          · exfalso; exact pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))) h11
          · exfalso; exact Int.cast_ne_zero.mpr (by omega) h12
        · have hz := Int.cast_eq_zero.mp h20; omega
      have hlamM_ne : lamM ≠ 0 := by
        dsimp only [lamM]
        exact mul_ne_zero
          (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
            (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by dsimp only [p, q] at hp_mt ⊢; omega))
      exact (mul_eq_zero.mp h2).resolve_left hlamM_ne
    · exact (mul_eq_zero.mp h1).resolve_left hlamP
  obtain ⟨hκ01_3, hκ13_3, hκ_cyc, htri_scalar⟩ :=
    equal_cubes_of_zero_sum_and_zero_inv_sq_sum hκ0_ne hκ1_ne hκ3_ne hκ_sum hIP_zero
  have hlamP_val : lamP = -3 * κ0 ^ 3 := by
    have h := (htri_scalar xu xv).1
    rw [hFuP_eq] at h
    exact mul_right_cancel₀ hxu_ne h
  have hlamM_val : lamM = -3 * κ0 ^ 3 := by
    have h := (htri_scalar yu yv).1
    rw [hFuM_eq] at h
    exact mul_right_cancel₀ hyu_ne h
  have hp_eq_2k : p = 2 * k := by
    have hlam_eq : lamP = lamM := hlamP_val.trans hlamM_val.symm
    dsimp only [lamP, lamM] at hlam_eq
    have hmt_ne : (((M.m_t : ℤ) : κ)⁻¹) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega)))
    have hmul : (((p * (p - M.m_t) : ℤ) : κ)) = (((q * (q - M.m_t) : ℤ) : κ)) := by
      push_cast at hlam_eq ⊢
      apply mul_left_cancel₀ hmt_ne
      linear_combination hlam_eq
    have hZ : p * (p - M.m_t) = q * (q - M.m_t) := Int.cast_inj.mp hmul
    have hfac : (p - q) * (p + q - M.m_t) = 0 := by linear_combination hZ
    have hsum_pq : p + q = 4 * k := by dsimp only [p, q]; omega
    rcases mul_eq_zero.mp hfac with hpq | hbad
    · omega
    · omega
  have hq_eq_2k : q = 2 * k := by dsimp only [p, q] at hab0 hp_eq_2k ⊢; omega
  have hκ0_cube : κ0 ^ 3 = (2 : κ) * (27 : κ)⁻¹ := by
    dsimp only [lamP] at hlamP_val
    rw [hp_eq_2k, hmt_3k] at hlamP_val
    have hk_ne_κ : ((k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hrew : ((((3 * k : ℤ) : κ)⁻¹) ^ 2 * ((2 * k : ℤ) : κ) * (((2 * k - 3 * k : ℤ) : κ))) =
        -(2 : κ) * (9 : κ)⁻¹ := by
      push_cast; field_simp [hk_ne_κ]; ring
    rw [hrew] at hlamP_val
    apply mul_left_cancel₀ (by norm_num : (-3 : κ) ≠ 0)
    linear_combination -hlamP_val
  have hκ1_cube : κ1 ^ 3 = (2 : κ) * (27 : κ)⁻¹ := hκ01_3.symm.trans hκ0_cube
  have hκ3_cube : κ3 ^ 3 = (2 : κ) * (27 : κ)⁻¹ := hκ13_3.symm.trans hκ1_cube
  -- Proportionality `(yu, yv) = c • (xu, xv)`:
  have hxy_prop : xu * yv = xv * yu := by
    have hsum_xy : xu * yv + xv * yu = -2 * (κ3⁻¹) ^ 2 := by
      linear_combination hprod0 + hprod1 - hprod3 + hIP_zero
    have hdiff_sq : (xu * yv - xv * yu) ^ 2 = 4 * ((κ3⁻¹) ^ 4 - (κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2) := by
      calc (xu * yv - xv * yu) ^ 2
          = (xu * yv + xv * yu) ^ 2 - 4 * (xu * yu) * (xv * yv) := by ring
        _ = (-2 * (κ3⁻¹) ^ 2) ^ 2 - 4 * (κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2 := by rw [hsum_xy, hprod0, hprod1]
        _ = 4 * ((κ3⁻¹) ^ 4 - (κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2) := by ring
    have hrhs0 : (κ3⁻¹) ^ 4 - (κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 (mul_ne_zero (mul_ne_zero hκ0_ne hκ1_ne) hκ3_ne))
      have hi0 : κ0 * κ0⁻¹ = 1 := mul_inv_cancel₀ hκ0_ne
      have hi1 : κ1 * κ1⁻¹ = 1 := mul_inv_cancel₀ hκ1_ne
      have hi3 : κ3 * κ3⁻¹ = 1 := mul_inv_cancel₀ hκ3_ne
      have ht1 : (κ0 * κ1 * κ3) ^ 4 * (κ3⁻¹) ^ 4 = (κ0 * κ1) ^ 4 := by
        calc (κ0 * κ1 * κ3) ^ 4 * (κ3⁻¹) ^ 4 = (κ0 * κ1) ^ 4 * (κ3 * κ3⁻¹) ^ 4 := by ring
          _ = (κ0 * κ1) ^ 4 := by rw [hi3]; ring
      have ht2 : (κ0 * κ1 * κ3) ^ 4 * ((κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2) = (κ0 * κ1) ^ 2 * κ3 ^ 4 := by
        calc (κ0 * κ1 * κ3) ^ 4 * ((κ0⁻¹) ^ 2 * (κ1⁻¹) ^ 2)
            = (κ0 * κ0⁻¹) ^ 2 * (κ1 * κ1⁻¹) ^ 2 * (κ0 * κ1) ^ 2 * κ3 ^ 4 := by ring
          _ = (κ0 * κ1) ^ 2 * κ3 ^ 4 := by rw [hi0, hi1]; ring
      rw [mul_sub, ht1, ht2, mul_zero]
      have hk3_eq : κ3 = -(κ0 + κ1) := by linear_combination hκ_sum
      rw [hk3_eq]
      linear_combination -(κ0 * κ1) ^ 2 * ((κ0 + κ1) ^ 2 + κ0 * κ1) * hκ_cyc
    rw [hrhs0, mul_zero] at hdiff_sq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  let c : κ := yu * xu⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero hyu_ne (inv_ne_zero hxu_ne)
  have hyu_c : yu = c * xu := by dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hxu_ne, mul_one]
  have hyv_c : yv = c * xv := by
    dsimp only [c]
    apply mul_left_cancel₀ hxu_ne
    calc xu * yv = xv * yu := hxy_prop
      _ = xu * (yu * xu⁻¹ * xv) := by
        have h1 : xu * xu⁻¹ = 1 := mul_inv_cancel₀ hxu_ne
        linear_combination -xv * yu * h1
  -- Step A4: Root-time divisibility `¬(k ∣ m) → (qP i).coeff m = 0 ∧ (qM i).coeff m = 0`:
  let tuP : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * uP
  let tvP : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * vP
  let tuM : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * uM
  let tvM : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * vM
  have htuP_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuP.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by dsimp only [p] at hp_eq_2k; omega : (0 : ℤ) ≤ -2 * k + a0)).trans
      (orderTop_mul_ge ?_ huP_ge0)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ tvP.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + p)).trans
      (orderTop_mul_ge ?_ hvP_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htuM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by dsimp only [q] at hq_eq_2k; omega : (0 : ℤ) ≤ -2 * k + b0)).trans
      (orderTop_mul_ge ?_ huM_ge0)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tvM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + q)).trans
      (orderTop_mul_ge ?_ hvM_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htuP_c0 : tuP.coeff 0 = xu := by
    dsimp only [tuP, xu]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * k : ℤ) = p by omega]
  have htvP_c0 : tvP.coeff 0 = xv := by
    dsimp only [tvP, xv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * k : ℤ) = p by omega]
  have htuM_c0 : tuM.coeff 0 = yu := by
    dsimp only [tuM, yu]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * k : ℤ) = q by omega]
  have htvM_c0 : tvM.coeff 0 = yv := by
    dsimp only [tvM, yv]; rw [HahnSeries.coeff_single_mul, one_mul, show (0 - -2 * k : ℤ) = q by omega]
  have hq_from_6 : ∀ (B : ℤ),
      (∀ l < B, ¬(k ∣ l) →
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        tuP.coeff l = 0 ∧ tvP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0) →
      ∀ (i : Fin 4) (l : ℤ), l < B → ¬(k ∣ l) →
        (M.qP i).coeff l = 0 ∧ (M.qM i).coeff l = 0 := by
    intro B hB i l hl hndl
    have hl2_nd : ¬(k ∣ (l - 2 * k)) := fun hd =>
      hndl (by have hadd := dvd_add hd (⟨2, by ring⟩ : k ∣ 2 * k); rwa [sub_add_cancel] at hadd)
    have huP_l : uP.coeff l = 0 := by
      have hc : tuP.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.1
      dsimp only [tuP] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    have hvP_l : vP.coeff l = 0 := by
      have hc : tvP.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.2.1
      dsimp only [tvP] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    have huM_l : uM.coeff l = 0 := by
      have hc : tuM.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.2.2.1
      dsimp only [tuM] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    have hvM_l : vM.coeff l = 0 := by
      have hc : tvM.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.2.2.2
      dsimp only [tvM] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    exact ⟨q_coeff_zero_of_rel_zero M.sum_qP_eq_zero (hB l hl hndl).1 huP_l hvP_l i,
           q_coeff_zero_of_rel_zero M.sum_qM_eq_zero (hB l hl hndl).2.1 huM_l hvM_l i⟩
  have h6_all : ∀ (m : ℤ), ¬(k ∣ m) →
      (M.qP 3).coeff m = 0 ∧ (M.qM 3).coeff m = 0 ∧
      tuP.coeff m = 0 ∧ tvP.coeff m = 0 ∧ tuM.coeff m = 0 ∧ tvM.coeff m = 0 := by
    have h6_neg : ∀ l < (0 : ℤ),
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        tuP.coeff l = 0 ∧ tvP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0 := fun l hl =>
      ⟨HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le (M.qP_orderTop_nonneg 3)),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le (M.qM_orderTop_nonneg 3)),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htuP_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htvP_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htuM_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htvM_nn)⟩
    by_contra hnot
    have hex_min : ∃ N : ℕ,
        (¬(k ∣ (N : ℤ)) ∧
          ¬((M.qP 3).coeff (N : ℤ) = 0 ∧ (M.qM 3).coeff (N : ℤ) = 0 ∧
            tuP.coeff (N : ℤ) = 0 ∧ tvP.coeff (N : ℤ) = 0 ∧
            tuM.coeff (N : ℤ) = 0 ∧ tvM.coeff (N : ℤ) = 0)) ∧
        ∀ n < N, ¬(k ∣ (n : ℤ)) →
          (M.qP 3).coeff (n : ℤ) = 0 ∧ (M.qM 3).coeff (n : ℤ) = 0 ∧
          tuP.coeff (n : ℤ) = 0 ∧ tvP.coeff (n : ℤ) = 0 ∧
          tuM.coeff (n : ℤ) = 0 ∧ tvM.coeff (n : ℤ) = 0 := by
      classical
      push Not at hnot
      obtain ⟨m0, hm0_nd, hm0_bad⟩ := hnot
      have hm0_pos : 0 ≤ m0 := by
        by_contra hlt; push Not at hlt
        have h0 := h6_neg m0 hlt
        exact hm0_bad h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
      let P : ℕ → Prop := fun n => ¬(k ∣ (n : ℤ)) ∧
        ¬((M.qP 3).coeff (n : ℤ) = 0 ∧ (M.qM 3).coeff (n : ℤ) = 0 ∧
          tuP.coeff (n : ℤ) = 0 ∧ tvP.coeff (n : ℤ) = 0 ∧
          tuM.coeff (n : ℤ) = 0 ∧ tvM.coeff (n : ℤ) = 0)
      have hexP : ∃ n : ℕ, P n := ⟨m0.toNat, by
        dsimp only [P]; rw [Int.toNat_of_nonneg hm0_pos]
        exact ⟨hm0_nd, fun h => hm0_bad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩⟩
      refine ⟨Nat.find hexP, Nat.find_spec hexP, fun n hn hnd => ?_⟩
      have hmin := Nat.find_min hexP hn
      dsimp only [P] at hmin; push Not at hmin; exact hmin hnd
    obtain ⟨N, ⟨hN_nd, hN_bad⟩, hN_min⟩ := hex_min
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN_nd; exact hN_nd (dvd_zero k)
    have hbelow6 : ∀ l < (N : ℤ), ¬(k ∣ l) →
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        tuP.coeff l = 0 ∧ tvP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0 := by
      intro l hl hndl
      by_cases hneg : l < 0
      · exact h6_neg l hneg
      · push Not at hneg
        let n : ℕ := l.toNat
        have hn_eq : (n : ℤ) = l := Int.toNat_of_nonneg hneg
        rw [← hn_eq] at hndl ⊢
        exact hN_min n (by omega) hndl
    have hq_below := hq_from_6 (N : ℤ) hbelow6
    -- Exterior `(r e)^3 * (q a - q b)` vanishes below `N` off multiples of `k`:
    have hext_van : ∀ (e : Fin 6), (M.d e).order = 0 →
        ∀ (q : Fin 4 → LaurentSeries κ),
          (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
          (∀ i : Fin 4, ∀ l < (N : ℤ), ¬(k ∣ l) → (q i).coeff l = 0) →
          ∀ (a b : Fin 4) (j : ℤ), j < (N : ℤ) → ¬(k ∣ j) →
            ((M.r e) ^ 3 * (q a - q b)).coeff j = 0 := by
      intro e he0 q hq_nn hq_v a b j hj hndj
      obtain ⟨hr3_nn, hr3_v⟩ := M.r_pow3_order0_van_below he0
        (fun i l hl hndl => (hq_below i l hl hndl).1)
        (fun i l hl hndl => (hq_below i l hl hndl).2)
      exact coeff_mul_eq_zero_of_not_dvd_below hr3_nn (orderTop_sub_ge (hq_nn a) (hq_nn b))
        hr3_v (fun l hl hndl => by rw [HahnSeries.coeff_sub, hq_v a l hl hndl, hq_v b l hl hndl, sub_zero])
        j hj hndj
    have hN_m6k_nd : ¬(k ∣ ((N : ℤ) - 6 * k)) := fun hd =>
      hN_nd (by have hadd := dvd_add hd (⟨6, by ring⟩ : k ∣ 6 * k); rwa [sub_add_cancel] at hadd)
    have hN_m4k_nd : ¬(k ∣ ((N : ℤ) - 4 * k)) := fun hd =>
      hN_nd (by have hadd := dvd_add hd (⟨4, by ring⟩ : k ∣ 4 * k); rwa [sub_add_cancel] at hadd)
    have h3k_ne_κ : ((3 * k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    -- 1) `(M.qP 3).coeff N = 0` and `(M.qM 3).coeff N = 0` from `Dt^2 (q 3)` at `N - 6 * k`:
    have hqP3_N0 : (M.qP 3).coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 6 * k)) hNP_3
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            0 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          hext_van 4 hn4 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            1 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          hext_van 5 hn5 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            2 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          add_zero, add_zero, hnorm.coeff_Dt_sq (M.qP 3) ((N : ℤ) - 6 * k), hmt_3k,
          show ((N : ℤ) - 6 * k + 2 * (3 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 6 * k + 3 * k : ℤ) = (N : ℤ) - 3 * k by omega] at hc
      have hN_ne_3k : (N : ℤ) ≠ 3 * k := fun heq => hN_nd ⟨3, by omega⟩
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h3k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    have hqM3_N0 : (M.qM 3).coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 6 * k)) hNM_3
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            0 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          hext_van 4 hn4 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            1 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          hext_van 5 hn5 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            2 3 ((N : ℤ) - 6 * k) (by omega) hN_m6k_nd,
          add_zero, add_zero, hnorm.coeff_Dt_sq (M.qM 3) ((N : ℤ) - 6 * k), hmt_3k,
          show ((N : ℤ) - 6 * k + 2 * (3 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 6 * k + 3 * k : ℤ) = (N : ℤ) - 3 * k by omega] at hc
      have hN_ne_3k : (N : ℤ) ≠ 3 * k := fun heq => hN_nd ⟨3, by omega⟩
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h3k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    -- 2) Linearized internal force helper for any internal edge `e ∈ {0, 1, 3}`:
    have hint_force : ∀ (e : Fin 6) (eP eM tP tM : LaurentSeries κ) (κe xe ye : κ),
        (M.d e).order = 2 * k →
        (M.r e).coeff (-2 * k) = κe →
        κe ≠ 0 →
        κe ^ 3 = (2 : κ) * (27 : κ)⁻¹ →
        eP * eM = M.ZL e →
        eP = HahnSeries.single (2 * k) 1 * tP →
        eM = HahnSeries.single (2 * k) 1 * tM →
        ((0 : ℤ) : WithTop ℤ) ≤ tP.orderTop →
        ((0 : ℤ) : WithTop ℤ) ≤ tM.orderTop →
        tP.coeff 0 = xe →
        tM.coeff 0 = ye →
        xe ≠ 0 →
        ye = c * xe →
        xe * ye = (κe⁻¹) ^ 2 →
        (∀ l < (N : ℤ), ¬(k ∣ l) → tP.coeff l = 0) →
        (∀ l < (N : ℤ), ¬(k ∣ l) → tM.coeff l = 0) →
        ((M.r e) ^ 3 * eP).coeff ((N : ℤ) - 4 * k) =
          (2 : κ) * (27 : κ)⁻¹ *
            (-(2 : κ)⁻¹ * tP.coeff (N : ℤ) - (3 : κ) * (2 : κ)⁻¹ * c⁻¹ * tM.coeff (N : ℤ)) ∧
        ((M.r e) ^ 3 * eM).coeff ((N : ℤ) - 4 * k) =
          (2 : κ) * (27 : κ)⁻¹ *
            (-(3 : κ) * (2 : κ)⁻¹ * c * tP.coeff (N : ℤ) - (2 : κ)⁻¹ * tM.coeff (N : ℤ)) := by
      intro e eP eM tP tM κe xe ye hde hκe hκe_ne hκe3 hprod heP heM htP0 htM0 hxe0 hye0 hxe_ne hye_c hxy_κ htPv htMv
      let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * (tP * tM) - 1
      let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single (2 * k) 1 * M.r e - 1
      have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
      have htPM_c0 : (tP * tM).coeff 0 = (κe⁻¹) ^ 2 := by
        have hcm := coeff_mul_at_sum_orderTop htP0 htM0
        rw [add_zero, hxe0, hye0, hxy_κ] at hcm; exact hcm
      have hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
        refine succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge
            ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + (0 + 0))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge htP0 htM0))) h1_nn) ?_
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            htPM_c0, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_same, sub_self]
      have hre_ge : ((-2 * k : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, hde, neg_mul]
      have hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
        have h0 : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (κe⁻¹) * HahnSeries.single (2 * k) 1 * M.r e).orderTop := by
          refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + 2 * k) + -2 * k)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
          rw [HahnSeries.orderTop_single one_ne_zero]
        refine succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge h0 h1_nn) ?_
        rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, show (0 - 2 * k : ℤ) = -2 * k by omega, one_mul, hκe,
            inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
            HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
      have hZL_eq : M.ZL e = HahnSeries.single (4 * k) 1 * (tP * tM) := by
        rw [← hprod, heP, heM]
        have hS : (HahnSeries.single (2 * k) (1 : κ)) * HahnSeries.single (2 * k) 1 =
            HahnSeries.single (4 * k) 1 := by
          rw [HahnSeries.single_mul_single, mul_one, show (2 * k + 2 * k : ℤ) = 4 * k by omega]
        calc (HahnSeries.single (2 * k) 1 * tP) * (HahnSeries.single (2 * k) 1 * tM)
            = (HahnSeries.single (2 * k) 1 * HahnSeries.single (2 * k) 1) * (tP * tM) := by ring
          _ = HahnSeries.single (4 * k) 1 * (tP * tM) := by rw [hS]
      have hrel : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
        dsimp only [δe, ρe]
        have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
          rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
        have h2 : (HahnSeries.single (-4 * k) (1 : κ)) * (HahnSeries.single (2 * k) 1) ^ 2 = 1 := by
          rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
              show (-4 * k + (2 * k + 2 * k) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
        have h3 : (HahnSeries.single (-4 * k) (1 : κ)) * M.ZL e = tP * tM := by
          rw [hZL_eq, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
              show (-4 * k + 4 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
        have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
        calc (1 + (HahnSeries.C (κe ^ 2) * (tP * tM) - 1)) *
                (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single (2 * k) 1 * M.r e - 1)) ^ 2
            = HahnSeries.C (κe ^ 2) * ((HahnSeries.single (-4 * k) 1) * M.ZL e) *
                (HahnSeries.C κe⁻¹ ^ 2 * HahnSeries.single (2 * k) 1 ^ 2 * (M.r e) ^ 2) := by
              rw [h3]; ring
          _ = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
                (HahnSeries.single (-4 * k) 1 * HahnSeries.single (2 * k) 1 ^ 2) *
                (M.ZL e * (M.r e) ^ 2) := by ring
          _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
      have hδ_below : ∀ l < (N : ℤ), ¬(k ∣ l) → δe.coeff l = 0 := fun l hl hndl => by
        have hl0 : l ≠ 0 := fun h0 => hndl (by rw [h0]; exact dvd_zero k)
        dsimp only [δe]
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            coeff_mul_eq_zero_of_not_dvd_below htP0 htM0 htPv htMv l hl hndl, mul_zero,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne hl0, sub_zero]
      have h1p3_cN := (coeff_inv_sqrt_at_not_dvd hN_pos hN_nd hδ1 hρ1 hrel hδ_below).2
      obtain ⟨_, h1p3_below⟩ := coeff_inv_sqrt_eq_zero_of_not_dvd_below hδ1 hρ1 hrel hδ_below
      have hδ_cN : δe.coeff (N : ℤ) = xe⁻¹ * (tP.coeff (N : ℤ) + c⁻¹ * tM.coeff (N : ℤ)) := by
        have h1_cN : (1 : LaurentSeries κ).coeff (N : ℤ) = 0 := by
          rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
              HahnSeries.coeff_single_of_ne (by omega)]
        dsimp only [δe]
        rw [HahnSeries.coeff_sub, h1_cN, sub_zero, HahnSeries.C_apply,
            HahnSeries.coeff_single_zero_mul,
            coeff_mul_holo_at_not_dvd hN_pos hN_nd htP0 htM0 htPv htMv, hxe0, hye0]
        have hκ_xy : κe ^ 2 * xe * ye = 1 := by
          rw [mul_assoc, hxy_κ, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow]
        have hκ_ye : κe ^ 2 * ye = xe⁻¹ := by
          apply mul_left_cancel₀ hxe_ne
          rw [mul_inv_cancel₀ hxe_ne]; linear_combination hκ_xy
        have hκ_xe : κe ^ 2 * xe = c⁻¹ * xe⁻¹ := by
          calc κe ^ 2 * xe = c⁻¹ * c * (κe ^ 2 * xe) := by rw [inv_mul_cancel₀ hc_ne, one_mul]
            _ = c⁻¹ * (κe ^ 2 * (c * xe)) := by ring
            _ = c⁻¹ * xe⁻¹ := by rw [← hye_c, hκ_ye]
        linear_combination tM.coeff (N : ℤ) * hκ_xe + tP.coeff (N : ℤ) * hκ_ye
      rw [hδ_cN] at h1p3_cN
      have hρ_nn : ((0 : ℤ) : WithTop ℤ) ≤ ρe.orderTop :=
        (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 1)).trans hρ1
      have h1p3_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((1 + ρe) ^ 3).orderTop := by
        have h1p : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρe).orderTop := orderTop_add_ge h1_nn hρ_nn
        rw [show (1 + ρe) ^ 3 = (1 + ρe) * (1 + ρe) * (1 + ρe) by ring,
            show (0 : ℤ) = (0 + 0) + 0 by omega]
        exact orderTop_mul_ge (orderTop_mul_ge h1p h1p) h1p
      have h1p3_c0 : ((1 + ρe) ^ 3).coeff 0 = 1 := by
        have hρ_c0 : ρe.coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : (0 : ℤ) < 1)).trans_le hρ1)
        have h1p : ((0 : ℤ) : WithTop ℤ) ≤ (1 + ρe).orderTop := orderTop_add_ge h1_nn hρ_nn
        have h1p_c0 : (1 + ρe).coeff 0 = 1 := by
          rw [HahnSeries.coeff_add, hρ_c0, add_zero,
              ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
              HahnSeries.coeff_single_same]
        have hc2 := coeff_mul_at_sum_orderTop h1p h1p
        rw [add_zero, h1p_c0, mul_one] at hc2
        have hc3 := coeff_mul_at_sum_orderTop (orderTop_mul_ge h1p h1p) h1p
        rw [add_zero, add_zero, hc2, h1p_c0, mul_one,
            show (1 + ρe) * (1 + ρe) * (1 + ρe) = (1 + ρe) ^ 3 by ring] at hc3
        exact hc3
      have hr_rew : M.r e = HahnSeries.C κe * (HahnSeries.single (-2 * k) 1 * (1 + ρe)) := by
        dsimp only [ρe]; rw [add_sub_cancel]
        have hC1 : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C κe⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
        have hS1 : (HahnSeries.single (-2 * k) (1 : κ)) * HahnSeries.single (2 * k) 1 = 1 := by
          rw [HahnSeries.single_mul_single, mul_one,
              show (-2 * k + 2 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one]
        calc M.r e = (HahnSeries.C κe * HahnSeries.C κe⁻¹) *
                (HahnSeries.single (-2 * k) 1 * HahnSeries.single (2 * k) 1) * M.r e := by
              rw [hC1, hS1, one_mul, one_mul]
          _ = HahnSeries.C κe * (HahnSeries.single (-2 * k) 1 *
                (HahnSeries.C κe⁻¹ * HahnSeries.single (2 * k) 1 * M.r e)) := by ring
      have hr3_mul : ∀ (t : LaurentSeries κ),
          (M.r e) ^ 3 * (HahnSeries.single (2 * k) 1 * t) =
            HahnSeries.C (κe ^ 3) * (HahnSeries.single (-4 * k) 1 * ((1 + ρe) ^ 3 * t)) := by
        intro t
        rw [hr_rew]
        have hC3 : (HahnSeries.C κe : LaurentSeries κ) ^ 3 = HahnSeries.C (κe ^ 3) :=
          (map_pow (HahnSeries.C : κ →+* LaurentSeries κ) κe 3).symm
        have hS4 : (HahnSeries.single (-2 * k) (1 : κ)) ^ 3 * HahnSeries.single (2 * k) 1 =
            HahnSeries.single (-4 * k) 1 := by
          rw [show (HahnSeries.single (-2 * k) (1 : κ)) ^ 3 =
                HahnSeries.single (-2 * k) 1 * HahnSeries.single (-2 * k) 1 *
                  HahnSeries.single (-2 * k) 1 by ring,
              HahnSeries.single_mul_single, HahnSeries.single_mul_single,
              HahnSeries.single_mul_single, mul_one, mul_one, mul_one,
              show (-2 * k + -2 * k + -2 * k + 2 * k : ℤ) = -4 * k by omega]
        calc (HahnSeries.C κe * (HahnSeries.single (-2 * k) 1 * (1 + ρe))) ^ 3 *
                (HahnSeries.single (2 * k) 1 * t)
            = HahnSeries.C κe ^ 3 *
                ((HahnSeries.single (-2 * k) 1 ^ 3 * HahnSeries.single (2 * k) 1) *
                  ((1 + ρe) ^ 3 * t)) := by ring
          _ = HahnSeries.C (κe ^ 3) *
                (HahnSeries.single (-4 * k) 1 * ((1 + ρe) ^ 3 * t)) := by rw [hC3, hS4]
      have hx_inv : xe⁻¹ * xe = 1 := inv_mul_cancel₀ hxe_ne
      refine ⟨?_, ?_⟩
      · rw [heP, hr3_mul tP, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, show ((N : ℤ) - 4 * k - -4 * k : ℤ) = (N : ℤ) by omega,
            one_mul, hκe3,
            coeff_mul_holo_at_not_dvd hN_pos hN_nd h1p3_nn htP0 h1p3_below htPv,
            h1p3_c0, h1p3_cN, hxe0]
        linear_combination
          -(2 : κ) * (27 : κ)⁻¹ * (3 : κ) * (2 : κ)⁻¹ *
            (tP.coeff (N : ℤ) + c⁻¹ * tM.coeff (N : ℤ)) * hx_inv
      · rw [heM, hr3_mul tM, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, show ((N : ℤ) - 4 * k - -4 * k : ℤ) = (N : ℤ) by omega,
            one_mul, hκe3,
            coeff_mul_holo_at_not_dvd hN_pos hN_nd h1p3_nn htM0 h1p3_below htMv,
            h1p3_c0, h1p3_cN, hye0, hye_c]
        have hc_inv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_ne
        linear_combination
          -(2 : κ) * (27 : κ)⁻¹ * (3 : κ) * (2 : κ)⁻¹ * c *
            (tP.coeff (N : ℤ) + c⁻¹ * tM.coeff (N : ℤ)) * hx_inv -
          (2 : κ) * (27 : κ)⁻¹ * (3 : κ) * (2 : κ)⁻¹ * tM.coeff (N : ℤ) * hc_inv
    have hS_inv : ∀ t : LaurentSeries κ,
        HahnSeries.single (2 * k) 1 * (HahnSeries.single (-2 * k) 1 * t) = t := fun t => by
      rw [← mul_assoc, HahnSeries.single_mul_single, mul_one,
          show (2 * k + -2 * k : ℤ) = 0 by omega,
          HahnSeries.single_zero_one, one_mul]
    have hF0 := hint_force 0 uP uM tuP tuM κ0 xu yu (by rw [hs0_eq, hs_2k])
      (by dsimp only [κ0]; rw [hs_2k, neg_mul]) hκ0_ne hκ0_cube hu_prod
      (hS_inv uP).symm (hS_inv uM).symm htuP_nn htuM_nn htuP_c0 htuM_c0 hxu_ne hyu_c hprod0
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.1)
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1)
    have hxv_ne : xv ≠ 0 := by
      dsimp only [xv, p]; rw [← ha_all.1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hvP_ne
    have hF1 := hint_force 1 vP vM tvP tvM κ1 xv yv (by rw [hs1_eq, hs_2k])
      (by dsimp only [κ1]; rw [hs_2k, neg_mul]) hκ1_ne hκ1_cube hv_prod
      (hS_inv vP).symm (hS_inv vM).symm htvP_nn htvM_nn htvP_c0 htvM_c0 hxv_ne hyv_c hprod1
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1)
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2)
    have hx3_ne : xv - xu ≠ 0 := by
      have hc : w3P.coeff a3 = xv - xu := by
        rw [ha_all.2.1, hw3P_eq, HahnSeries.coeff_sub]
      rw [← hc]; exact HahnSeries.coeff_order_eq_zero.not.mpr hw3P_ne
    have hF3 := hint_force 3 w3P w3M (tvP - tuP) (tvM - tuM) κ3 (xv - xu) (yv - yu)
      (by rw [hs3_eq, hs_2k]) (by dsimp only [κ3]; rw [hs_2k, neg_mul]) hκ3_ne hκ3_cube hw_prod
      (by rw [hw3P_eq, mul_sub, hS_inv, hS_inv])
      (by rw [hw3M_eq, mul_sub, hS_inv, hS_inv])
      (orderTop_sub_ge htvP_nn htuP_nn) (orderTop_sub_ge htvM_nn htuM_nn)
      (by rw [HahnSeries.coeff_sub, htvP_c0, htuP_c0])
      (by rw [HahnSeries.coeff_sub, htvM_c0, htuM_c0])
      hx3_ne (by rw [hyv_c, hyu_c]; ring) hprod3
      (fun l hl hndl => by
        rw [HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.1, (hbelow6 l hl hndl).2.2.1, sub_zero])
      (fun l hl hndl => by
        rw [HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.2.2, (hbelow6 l hl hndl).2.2.2.2.1, sub_zero])
    -- Exterior remainders `EuP, EvP, EuM, EvM` vanish at `N - 4 * k < N`:
    have hEuP_0 : EuP.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEuP_def, HahnSeries.coeff_sub,
          hext_van 4 hn4 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    have hEvP_0 : EvP.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEvP_def, HahnSeries.coeff_sub,
          hext_van 5 hn5 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 2 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    have hEuM_0 : EuM.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEuM_def, HahnSeries.coeff_sub,
          hext_van 4 hn4 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    have hEvM_0 : EvM.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEvM_def, HahnSeries.coeff_sub,
          hext_van 5 hn5 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 2 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    -- Helper solving `((3*k)⁻¹)^2 * (N+2*k)*(N-k) * dP = (1/9)*(dP + 3*c⁻¹*dM)` and
    -- `((3*k)⁻¹)^2 * (N+2*k)*(N-k) * dM = (1/9)*(3*c*dP + dM)` → `dP = 0 ∧ dM = 0`:
    have hsolve_pair : ∀ (dP dM : κ),
        ((((3 * k : ℤ) : κ)⁻¹) ^ 2 * (((N : ℤ) + 2 * k : ℤ) : κ) *
          ((((N : ℤ) - k : ℤ) : κ))) * dP = (9 : κ)⁻¹ * (dP + (3 : κ) * c⁻¹ * dM) →
        ((((3 * k : ℤ) : κ)⁻¹) ^ 2 * (((N : ℤ) + 2 * k : ℤ) : κ) *
          ((((N : ℤ) - k : ℤ) : κ))) * dM = (9 : κ)⁻¹ * ((3 : κ) * c * dP + dM) →
        dP = 0 ∧ dM = 0 := by
      intro dP dM heqP heqM
      have hk_ne_κ : ((k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have h9k : (9 : κ) * ((k : ℤ) : κ) ^ 2 * ((((3 * k : ℤ) : κ)⁻¹) ^ 2) = 1 := by
        push_cast; field_simp [hk_ne_κ]; ring
      let mu : κ := (((N : ℤ) + 2 * k : ℤ) : κ) * ((((N : ℤ) - k : ℤ) : κ))
      let k2 : κ := ((k : ℤ) : κ) ^ 2
      have hP' : mu * dP = k2 * (dP + (3 : κ) * c⁻¹ * dM) := by
        have h9 : (9 : κ) * (9 : κ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
        dsimp only [mu, k2]
        linear_combination
          (9 : κ) * ((k : ℤ) : κ) ^ 2 * heqP -
          ((((N : ℤ) + 2 * k : ℤ) : κ) * ((((N : ℤ) - k : ℤ) : κ)) * dP) * h9k +
          (((k : ℤ) : κ) ^ 2 * (dP + (3 : κ) * c⁻¹ * dM)) * h9
      have hM' : mu * dM = k2 * ((3 : κ) * c * dP + dM) := by
        have h9 : (9 : κ) * (9 : κ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
        dsimp only [mu, k2]
        linear_combination
          (9 : κ) * ((k : ℤ) : κ) ^ 2 * heqM -
          ((((N : ℤ) + 2 * k : ℤ) : κ) * ((((N : ℤ) - k : ℤ) : κ)) * dM) * h9k +
          (((k : ℤ) : κ) ^ 2 * ((3 : κ) * c * dP + dM)) * h9
      have hcM : c⁻¹ * (mu * dM) = k2 * ((3 : κ) * dP + c⁻¹ * dM) := by
        rw [hM']
        calc c⁻¹ * (k2 * ((3 : κ) * c * dP + dM))
            = (3 : κ) * k2 * (c⁻¹ * c) * dP + k2 * (c⁻¹ * dM) := by ring
          _ = k2 * ((3 : κ) * dP + c⁻¹ * dM) := by rw [inv_mul_cancel₀ hc_ne]; ring
      have hS_eq : (mu - 4 * k2) * (dP + c⁻¹ * dM) = 0 := by
        linear_combination hP' + hcM
      have hD_eq : (mu + 2 * k2) * (dP - c⁻¹ * dM) = 0 := by
        linear_combination hP' - hcM
      have hfac1 : mu - 4 * k2 =
          ((((N : ℤ) + 3 * k : ℤ) : κ)) * ((((N : ℤ) - 2 * k : ℤ) : κ)) := by
        dsimp only [mu, k2]; push_cast; ring
      have hfac2 : mu + 2 * k2 =
          (((N : ℤ) : κ)) * ((((N : ℤ) + k : ℤ) : κ)) := by
        dsimp only [mu, k2]; push_cast; ring
      have hfac1_ne : mu - 4 * k2 ≠ 0 := by
        rw [hfac1]
        exact mul_ne_zero
          (Int.cast_ne_zero.mpr (by omega))
          (Int.cast_ne_zero.mpr (fun h0 => hN_nd ⟨2, by omega⟩))
      have hfac2_ne : mu + 2 * k2 ≠ 0 := by
        rw [hfac2]
        exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))
      have hS0 : dP + c⁻¹ * dM = 0 := (mul_eq_zero.mp hS_eq).resolve_left hfac1_ne
      have hD0 : dP - c⁻¹ * dM = 0 := (mul_eq_zero.mp hD_eq).resolve_left hfac2_ne
      have hdP0 : dP = 0 := by
        apply mul_left_cancel₀ (by norm_num : (2 : κ) ≠ 0)
        linear_combination hS0 + hD0
      have hdM0 : dM = 0 := by
        apply mul_left_cancel₀ (inv_ne_zero hc_ne)
        linear_combination hS0 - hdP0
      exact ⟨hdP0, hdM0⟩
    -- Apply `hsolve_pair` to `(tuP.coeff N, tuM.coeff N)` and `(tvP.coeff N, tvM.coeff N)`:
    have hcoeff_neg2 : ∀ a b : LaurentSeries κ,
        (-2 * a * b).coeff ((N : ℤ) - 4 * k) = -2 * (a * b).coeff ((N : ℤ) - 4 * k) := fun a b => by
      rw [mul_assoc, hneg2, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    have hcoeff_pos2 : ∀ a b : LaurentSeries κ,
        (2 * a * b).coeff ((N : ℤ) - 4 * k) = 2 * (a * b).coeff ((N : ℤ) - 4 * k) := fun a b => by
      rw [mul_assoc, ← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
          HahnSeries.coeff_single_zero_mul]
    have hcoeff_neg1 : ∀ a b : LaurentSeries κ,
        (-a * b).coeff ((N : ℤ) - 4 * k) = -(a * b).coeff ((N : ℤ) - 4 * k) := fun a b => by
      rw [coeff_neg_mul]
    have hu_pair0 : tuP.coeff (N : ℤ) = 0 ∧ tuM.coeff (N : ℤ) = 0 := by
      apply hsolve_pair
      · have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNP_u
        change (M.Dt (M.Dt uP)).coeff ((N : ℤ) - 4 * k) =
          (-2 * (M.r 0) ^ 3 * uP - (M.r 1) ^ 3 * vP + (M.r 3) ^ 3 * w3P + EuP).coeff ((N : ℤ) - 4 * k) at hc
        rw [hnorm.coeff_Dt_sq uP ((N : ℤ) - 4 * k), hmt_3k,
            show ((N : ℤ) - 4 * k + 2 * (3 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
            show ((N : ℤ) - 4 * k + 3 * k : ℤ) = (N : ℤ) - k by omega,
            show uP.coeff ((N : ℤ) + 2 * k) = tuP.coeff (N : ℤ) by
              dsimp only [tuP]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul],
            HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
            hEuP_0, add_zero, hcoeff_neg2, hF0.1, hF1.1, hF3.1,
            HahnSeries.coeff_sub, HahnSeries.coeff_sub] at hc
        convert hc using 1; ring
      · have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNM_u
        change (M.Dt (M.Dt uM)).coeff ((N : ℤ) - 4 * k) =
          (-2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM + (M.r 3) ^ 3 * w3M + EuM).coeff ((N : ℤ) - 4 * k) at hc
        rw [hnorm.coeff_Dt_sq uM ((N : ℤ) - 4 * k), hmt_3k,
            show ((N : ℤ) - 4 * k + 2 * (3 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
            show ((N : ℤ) - 4 * k + 3 * k : ℤ) = (N : ℤ) - k by omega,
            show uM.coeff ((N : ℤ) + 2 * k) = tuM.coeff (N : ℤ) by
              dsimp only [tuM]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul],
            HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
            hEuM_0, add_zero, hcoeff_neg2, hF0.2, hF1.2, hF3.2,
            HahnSeries.coeff_sub, HahnSeries.coeff_sub] at hc
        convert hc using 1; ring
    have hv_pair0 : tvP.coeff (N : ℤ) = 0 ∧ tvM.coeff (N : ℤ) = 0 := by
      apply hsolve_pair
      · have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNP_v
        change (M.Dt (M.Dt vP)).coeff ((N : ℤ) - 4 * k) =
          (-(M.r 0) ^ 3 * uP - 2 * (M.r 1) ^ 3 * vP - (M.r 3) ^ 3 * w3P + EvP).coeff ((N : ℤ) - 4 * k) at hc
        rw [hnorm.coeff_Dt_sq vP ((N : ℤ) - 4 * k), hmt_3k,
            show ((N : ℤ) - 4 * k + 2 * (3 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
            show ((N : ℤ) - 4 * k + 3 * k : ℤ) = (N : ℤ) - k by omega,
            show vP.coeff ((N : ℤ) + 2 * k) = tvP.coeff (N : ℤ) by
              dsimp only [tvP]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul],
            HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            hcoeff_neg1, hEvP_0, add_zero, hcoeff_pos2, hF0.1, hF1.1, hF3.1,
            HahnSeries.coeff_sub, HahnSeries.coeff_sub] at hc
        convert hc using 1; ring
      · have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNM_v
        change (M.Dt (M.Dt vM)).coeff ((N : ℤ) - 4 * k) =
          (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM - (M.r 3) ^ 3 * w3M + EvM).coeff ((N : ℤ) - 4 * k) at hc
        rw [hnorm.coeff_Dt_sq vM ((N : ℤ) - 4 * k), hmt_3k,
            show ((N : ℤ) - 4 * k + 2 * (3 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
            show ((N : ℤ) - 4 * k + 3 * k : ℤ) = (N : ℤ) - k by omega,
            show vM.coeff ((N : ℤ) + 2 * k) = tvM.coeff (N : ℤ) by
              dsimp only [tvM]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul],
            HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            hcoeff_neg1, hEvM_0, add_zero, hcoeff_pos2, hF0.2, hF1.2, hF3.2,
            HahnSeries.coeff_sub, HahnSeries.coeff_sub] at hc
        convert hc using 1; ring
    exact hN_bad ⟨hqP3_N0, hqM3_N0, hu_pair0.1, hv_pair0.1, hu_pair0.2, hv_pair0.2⟩
  have hq_van : ∀ (i : Fin 4) (m : ℤ), ¬(k ∣ m) →
      (M.qP i).coeff m = 0 ∧ (M.qM i).coeff m = 0 := fun i m hnd =>
    hq_from_6 (m + 1) (fun l _ hl => h6_all l hl) i m (by omega) hnd
  -- Deflate `z^k ↦ X` with `k.toNat ≥ 1` and `m' = 3`:
  have hk_nat_pos : 1 ≤ k.toNat := by omega
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hd_dvd : ∀ e : Fin 6, ((k.toNat : ℕ) : ℤ) ∣ (M.d e).order := by
    rw [hk_cast]
    intro e
    fin_cases e
    · change k ∣ (M.d 0).order; rw [hs0_eq, hs_2k]; exact ⟨2, by ring⟩
    · change k ∣ (M.d 1).order; rw [hs1_eq, hs_2k]; exact ⟨2, by ring⟩
    · change k ∣ (M.d 2).order; rw [hn2]; exact dvd_zero k
    · change k ∣ (M.d 3).order; rw [hs3_eq, hs_2k]; exact ⟨2, by ring⟩
    · change k ∣ (M.d 4).order; rw [hn4]; exact dvd_zero k
    · change k ∣ (M.d 5).order; rw [hn5]; exact dvd_zero k
  obtain ⟨_, M0, hnorm0, hU0, hL0, hm0, hq0_c, hd0_ord, hrd0_c⟩ :=
    M.exists_deflatedTime hnorm (k := k.toNat) (m' := 3) hk_nat_pos (by omega)
      (by rw [hk_cast, hmt_3k]; ring) hd_dvd (by rwa [hk_cast])
  have hk_ne_0 : k ≠ 0 := by omega
  have hd0_0 : (M0.d 0).order = 2 := by
    have h := hd0_ord 0; rw [hk_cast, hs0_eq, hs_2k, mul_comm 2 k] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_1 : (M0.d 1).order = 2 := by
    have h := hd0_ord 1; rw [hk_cast, hs1_eq, hs_2k, mul_comm 2 k] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_2 : (M0.d 2).order = 0 := by
    have h := hd0_ord 2; rw [hk_cast, hn2] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hd0_3 : (M0.d 3).order = 2 := by
    have h := hd0_ord 3; rw [hk_cast, hs3_eq, hs_2k, mul_comm 2 k] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_4 : (M0.d 4).order = 0 := by
    have h := hd0_ord 4; rw [hk_cast, hn4] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hd0_5 : (M0.d 5).order = 0 := by
    have h := hd0_ord 5; rw [hk_cast, hn5] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hsubP_c : ∀ (i j : Fin 4) (n : ℤ),
      (M0.qP j - M0.qP i).coeff n = (M.qP j - M.qP i).coeff (k * n) := fun i j n => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, ← hk_cast, (hq0_c j n).1, (hq0_c i n).1]
  have hsubM_c : ∀ (i j : Fin 4) (n : ℤ),
      (M0.qM j - M0.qM i).coeff n = (M.qM j - M.qM i).coeff (k * n) := fun i j n => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, ← hk_cast, (hq0_c j n).2, (hq0_c i n).2]
  have hr0_m2 : ∀ e : Fin 6, (M0.r e).coeff (-2) = (M.r e).coeff (-s) := fun e => by
    rw [(hrd0_c e (-2)).1, hk_cast, hs_2k]; congr 1; ring
  have ha0_2k : a0 = k * 2 := by dsimp only [p] at hp_eq_2k; rw [hp_eq_2k]; ring
  have hb0_2k : b0 = k * 2 := by dsimp only [q] at hq_eq_2k; rw [hq_eq_2k]; ring
  refine ⟨M0, hnorm0, hU0, hL0, hm0, hd0_0, hd0_1, hd0_3, hd0_2, hd0_4, hd0_5,
    (order_sub_of_coeff_mul_eq hk_pos huP_ne ha0_2k (hsubP_c 0 1)).2,
    (order_sub_of_coeff_mul_eq hk_pos hvP_ne (ha_all.1.trans ha0_2k) (hsubP_c 0 2)).2,
    (order_sub_of_coeff_mul_eq hk_pos hw3P_ne (ha_all.2.1.trans ha0_2k) (hsubP_c 1 2)).2,
    (order_sub_of_coeff_mul_eq hk_pos huM_ne hb0_2k (hsubM_c 0 1)).2,
    (order_sub_of_coeff_mul_eq hk_pos hvM_ne (ha_all.2.2.1.trans hb0_2k) (hsubM_c 0 2)).2,
    (order_sub_of_coeff_mul_eq hk_pos hw3M_ne (ha_all.2.2.2.trans hb0_2k) (hsubM_c 1 2)).2,
    by rw [hr0_m2 0]; exact hκ0_cube,
    by rw [hr0_m2 1]; exact hκ1_cube,
    by rw [hr0_m2 3]; exact hκ3_cube,
    by rw [hr0_m2 0, hr0_m2 1, hr0_m2 3]; exact hκ_sum⟩

set_option maxHeartbeats 1000000 in
/-- **Normalized Nontrue Triangle Classification & Root-Time Deflation (`k ↦ 1`, `0 sorry`):**
Any normalized `+`-nonvanishing Nontrue Triangle on `{0, 1, 3}` (`{2, 4, 5}` order `0`) has
`s 0 = s 1 = s 3 = k`, `M.m_t = 2 * k`, `(qM j - qM i).order = 2 * k` on `{0, 1, 2}`, and deflates
via `exists_deflatedTime` to a `k = 1` Normalized Order-`1/2` Nontrue Triangle `M0` (`M0.m_t = 2`,
`saari_equal_mass.tex:3715–3736`). -/
lemma canonical_nontrue_triangle_normalized (M : FiniteInertialLaurentModel κ)
    (hnorm : M.IsNormalizedTime)
    (hz0 : 1 ≤ (M.d 0).order) (hz1 : 1 ≤ (M.d 1).order) (hn2 : (M.d 2).order = 0)
    (hz3 : 1 ≤ (M.d 3).order) (hn4 : (M.d 4).order = 0) (hn5 : (M.d 5).order = 0)
    (huP0 : (M.qP 1 - M.qP 0).coeff 0 ≠ 0)
    (hvP0 : (M.qP 2 - M.qP 0).coeff 0 ≠ 0)
    (hwP0 : (M.qP 2 - M.qP 1).coeff 0 ≠ 0)
    (_huM0 : (M.qM 1 - M.qM 0).coeff 0 = 0)
    (_hvM0 : (M.qM 2 - M.qM 0).coeff 0 = 0) :
    ∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      M0.L0 = M.L0 ∧
      M0.m_t = 2 ∧
      (M0.d 0).order = 1 ∧ (M0.d 1).order = 1 ∧ (M0.d 3).order = 1 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 1).coeff 0 ≠ 0 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2 := by
  let uP := M.qP 1 - M.qP 0; let uM := M.qM 1 - M.qM 0
  let vP := M.qP 2 - M.qP 0; let vM := M.qM 2 - M.qM 0
  let w3P := M.qP 2 - M.qP 1; let w3M := M.qM 2 - M.qM 1
  have hw3P_eq : w3P = vP - uP := by dsimp only [w3P, vP, uP]; ring
  have hw3M_eq : w3M = vM - uM := by dsimp only [w3M, vM, uM]; ring
  have huP_nn : ((0 : ℤ) : WithTop ℤ) ≤ uP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 1) (M.qP_orderTop_nonneg 0)
  have hvP_nn : ((0 : ℤ) : WithTop ℤ) ≤ vP.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 0)
  have hw3P_nn : ((0 : ℤ) : WithTop ℤ) ≤ w3P.orderTop :=
    orderTop_sub_ge (M.qP_orderTop_nonneg 2) (M.qP_orderTop_nonneg 1)
  obtain ⟨huP_ne, huP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huP_nn, huP0⟩
  obtain ⟨hvP_ne, hvP_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvP_nn, hvP0⟩
  obtain ⟨hw3P_ne, hw3P_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hw3P_nn, hwP0⟩
  have hu_prod : uP * uM = M.ZL 0 := (M.ZL_eq_qP_sub_mul_qM_sub 0).symm
  have hv_prod : vP * vM = M.ZL 1 := (M.ZL_eq_qP_sub_mul_qM_sub 1).symm
  have hw_prod : w3P * w3M = M.ZL 3 := (M.ZL_eq_qP_sub_mul_qM_sub 3).symm
  have hZ_ge : ∀ e : Fin 6, ((2 * (M.d e).order : ℤ) : WithTop ℤ) ≤ (M.ZL e).orderTop := fun e => by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.ZL_ne_zero e), (M.order_ZL_and_coeff e).1]
  obtain ⟨huM_ge0, huM_c0⟩ := orderTop_and_coeff_of_mul_eq huP_ne huP_ord0 (hZ_ge 0) hu_prod
  obtain ⟨hvM_ge0, hvM_c0⟩ := orderTop_and_coeff_of_mul_eq hvP_ne hvP_ord0 (hZ_ge 1) hv_prod
  obtain ⟨hwM_ge0, hwM_c0⟩ := orderTop_and_coeff_of_mul_eq hw3P_ne hw3P_ord0 (hZ_ge 3) hw_prod
  rw [sub_zero] at huM_ge0 huM_c0 hvM_ge0 hvM_c0 hwM_ge0 hwM_c0
  have huM_ne_c : uM.coeff (2 * (M.d 0).order) ≠ 0 := by
    rw [huM_c0, (M.order_ZL_and_coeff 0).2]
    have hκ : (M.r 0).coeff (-(M.d 0).order) ≠ 0 := by
      rw [← (M.order_r_and_coeff 0).1]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ)) (inv_ne_zero huP0)
  have hvM_ne_c : vM.coeff (2 * (M.d 1).order) ≠ 0 := by
    rw [hvM_c0, (M.order_ZL_and_coeff 1).2]
    have hκ : (M.r 1).coeff (-(M.d 1).order) ≠ 0 := by
      rw [← (M.order_r_and_coeff 1).1]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ)) (inv_ne_zero hvP0)
  have hwM_ne_c : w3M.coeff (2 * (M.d 3).order) ≠ 0 := by
    rw [hwM_c0, (M.order_ZL_and_coeff 3).2]
    have hκ : (M.r 3).coeff (-(M.d 3).order) ≠ 0 := by
      rw [← (M.order_r_and_coeff 3).1]; exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hκ)) (inv_ne_zero hwP0)
  obtain ⟨huM_ne, huM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨huM_ge0, huM_ne_c⟩
  obtain ⟨hvM_ne, hvM_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hvM_ge0, hvM_ne_c⟩
  obtain ⟨hw3M_ne, hw3M_ord0⟩ := order_eq_iff_orderTop_and_coeff.mpr ⟨hwM_ge0, hwM_ne_c⟩
  -- Step B1: `s 0 = s 1 ∧ s 1 = s 3`:
  have hs3_min : min (M.d 0).order (M.d 1).order ≤ (M.d 3).order := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 0).order (M.d 1).order ≤ 2 * (M.d 1).order)).trans hvM_ge0)
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 0).order (M.d 1).order ≤ 2 * (M.d 0).order)).trans huM_ge0)
    rw [← hw3M_eq, ← HahnSeries.order_eq_orderTop_of_ne_zero hw3M_ne, hw3M_ord0, WithTop.coe_le_coe] at h
    omega
  have hs1_min : min (M.d 0).order (M.d 3).order ≤ (M.d 1).order := by
    have h := orderTop_add_ge
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 0).order (M.d 3).order ≤ 2 * (M.d 0).order)).trans huM_ge0)
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 0).order (M.d 3).order ≤ 2 * (M.d 3).order)).trans hwM_ge0)
    rw [show uM + w3M = vM by rw [hw3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hvM_ne, hvM_ord0, WithTop.coe_le_coe] at h
    omega
  have hs0_min : min (M.d 1).order (M.d 3).order ≤ (M.d 0).order := by
    have h := orderTop_sub_ge
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 1).order (M.d 3).order ≤ 2 * (M.d 1).order)).trans hvM_ge0)
      ((WithTop.coe_le_coe.mpr (by omega : 2 * min (M.d 1).order (M.d 3).order ≤ 2 * (M.d 3).order)).trans hwM_ge0)
    rw [show vM - w3M = uM by rw [hw3M_eq]; ring,
        ← HahnSeries.order_eq_orderTop_of_ne_zero huM_ne, huM_ord0, WithTop.coe_le_coe] at h
    omega
  have hs_all_eq : (M.d 1).order = (M.d 0).order ∧ (M.d 3).order = (M.d 0).order := by
    by_contra hnot
    -- If not all three are equal, ultrametric minimum attained twice means one is strictly largest!
    rcases lt_trichotomy (M.d 0).order (M.d 1).order with h01 | h01 | h01
    · have h03 : (M.d 3).order = (M.d 0).order := by omega
      apply M.no_unique_maximal_vanishing_edge hz1 rfl
      intro e he; fin_cases e
      · exact h01
      · exact absurd rfl he
      · change (M.d 2).order < (M.d 1).order; omega
      · change (M.d 3).order < (M.d 1).order; omega
      · change (M.d 4).order < (M.d 1).order; omega
      · change (M.d 5).order < (M.d 1).order; omega
    · have h03_lt : (M.d 0).order < (M.d 3).order := by omega
      apply M.no_unique_maximal_vanishing_edge hz3 rfl
      intro e he; fin_cases e
      · exact h03_lt
      · change (M.d 1).order < (M.d 3).order; omega
      · change (M.d 2).order < (M.d 3).order; omega
      · exact absurd rfl he
      · change (M.d 4).order < (M.d 3).order; omega
      · change (M.d 5).order < (M.d 3).order; omega
    · apply M.no_unique_maximal_vanishing_edge hz0 rfl
      intro e he; fin_cases e
      · exact absurd rfl he
      · exact h01
      · change (M.d 2).order < (M.d 0).order; omega
      · change (M.d 3).order < (M.d 0).order; omega
      · change (M.d 4).order < (M.d 0).order; omega
      · change (M.d 5).order < (M.d 0).order; omega
  let k := (M.d 0).order
  have hk_pos : 1 ≤ k := hz0
  have hs0_k : (M.d 0).order = k := rfl
  have hs1_k : (M.d 1).order = k := hs_all_eq.1
  have hs3_k : (M.d 3).order = k := hs_all_eq.2
  have huM_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ uM.orderTop := huM_ge0
  have hvM_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ vM.orderTop := by rwa [hs1_k] at hvM_ge0
  have hwM_ge : ((2 * k : ℤ) : WithTop ℤ) ≤ w3M.orderTop := by rwa [hs3_k] at hwM_ge0
  -- Unpack Newton equations once:
  have hr_ext_nn : ∀ e ∈ ({2, 4, 5} : Finset (Fin 6)),
      ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop := by
    intro e he
    have he0 : (M.d e).order = 0 := by
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hn2
      · rcases Finset.mem_insert.mp he with rfl | he
        · exact hn4
        · rcases Finset.mem_singleton.mp he with rfl; exact hn5
    have hr1 : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
          (M.order_r_and_coeff e).1, he0, neg_zero]
    have hr2 : ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (0 : ℤ) = 0 + 0 by omega]; exact orderTop_mul_ge hr1 hr1
    rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring, show (0 : ℤ) = 0 + 0 by omega]
    exact orderTop_mul_ge hr2 hr1
  have hNewt : ∀ (q : Fin 4 → LaurentSeries κ),
      (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
      (∀ i : Fin 4, M.Dt (M.Dt (q i)) =
        ∑ j ∈ Finset.univ.erase i, (M.r (edgeOfPair i j)) ^ 3 * (q j - q i)) →
      ∃ Eu Ev : LaurentSeries κ,
        (((0 : ℤ) : WithTop ℤ) ≤ Eu.orderTop) ∧
        (((0 : ℤ) : WithTop ℤ) ≤ Ev.orderTop) ∧
        M.Dt (M.Dt (q 1 - q 0)) =
          -2 * (M.r 0) ^ 3 * (q 1 - q 0) - (M.r 1) ^ 3 * (q 2 - q 0) +
            (M.r 3) ^ 3 * (q 2 - q 1) + Eu ∧
        M.Dt (M.Dt (q 2 - q 0)) =
          -(M.r 0) ^ 3 * (q 1 - q 0) - 2 * (M.r 1) ^ 3 * (q 2 - q 0) -
            (M.r 3) ^ 3 * (q 2 - q 1) + Ev ∧
        M.Dt (M.Dt (q 3)) =
          (M.r 2) ^ 3 * (q 0 - q 3) + (M.r 4) ^ 3 * (q 1 - q 3) + (M.r 5) ^ 3 * (q 2 - q 3) ∧
        Eu = (M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0) ∧
        Ev = (M.r 5) ^ 3 * (q 3 - q 2) - (M.r 2) ^ 3 * (q 3 - q 0) := by
    intro q hq hNw
    have h0 := hNw 0; have h1 := hNw 1; have h2 := hNw 2; have h3 := hNw 3
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_four, sub_self, mul_zero,
      sub_zero, edgeOfPair_01, edgeOfPair_10, edgeOfPair_02, edgeOfPair_20, edgeOfPair_03,
      edgeOfPair_30, edgeOfPair_12, edgeOfPair_21, edgeOfPair_13, edgeOfPair_31, edgeOfPair_23,
      edgeOfPair_32] at h0 h1 h2 h3
    change M.Dt (M.Dt (q 0)) = _ at h0
    change M.Dt (M.Dt (q 1)) = _ at h1
    change M.Dt (M.Dt (q 2)) = _ at h2
    change M.Dt (M.Dt (q 3)) = _ at h3
    have hterm : ∀ (e : Fin 6), e ∈ ({2, 4, 5} : Finset (Fin 6)) → ∀ a b : Fin 4,
        ((0 : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3 * (q a - q b)).orderTop := fun e he a b => by
      rw [show (0 : ℤ) = 0 + 0 by omega]
      exact orderTop_mul_ge (hr_ext_nn e he) (orderTop_sub_ge (hq a) (hq b))
    refine ⟨(M.r 4) ^ 3 * (q 3 - q 1) - (M.r 2) ^ 3 * (q 3 - q 0),
      (M.r 5) ^ 3 * (q 3 - q 2) - (M.r 2) ^ 3 * (q 3 - q 0),
      orderTop_sub_ge (hterm 4 (by decide) 3 1) (hterm 2 (by decide) 3 0),
      orderTop_sub_ge (hterm 5 (by decide) 3 2) (hterm 2 (by decide) 3 0),
      by rw [M.Dt_sub, M.Dt_sub, h1, h0]; ring,
      by rw [M.Dt_sub, M.Dt_sub, h2, h0]; ring,
      by rw [h3]; ring, rfl, rfl⟩
  obtain ⟨EuP, EvP, hEuP, hEvP, hNP_u, hNP_v, hNP_3, hEuP_def, hEvP_def⟩ :=
    hNewt M.qP M.qP_orderTop_nonneg M.hNewton_plus
  obtain ⟨EuM, EvM, hEuM, hEvM, hNM_u, hNM_v, hNM_3, hEuM_def, hEvM_def⟩ :=
    hNewt M.qM M.qM_orderTop_nonneg M.hNewton_minus
  -- Step B2: `M.m_t = 2 * k`:
  let κ0 : κ := (M.r 0).coeff (-k)
  let κ1 : κ := (M.r 1).coeff (-k)
  let κ3 : κ := (M.r 3).coeff (-k)
  have hκ0_ne : κ0 ≠ 0 := by
    dsimp only [κ0, k]; rw [← (M.order_r_and_coeff 0).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 0)
  have hκ1_ne : κ1 ≠ 0 := by
    dsimp only [κ1]; rw [← hs1_k, ← (M.order_r_and_coeff 1).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 1)
  have hκ3_ne : κ3 ≠ 0 := by
    dsimp only [κ3]; rw [← hs3_k, ← (M.order_r_and_coeff 3).1]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero 3)
  have hκ_sum : κ0 + κ1 + κ3 = 0 := by
    have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-k)) M.hr_sum
    have hrhs : (HahnSeries.C (algebraMap ℂ κ (M.U0 : ℂ)) : LaurentSeries κ).coeff (-k) = 0 := by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
    have ho : ∀ (e : Fin 6), (M.d e).order = 0 → (M.r e).coeff (-k) = 0 := fun e he0 => by
      have hge : ((0 : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, he0, neg_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : -k < 0)).trans_le hge)
    rw [Fin.sum_univ_six] at hc
    simp only [HahnSeries.coeff_add, ho 2 hn2, ho 4 hn4, ho 5 hn5, add_zero, hrhs] at hc
    exact hc
  let xu : κ := uP.coeff 0; let xv : κ := vP.coeff 0
  let yu : κ := uM.coeff (2 * k); let yv : κ := vM.coeff (2 * k)
  have hprod0 : xu * yu = (κ0⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop huP_nn huM_ge
    rw [zero_add, hu_prod, (M.order_ZL_and_coeff 0).2] at hcm; exact hcm.symm
  have hprod1 : xv * yv = (κ1⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hvP_nn hvM_ge
    rw [zero_add, hv_prod, ← hs1_k, (M.order_ZL_and_coeff 1).2, hs1_k] at hcm; exact hcm.symm
  have hprod3 : (xv - xu) * (yv - yu) = (κ3⁻¹) ^ 2 := by
    have hcm := coeff_mul_at_sum_orderTop hw3P_nn hwM_ge
    have hwP_c : w3P.coeff 0 = xv - xu := by rw [hw3P_eq, HahnSeries.coeff_sub]
    have hwM_c : w3M.coeff (2 * k) = yv - yu := by rw [hw3M_eq, HahnSeries.coeff_sub]
    rw [zero_add, hwP_c, hwM_c, hw_prod, ← hs3_k, (M.order_ZL_and_coeff 3).2, hs3_k] at hcm
    exact hcm.symm
  have hr_tri3 : ∀ (e : Fin 6), (M.d e).order = k →
      (((-3 * k : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 3).orderTop) ∧
      ((M.r e) ^ 3).coeff (-3 * k) = ((M.r e).coeff (-k)) ^ 3 := by
    intro e hse
    have h1 : ((-k : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
      rw [← hse, ← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e), (M.order_r_and_coeff e).1]
    have h2 : ((-2 * k : ℤ) : WithTop ℤ) ≤ ((M.r e) ^ 2).orderTop := by
      rw [sq, show (-2 * k : ℤ) = -k + -k by omega]; exact orderTop_mul_ge h1 h1
    have h2c : ((M.r e) ^ 2).coeff (-2 * k) = ((M.r e).coeff (-k)) ^ 2 := by
      have hcm := coeff_mul_at_sum_orderTop h1 h1
      rw [← sq, ← sq, show (-k + -k : ℤ) = -2 * k by omega] at hcm; exact hcm
    refine ⟨?_, ?_⟩
    · rw [show (M.r e) ^ 3 = (M.r e) ^ 2 * M.r e by ring,
          show (-3 * k : ℤ) = -2 * k + -k by omega]
      exact orderTop_mul_ge h2 h1
    · have hcm := coeff_mul_at_sum_orderTop h2 h1
      rw [show (M.r e) ^ 2 * M.r e = (M.r e) ^ 3 by ring,
          show (-2 * k + -k : ℤ) = -3 * k by omega, h2c] at hcm
      rw [hcm]; ring
  have hr0_3 := hr_tri3 0 hs0_k
  have hr1_3 := hr_tri3 1 hs1_k
  have hr3_3 := hr_tri3 3 hs3_k
  have hneg2 : (-2 : LaurentSeries κ) = HahnSeries.C (-2 : κ) := by
    rw [map_neg (HahnSeries.C : κ →+* LaurentSeries κ),
        map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2]
  have htri_rhs : ∀ (u v w E1 E2 : LaurentSeries κ) (m : ℤ),
      m < 3 * k →
      w = v - u →
      ((m : ℤ) : WithTop ℤ) ≤ u.orderTop →
      ((m : ℤ) : WithTop ℤ) ≤ v.orderTop →
      ((m : ℤ) : WithTop ℤ) ≤ w.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ E1.orderTop →
      ((0 : ℤ) : WithTop ℤ) ≤ E2.orderTop →
      (((-3 * k + m : ℤ) : WithTop ℤ) ≤
        (-2 * (M.r 0) ^ 3 * u - (M.r 1) ^ 3 * v + (M.r 3) ^ 3 * w + E1).orderTop) ∧
      (-2 * (M.r 0) ^ 3 * u - (M.r 1) ^ 3 * v + (M.r 3) ^ 3 * w + E1).coeff (-3 * k + m) =
        triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) (u.coeff m) (v.coeff m) ∧
      (((-3 * k + m : ℤ) : WithTop ℤ) ≤
        (-(M.r 0) ^ 3 * u - 2 * (M.r 1) ^ 3 * v - (M.r 3) ^ 3 * w + E2).orderTop) ∧
      (-(M.r 0) ^ 3 * u - 2 * (M.r 1) ^ 3 * v - (M.r 3) ^ 3 * w + E2).coeff (-3 * k + m) =
        triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) (u.coeff m) (v.coeff m) := by
    intro u v w E1 E2 m hm_lt hw_eq hu_m hv_m hw_m hE1 hE2
    have h0g : ((-3 * k + m : ℤ) : WithTop ℤ) ≤ ((M.r 0) ^ 3 * u).orderTop :=
      orderTop_mul_ge hr0_3.1 hu_m
    have h1g : ((-3 * k + m : ℤ) : WithTop ℤ) ≤ ((M.r 1) ^ 3 * v).orderTop :=
      orderTop_mul_ge hr1_3.1 hv_m
    have h3g : ((-3 * k + m : ℤ) : WithTop ℤ) ≤ ((M.r 3) ^ 3 * w).orderTop :=
      orderTop_mul_ge hr3_3.1 hw_m
    have h0c : ((M.r 0) ^ 3 * u).coeff (-3 * k + m) = κ0 ^ 3 * u.coeff m := by
      have hcm := coeff_mul_at_sum_orderTop hr0_3.1 hu_m; rwa [hr0_3.2] at hcm
    have h1c : ((M.r 1) ^ 3 * v).coeff (-3 * k + m) = κ1 ^ 3 * v.coeff m := by
      have hcm := coeff_mul_at_sum_orderTop hr1_3.1 hv_m; rwa [hr1_3.2] at hcm
    have h3c : ((M.r 3) ^ 3 * w).coeff (-3 * k + m) = κ3 ^ 3 * (v.coeff m - u.coeff m) := by
      have hcm := coeff_mul_at_sum_orderTop hr3_3.1 hw_m
      rw [hr3_3.2] at hcm; rw [hcm, hw_eq, HahnSeries.coeff_sub]
    have h2u_g : ((-3 * k + m : ℤ) : WithTop ℤ) ≤ (-2 * (M.r 0) ^ 3 * u).orderTop := by
      rw [hneg2, mul_assoc]; exact (WithTop.coe_le_coe.mpr (by omega)).trans
        (orderTop_mul_ge (orderTop_C_nonneg _) h0g)
    have h2v_g : ((-3 * k + m : ℤ) : WithTop ℤ) ≤ (2 * (M.r 1) ^ 3 * v).orderTop := by
      rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, mul_assoc]
      exact (WithTop.coe_le_coe.mpr (by omega)).trans (orderTop_mul_ge (orderTop_C_nonneg _) h1g)
    have h2u_c : (-2 * (M.r 0) ^ 3 * u).coeff (-3 * k + m) = -2 * κ0 ^ 3 * u.coeff m := by
      rw [hneg2, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, h0c]; ring
    have h2v_c : (2 * (M.r 1) ^ 3 * v).coeff (-3 * k + m) = 2 * κ1 ^ 3 * v.coeff m := by
      rw [← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, mul_assoc,
          HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, h1c]; ring
    refine ⟨orderTop_add_ge (orderTop_add_ge (orderTop_sub_ge h2u_g h1g) h3g)
        ((WithTop.coe_le_coe.mpr (by omega)).trans hE1),
      ?_,
      orderTop_add_ge (orderTop_sub_ge (orderTop_sub_ge
        (by rw [orderTop_neg_mul_eq]; exact h0g) h2v_g) h3g)
        ((WithTop.coe_le_coe.mpr (by omega)).trans hE2),
      ?_⟩
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
          h2u_c, h1c, h3c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hE1),
          add_zero]; dsimp only [triFu]
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          coeff_neg_mul, h0c, h2v_c, h3c,
          HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hE2),
          add_zero]; dsimp only [triFv]; ring
  obtain ⟨_, hrhs_uP_c, _, hrhs_vP_c⟩ :=
    htri_rhs uP vP w3P EuP EvP 0 (by omega) hw3P_eq huP_nn hvP_nn hw3P_nn hEuP hEvP
  obtain ⟨hrhs_uM_ge, hrhs_uM_c, _, hrhs_vM_c⟩ :=
    htri_rhs uM vM w3M EuM EvM (2 * k) (by omega) hw3M_eq huM_ge hvM_ge hwM_ge hEuM hEvM
  rw [add_zero, ← hNP_u] at hrhs_uP_c
  rw [add_zero, ← hNP_v] at hrhs_vP_c
  rw [← hNM_u] at hrhs_uM_ge hrhs_uM_c
  rw [← hNM_v] at hrhs_vM_c
  have hlhs_uP_holo := hnorm.orderTop_Dt_sq_of_holo huP_nn
  have hlhs_vP_holo := hnorm.orderTop_Dt_sq_of_holo hvP_nn
  obtain ⟨hlhs_uM_ge, hlhs_uM_c⟩ := hnorm.orderTop_Dt_sq_and_coeff huM_ge
  obtain ⟨hlhs_vM_ge, hlhs_vM_c⟩ := hnorm.orderTop_Dt_sq_and_coeff hvM_ge
  have hmt_eq_2k : M.m_t = 2 * k := by
    rcases lt_trichotomy (3 * k) (2 * M.m_t) with hlt | heq | hgt
    · by_contra hne
      have huM_Dt := (hnorm.order_Dt_sq_of_ne_m_t huM_ne (by rw [huM_ord0]; omega)
        (by rw [huM_ord0]; exact Ne.symm hne)).2.2.2
      rw [huM_ord0] at huM_Dt
      exact huM_Dt (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : 2 * k - 2 * M.m_t < -3 * k + 2 * k)).trans_le hrhs_uM_ge))
    · exfalso
      have hFuP : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = 0 := by
        rw [← hrhs_uP_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega : -3 * k < 1 - 2 * M.m_t)).trans_le hlhs_uP_holo)
      let lamM : κ := ((((M.m_t : ℤ) : κ)⁻¹) ^ 2 * ((2 * k : ℤ) : κ) * (((2 * k - M.m_t : ℤ) : κ)))
      have hFuM : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = lamM * yu := by
        rw [← hrhs_uM_c, show -3 * k + 2 * k = 2 * k - 2 * M.m_t by omega, hlhs_uM_c]
      have hFvM : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = lamM * yv := by
        rw [← hrhs_vM_c, show -3 * k + 2 * k = 2 * k - 2 * M.m_t by omega, hlhs_vM_c]
      have hlamM_ne : lamM ≠ 0 := by
        dsimp only [lamM]
        exact mul_ne_zero
          (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr (by omega))))
            (Int.cast_ne_zero.mpr (by omega)))
          (Int.cast_ne_zero.mpr (by omega))
      have hIP := triIP_triFu_triFv_right (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv yu yv
      have hrhs0 : κ0 ^ 3 * (xu * yu) + κ1 ^ 3 * (xv * yv) + κ3 ^ 3 * ((xv - xu) * (yv - yu)) = 0 := by
        rw [hprod0, hprod1, hprod3]
        have hc0 : κ0 ^ 3 * (κ0⁻¹) ^ 2 = κ0 := by
          calc κ0 ^ 3 * (κ0⁻¹) ^ 2 = (κ0 * κ0⁻¹) ^ 2 * κ0 := by ring
            _ = κ0 := by rw [mul_inv_cancel₀ hκ0_ne]; ring
        have hc1 : κ1 ^ 3 * (κ1⁻¹) ^ 2 = κ1 := by
          calc κ1 ^ 3 * (κ1⁻¹) ^ 2 = (κ1 * κ1⁻¹) ^ 2 * κ1 := by ring
            _ = κ1 := by rw [mul_inv_cancel₀ hκ1_ne]; ring
        have hc3 : κ3 ^ 3 * (κ3⁻¹) ^ 2 = κ3 := by
          calc κ3 ^ 3 * (κ3⁻¹) ^ 2 = (κ3 * κ3⁻¹) ^ 2 * κ3 := by ring
            _ = κ3 := by rw [mul_inv_cancel₀ hκ3_ne]; ring
        rw [hc0, hc1, hc3, hκ_sum]
      rw [hFuM, hFvM, hrhs0, mul_zero,
          show triIP xu xv (lamM * yu) (lamM * yv) = lamM * triIP xu xv yu yv by
            dsimp only [triIP]; ring] at hIP
      have hIP0 : (κ0⁻¹) ^ 2 + (κ1⁻¹) ^ 2 + (κ3⁻¹) ^ 2 = 0 := by
        have h := (mul_eq_zero.mp hIP).resolve_left hlamM_ne
        dsimp only [triIP] at h; rwa [hprod0, hprod1, hprod3] at h
      obtain ⟨_, _, _, hscalar⟩ :=
        equal_cubes_of_zero_sum_and_zero_inv_sq_sum hκ0_ne hκ1_ne hκ3_ne hκ_sum hIP0
      have hsc := (hscalar xu xv).1
      rw [hFuP] at hsc
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hκ0_ne)) huP0 hsc.symm
    · exfalso
      have hFuP : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = 0 := by
        rw [← hrhs_uP_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_uP_holo)
      have hFvP : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) xu xv = 0 := by
        rw [← hrhs_vP_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_vP_holo)
      have hFuM : triFu (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = 0 := by
        rw [← hrhs_uM_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_uM_ge)
      have hFvM : triFv (κ0 ^ 3) (κ1 ^ 3) (κ3 ^ 3) yu yv = 0 := by
        rw [← hrhs_vM_c]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr (by omega)).trans_le hlhs_vM_ge)
      exact no_both_tri_zero_force hκ0_ne hκ1_ne hκ3_ne hprod0 hprod1 hprod3 hFuP hFvP hFuM hFvM
  -- Step B3: Root-time divisibility `¬(k ∣ m) → (qP i).coeff m = 0 ∧ (qM i).coeff m = 0`:
  let tuM : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * uM
  let tvM : LaurentSeries κ := HahnSeries.single (-2 * k) 1 * vM
  have htuM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tuM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + 2 * k)).trans
      (orderTop_mul_ge ?_ huM_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have htvM_nn : ((0 : ℤ) : WithTop ℤ) ≤ tvM.orderTop := by
    refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ -2 * k + 2 * k)).trans
      (orderTop_mul_ge ?_ hvM_ge)
    rw [HahnSeries.orderTop_single one_ne_zero]
  have hq_from_6 : ∀ (B : ℤ),
      (∀ l < B, ¬(k ∣ l) →
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        uP.coeff l = 0 ∧ vP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0) →
      ∀ (i : Fin 4) (l : ℤ), l < B → ¬(k ∣ l) →
        (M.qP i).coeff l = 0 ∧ (M.qM i).coeff l = 0 := by
    intro B hB i l hl hndl
    have hl2_nd : ¬(k ∣ (l - 2 * k)) := fun hd =>
      hndl (by have hadd := dvd_add hd (⟨2, by ring⟩ : k ∣ 2 * k); rwa [sub_add_cancel] at hadd)
    have huM_l : uM.coeff l = 0 := by
      have hc : tuM.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.2.2.1
      dsimp only [tuM] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    have hvM_l : vM.coeff l = 0 := by
      have hc : tvM.coeff (l - 2 * k) = 0 := (hB (l - 2 * k) (by omega) hl2_nd).2.2.2.2.2
      dsimp only [tvM] at hc
      rw [HahnSeries.coeff_single_mul, show (l - 2 * k - -2 * k : ℤ) = l by omega, one_mul] at hc
      exact hc
    exact ⟨q_coeff_zero_of_rel_zero M.sum_qP_eq_zero (hB l hl hndl).1
            (hB l hl hndl).2.2.1 (hB l hl hndl).2.2.2.1 i,
           q_coeff_zero_of_rel_zero M.sum_qM_eq_zero (hB l hl hndl).2.1 huM_l hvM_l i⟩
  have h6_all : ∀ (m : ℤ), ¬(k ∣ m) →
      (M.qP 3).coeff m = 0 ∧ (M.qM 3).coeff m = 0 ∧
      uP.coeff m = 0 ∧ vP.coeff m = 0 ∧ tuM.coeff m = 0 ∧ tvM.coeff m = 0 := by
    have h6_neg : ∀ l < (0 : ℤ),
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        uP.coeff l = 0 ∧ vP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0 := fun l hl =>
      ⟨HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le (M.qP_orderTop_nonneg 3)),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le (M.qM_orderTop_nonneg 3)),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le huP_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le hvP_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htuM_nn),
       HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hl).trans_le htvM_nn)⟩
    by_contra hnot
    have hex_min : ∃ N : ℕ,
        (¬(k ∣ (N : ℤ)) ∧
          ¬((M.qP 3).coeff (N : ℤ) = 0 ∧ (M.qM 3).coeff (N : ℤ) = 0 ∧
            uP.coeff (N : ℤ) = 0 ∧ vP.coeff (N : ℤ) = 0 ∧
            tuM.coeff (N : ℤ) = 0 ∧ tvM.coeff (N : ℤ) = 0)) ∧
        ∀ n < N, ¬(k ∣ (n : ℤ)) →
          (M.qP 3).coeff (n : ℤ) = 0 ∧ (M.qM 3).coeff (n : ℤ) = 0 ∧
          uP.coeff (n : ℤ) = 0 ∧ vP.coeff (n : ℤ) = 0 ∧
          tuM.coeff (n : ℤ) = 0 ∧ tvM.coeff (n : ℤ) = 0 := by
      classical
      push Not at hnot
      obtain ⟨m0, hm0_nd, hm0_bad⟩ := hnot
      have hm0_pos : 0 ≤ m0 := by
        by_contra hlt; push Not at hlt
        have h0 := h6_neg m0 hlt
        exact hm0_bad h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2
      let P : ℕ → Prop := fun n => ¬(k ∣ (n : ℤ)) ∧
        ¬((M.qP 3).coeff (n : ℤ) = 0 ∧ (M.qM 3).coeff (n : ℤ) = 0 ∧
          uP.coeff (n : ℤ) = 0 ∧ vP.coeff (n : ℤ) = 0 ∧
          tuM.coeff (n : ℤ) = 0 ∧ tvM.coeff (n : ℤ) = 0)
      have hexP : ∃ n : ℕ, P n := ⟨m0.toNat, by
        dsimp only [P]; rw [Int.toNat_of_nonneg hm0_pos]
        exact ⟨hm0_nd, fun h => hm0_bad h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩⟩
      refine ⟨Nat.find hexP, Nat.find_spec hexP, fun n hn hnd => ?_⟩
      have hmin := Nat.find_min hexP hn
      dsimp only [P] at hmin; push Not at hmin; exact hmin hnd
    obtain ⟨N, ⟨hN_nd, hN_bad⟩, hN_min⟩ := hex_min
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN_nd; exact hN_nd (dvd_zero k)
    have hbelow6 : ∀ l < (N : ℤ), ¬(k ∣ l) →
        (M.qP 3).coeff l = 0 ∧ (M.qM 3).coeff l = 0 ∧
        uP.coeff l = 0 ∧ vP.coeff l = 0 ∧ tuM.coeff l = 0 ∧ tvM.coeff l = 0 := by
      intro l hl hndl
      by_cases hneg : l < 0
      · exact h6_neg l hneg
      · push Not at hneg
        let n : ℕ := l.toNat
        have hn_eq : (n : ℤ) = l := Int.toNat_of_nonneg hneg
        rw [← hn_eq] at hndl ⊢
        exact hN_min n (by omega) hndl
    have hq_below := hq_from_6 (N : ℤ) hbelow6
    have hext_van : ∀ (e : Fin 6), (M.d e).order = 0 →
        ∀ (q : Fin 4 → LaurentSeries κ),
          (∀ i : Fin 4, ((0 : ℤ) : WithTop ℤ) ≤ (q i).orderTop) →
          (∀ i : Fin 4, ∀ l < (N : ℤ), ¬(k ∣ l) → (q i).coeff l = 0) →
          ∀ (a b : Fin 4) (j : ℤ), j < (N : ℤ) → ¬(k ∣ j) →
            ((M.r e) ^ 3 * (q a - q b)).coeff j = 0 := by
      intro e he0 q hq_nn hq_v a b j hj hndj
      obtain ⟨hr3_nn, hr3_v⟩ := M.r_pow3_order0_van_below he0
        (fun i l hl hndl => (hq_below i l hl hndl).1)
        (fun i l hl hndl => (hq_below i l hl hndl).2)
      exact coeff_mul_eq_zero_of_not_dvd_below hr3_nn (orderTop_sub_ge (hq_nn a) (hq_nn b))
        hr3_v (fun l hl hndl => by rw [HahnSeries.coeff_sub, hq_v a l hl hndl, hq_v b l hl hndl, sub_zero])
        j hj hndj
    -- Internal edges `e ∈ {0, 1, 3}`: `single (3 * k) 1 * (M.r e)^3` is holomorphic and vanishes below `N` off `k`!
    have hint_r3_below : ∀ (e : Fin 6) (eP eM tM : LaurentSeries κ),
        (M.d e).order = k →
        eP * eM = M.ZL e →
        eM = HahnSeries.single (2 * k) 1 * tM →
        ((0 : ℤ) : WithTop ℤ) ≤ eP.orderTop →
        ((0 : ℤ) : WithTop ℤ) ≤ tM.orderTop →
        (∀ l < (N : ℤ), ¬(k ∣ l) → eP.coeff l = 0) →
        (∀ l < (N : ℤ), ¬(k ∣ l) → tM.coeff l = 0) →
        (((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).orderTop) ∧
        (∀ l < (N : ℤ), ¬(k ∣ l) → (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).coeff l = 0) := by
      intro e eP eM tM hde hprod heM heP0 htM0 hePv htMv
      let κe : κ := (M.r e).coeff (-k)
      have hκe_ne : κe ≠ 0 := by
        dsimp only [κe]; rw [← hde, ← (M.order_r_and_coeff e).1]
        exact HahnSeries.coeff_order_eq_zero.not.mpr (M.r_ne_zero e)
      let δe : LaurentSeries κ := HahnSeries.C (κe ^ 2) * (eP * tM) - 1
      let ρe : LaurentSeries κ := HahnSeries.C (κe⁻¹) * HahnSeries.single k 1 * M.r e - 1
      have h1_nn : ((0 : ℤ) : WithTop ℤ) ≤ (1 : LaurentSeries κ).orderTop := by
        rw [← map_one (HahnSeries.C : κ →+* LaurentSeries κ)]; exact orderTop_C_nonneg 1
      have hZL_eq : M.ZL e = HahnSeries.single (2 * k) 1 * (eP * tM) := by
        rw [← hprod, heM]; ring
      have hePtM_c0 : (eP * tM).coeff 0 = (κe⁻¹) ^ 2 := by
        have hc := (M.order_ZL_and_coeff e).2
        rw [hde] at hc
        change (M.ZL e).coeff (2 * k) = (κe⁻¹) ^ 2 at hc
        rw [hZL_eq, HahnSeries.coeff_single_mul, sub_self, one_mul] at hc; exact hc
      have hδ1 : ((1 : ℤ) : WithTop ℤ) ≤ δe.orderTop := by
        refine succ_le_orderTop_of_coeff_eq_zero
          (orderTop_sub_ge
            ((WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 0 + (0 + 0))).trans
              (orderTop_mul_ge (orderTop_C_nonneg _) (orderTop_mul_ge heP0 htM0))) h1_nn) ?_
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            hePtM_c0, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_same, sub_self]
      have hre_ge : ((-k : ℤ) : WithTop ℤ) ≤ (M.r e).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (M.r_ne_zero e),
            (M.order_r_and_coeff e).1, hde]
      have hρ1 : ((1 : ℤ) : WithTop ℤ) ≤ ρe.orderTop := by
        have h0 : ((0 : ℤ) : WithTop ℤ) ≤
            (HahnSeries.C (κe⁻¹) * HahnSeries.single k 1 * M.r e).orderTop := by
          refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ (0 + k) + -k)).trans
            (orderTop_mul_ge (orderTop_mul_ge (orderTop_C_nonneg _) ?_) hre_ge)
          rw [HahnSeries.orderTop_single one_ne_zero]
        refine succ_le_orderTop_of_coeff_eq_zero (orderTop_sub_ge h0 h1_nn) ?_
        rw [HahnSeries.coeff_sub, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            HahnSeries.coeff_single_mul, zero_sub, one_mul]
        change κe⁻¹ * κe - (1 : LaurentSeries κ).coeff 0 = 0
        rw [inv_mul_cancel₀ hκe_ne, ← map_one (HahnSeries.C : κ →+* LaurentSeries κ),
            HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
      have hrel : (1 + δe) * (1 + ρe) ^ 2 = 1 := by
        dsimp only [δe, ρe]
        have h1 : (HahnSeries.C (κe ^ 2) : LaurentSeries κ) * HahnSeries.C (κe⁻¹) ^ 2 = 1 := by
          rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hκe_ne, one_pow, map_one]
        have h2 : (HahnSeries.single (-2 * k) (1 : κ)) * (HahnSeries.single k 1) ^ 2 = 1 := by
          rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, mul_one, mul_one,
              show (-2 * k + (k + k) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
        have h3 : (HahnSeries.single (-2 * k) (1 : κ)) * M.ZL e = eP * tM := by
          rw [hZL_eq, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
              show (-2 * k + 2 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
        have hZr : M.ZL e * (M.r e) ^ 2 = 1 := M.hZr_inv e
        calc (1 + (HahnSeries.C (κe ^ 2) * (eP * tM) - 1)) *
                (1 + (HahnSeries.C κe⁻¹ * HahnSeries.single k 1 * M.r e - 1)) ^ 2
            = HahnSeries.C (κe ^ 2) * ((HahnSeries.single (-2 * k) 1) * M.ZL e) *
                (HahnSeries.C κe⁻¹ ^ 2 * HahnSeries.single k 1 ^ 2 * (M.r e) ^ 2) := by
              rw [h3]; ring
          _ = (HahnSeries.C (κe ^ 2) * HahnSeries.C κe⁻¹ ^ 2) *
                (HahnSeries.single (-2 * k) 1 * HahnSeries.single k 1 ^ 2) *
                (M.ZL e * (M.r e) ^ 2) := by ring
          _ = 1 := by rw [h1, h2, hZr, mul_one, mul_one]
      have hδ_below : ∀ l < (N : ℤ), ¬(k ∣ l) → δe.coeff l = 0 := fun l hl hndl => by
        have hl0 : l ≠ 0 := fun h0 => hndl (by rw [h0]; exact dvd_zero k)
        dsimp only [δe]
        rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            coeff_mul_eq_zero_of_not_dvd_below heP0 htM0 hePv htMv l hl hndl, mul_zero,
            ← map_one (HahnSeries.C : κ →+* LaurentSeries κ), HahnSeries.C_apply,
            HahnSeries.coeff_single_of_ne hl0, sub_zero]
      obtain ⟨_, h1p3_below⟩ := coeff_inv_sqrt_eq_zero_of_not_dvd_below hδ1 hρ1 hrel hδ_below
      have hr_rew : M.r e = HahnSeries.C κe * (HahnSeries.single (-k) 1 * (1 + ρe)) := by
        dsimp only [ρe]; rw [add_sub_cancel]
        have hC1 : (HahnSeries.C κe : LaurentSeries κ) * HahnSeries.C κe⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hκe_ne, map_one]
        have hS1 : (HahnSeries.single (-k) (1 : κ)) * HahnSeries.single k 1 = 1 := by
          rw [HahnSeries.single_mul_single, mul_one, neg_add_cancel, HahnSeries.single_zero_one]
        calc M.r e = (HahnSeries.C κe * HahnSeries.C κe⁻¹) *
                (HahnSeries.single (-k) 1 * HahnSeries.single k 1) * M.r e := by
              rw [hC1, hS1, one_mul, one_mul]
          _ = HahnSeries.C κe * (HahnSeries.single (-k) 1 *
                (HahnSeries.C κe⁻¹ * HahnSeries.single k 1 * M.r e)) := by ring
      have hr3_shift : HahnSeries.single (3 * k) 1 * (M.r e) ^ 3 =
          HahnSeries.C (κe ^ 3) * (1 + ρe) ^ 3 := by
        rw [hr_rew]
        have hC3 : (HahnSeries.C κe : LaurentSeries κ) ^ 3 = HahnSeries.C (κe ^ 3) :=
          (map_pow (HahnSeries.C : κ →+* LaurentSeries κ) κe 3).symm
        have hS : (HahnSeries.single (3 * k) (1 : κ)) * (HahnSeries.single (-k) 1) ^ 3 = 1 := by
          rw [show (HahnSeries.single (-k) (1 : κ)) ^ 3 =
                HahnSeries.single (-k) 1 * HahnSeries.single (-k) 1 * HahnSeries.single (-k) 1 by ring,
              HahnSeries.single_mul_single, HahnSeries.single_mul_single,
              HahnSeries.single_mul_single, mul_one, mul_one, mul_one,
              show (3 * k + (-k + -k + -k) : ℤ) = 0 by omega, HahnSeries.single_zero_one]
        calc HahnSeries.single (3 * k) 1 * (HahnSeries.C κe * (HahnSeries.single (-k) 1 * (1 + ρe))) ^ 3
            = HahnSeries.C κe ^ 3 *
                ((HahnSeries.single (3 * k) 1 * HahnSeries.single (-k) 1 ^ 3) * (1 + ρe) ^ 3) := by ring
          _ = HahnSeries.C (κe ^ 3) * (1 + ρe) ^ 3 := by rw [hC3, hS, one_mul]
      refine ⟨?_, fun l hl hndl => ?_⟩
      · refine (WithTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ 3 * k + -3 * k)).trans
          (orderTop_mul_ge ?_ (hr_tri3 e hde).1)
        rw [HahnSeries.orderTop_single one_ne_zero]
      · rw [hr3_shift, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            h1p3_below l hl hndl, mul_zero]
    have hS_inv : ∀ t : LaurentSeries κ,
        HahnSeries.single (2 * k) 1 * (HahnSeries.single (-2 * k) 1 * t) = t := fun t => by
      rw [← mul_assoc, HahnSeries.single_mul_single, mul_one,
          show (2 * k + -2 * k : ℤ) = 0 by omega,
          HahnSeries.single_zero_one, one_mul]
    have hr3_0 := hint_r3_below 0 uP uM tuM hs0_k hu_prod (hS_inv uM).symm huP_nn htuM_nn
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.1)
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1)
    have hr3_1 := hint_r3_below 1 vP vM tvM hs1_k hv_prod (hS_inv vM).symm hvP_nn htvM_nn
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1)
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2)
    have hr3_3_v := hint_r3_below 3 w3P w3M (tvM - tuM) hs3_k hw_prod
      (by rw [hw3M_eq, mul_sub, hS_inv, hS_inv]) hw3P_nn (orderTop_sub_ge htvM_nn htuM_nn)
      (fun l hl hndl => by
        rw [hw3P_eq, HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.1, (hbelow6 l hl hndl).2.2.1, sub_zero])
      (fun l hl hndl => by
        rw [HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.2.2, (hbelow6 l hl hndl).2.2.2.2.1, sub_zero])
    have hN_m4k_nd : ¬(k ∣ ((N : ℤ) - 4 * k)) := fun hd =>
      hN_nd (by have hadd := dvd_add hd (⟨4, by ring⟩ : k ∣ 4 * k); rwa [sub_add_cancel] at hadd)
    have hN_m2k_nd : ¬(k ∣ ((N : ℤ) - 2 * k)) := fun hd =>
      hN_nd (by have hadd := dvd_add hd (⟨2, by ring⟩ : k ∣ 2 * k); rwa [sub_add_cancel] at hadd)
    have hN_mk_nd : ¬(k ∣ ((N : ℤ) - k)) := fun hd =>
      hN_nd (by have hadd := dvd_add hd (dvd_refl k); rwa [sub_add_cancel] at hadd)
    have h2k_ne_κ : ((2 * k : ℤ) : κ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hN_ne_2k : (N : ℤ) ≠ 2 * k := fun heq => hN_nd ⟨2, by omega⟩
    -- 1) `(M.qP 3).coeff N = 0` and `(M.qM 3).coeff N = 0` at `N - 4 * k`:
    have hqP3_N0 : (M.qP 3).coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNP_3
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            0 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 4 hn4 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            1 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 5 hn5 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            2 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          add_zero, add_zero, hnorm.coeff_Dt_sq (M.qP 3) ((N : ℤ) - 4 * k), hmt_eq_2k,
          show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    have hqM3_N0 : (M.qM 3).coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNM_3
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            0 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 4 hn4 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            1 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 5 hn5 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            2 3 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          add_zero, add_zero, hnorm.coeff_Dt_sq (M.qM 3) ((N : ℤ) - 4 * k), hmt_eq_2k,
          show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    -- 2) `uP.coeff N = 0` and `vP.coeff N = 0` from `Dt^2 uP, Dt^2 vP` at `N - 4 * k`:
    have hint_P_0 : ∀ (e : Fin 6) (eP : LaurentSeries κ),
        (((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).orderTop) →
        (∀ l < (N : ℤ), ¬(k ∣ l) → (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).coeff l = 0) →
        ((0 : ℤ) : WithTop ℤ) ≤ eP.orderTop →
        (∀ l < (N : ℤ), ¬(k ∣ l) → eP.coeff l = 0) →
        ((M.r e) ^ 3 * eP).coeff ((N : ℤ) - 4 * k) = 0 := by
      intro e eP hr_nn hr_v heP_nn heP_v
      have hrew : (M.r e) ^ 3 * eP =
          HahnSeries.single (-3 * k) 1 * ((HahnSeries.single (3 * k) 1 * (M.r e) ^ 3) * eP) := by
        rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single, mul_one,
            show (-3 * k + 3 * k : ℤ) = 0 by omega, HahnSeries.single_zero_one, one_mul]
      rw [hrew, HahnSeries.coeff_single_mul,
          show ((N : ℤ) - 4 * k - -3 * k : ℤ) = (N : ℤ) - k by omega, one_mul]
      exact coeff_mul_eq_zero_of_not_dvd_below hr_nn heP_nn hr_v heP_v ((N : ℤ) - k) (by omega) hN_mk_nd
    have hFP0 := hint_P_0 0 uP hr3_0.1 hr3_0.2 huP_nn (fun l hl hndl => (hbelow6 l hl hndl).2.2.1)
    have hFP1 := hint_P_0 1 vP hr3_1.1 hr3_1.2 hvP_nn (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.1)
    have hFP3 := hint_P_0 3 w3P hr3_3_v.1 hr3_3_v.2 hw3P_nn (fun l hl hndl => by
      rw [hw3P_eq, HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.1, (hbelow6 l hl hndl).2.2.1, sub_zero])
    have hEuP_0 : EuP.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEuP_def, HahnSeries.coeff_sub,
          hext_van 4 hn4 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 1 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    have hEvP_0 : EvP.coeff ((N : ℤ) - 4 * k) = 0 := by
      rw [hEvP_def, HahnSeries.coeff_sub,
          hext_van 5 hn5 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 2 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd,
          hext_van 2 hn2 M.qP M.qP_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).1)
            3 0 ((N : ℤ) - 4 * k) (by omega) hN_m4k_nd, sub_zero]
    have hcoeff_neg2 : ∀ (m : ℤ) (a b : LaurentSeries κ),
        (-2 * a * b).coeff m = -2 * (a * b).coeff m := fun m a b => by
      rw [mul_assoc, hneg2, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
    have hcoeff_pos2 : ∀ (m : ℤ) (a b : LaurentSeries κ),
        (2 * a * b).coeff m = 2 * (a * b).coeff m := fun m a b => by
      rw [mul_assoc, ← map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2, HahnSeries.C_apply,
          HahnSeries.coeff_single_zero_mul]
    have hcoeff_neg1 : ∀ (m : ℤ) (a b : LaurentSeries κ),
        (-a * b).coeff m = -(a * b).coeff m := fun m a b => by
      rw [coeff_neg_mul]
    have huP_N0 : uP.coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNP_u
      change (M.Dt (M.Dt uP)).coeff ((N : ℤ) - 4 * k) =
        (-2 * (M.r 0) ^ 3 * uP - (M.r 1) ^ 3 * vP +
          (M.r 3) ^ 3 * w3P + EuP).coeff ((N : ℤ) - 4 * k) at hc
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
          hcoeff_neg2, hFP0, hFP1, hFP3, hEuP_0, mul_zero, sub_zero, add_zero, add_zero,
          hnorm.coeff_Dt_sq uP ((N : ℤ) - 4 * k), hmt_eq_2k,
          show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    have hvP_N0 : vP.coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 4 * k)) hNP_v
      change (M.Dt (M.Dt vP)).coeff ((N : ℤ) - 4 * k) =
        (-(M.r 0) ^ 3 * uP - 2 * (M.r 1) ^ 3 * vP -
          (M.r 3) ^ 3 * w3P + EvP).coeff ((N : ℤ) - 4 * k) at hc
      rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          hcoeff_neg1, hcoeff_pos2,
          hFP0, hFP1, hFP3, hEvP_0, neg_zero, mul_zero, sub_zero, sub_zero, add_zero,
          hnorm.coeff_Dt_sq vP ((N : ℤ) - 4 * k), hmt_eq_2k,
          show ((N : ℤ) - 4 * k + 2 * (2 * k) : ℤ) = (N : ℤ) by omega,
          show ((N : ℤ) - 4 * k + 2 * k : ℤ) = (N : ℤ) - 2 * k by omega] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    -- 3) `tuM.coeff N = 0` and `tvM.coeff N = 0` from `Dt^2 uM, Dt^2 vM` at `N - 2 * k`:
    have hint_M_0 : ∀ (e : Fin 6) (eM tM : LaurentSeries κ),
        eM = HahnSeries.single (2 * k) 1 * tM →
        (((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).orderTop) →
        (∀ l < (N : ℤ), ¬(k ∣ l) → (HahnSeries.single (3 * k) 1 * (M.r e) ^ 3).coeff l = 0) →
        ((0 : ℤ) : WithTop ℤ) ≤ tM.orderTop →
        (∀ l < (N : ℤ), ¬(k ∣ l) → tM.coeff l = 0) →
        ((M.r e) ^ 3 * eM).coeff ((N : ℤ) - 2 * k) = 0 := by
      intro e eM tM heM hr_nn hr_v htM_nn htM_v
      have hrew : (M.r e) ^ 3 * eM =
          HahnSeries.single (-k) 1 * ((HahnSeries.single (3 * k) 1 * (M.r e) ^ 3) * tM) := by
        rw [heM]
        have hS : (HahnSeries.single (-k) (1 : κ)) * HahnSeries.single (3 * k) 1 =
            HahnSeries.single (2 * k) 1 := by
          rw [HahnSeries.single_mul_single, mul_one, show (-k + 3 * k : ℤ) = 2 * k by omega]
        calc (M.r e) ^ 3 * (HahnSeries.single (2 * k) 1 * tM)
            = (M.r e) ^ 3 * ((HahnSeries.single (-k) 1 * HahnSeries.single (3 * k) 1) * tM) := by rw [hS]
          _ = HahnSeries.single (-k) 1 * ((HahnSeries.single (3 * k) 1 * (M.r e) ^ 3) * tM) := by ring
      rw [hrew, HahnSeries.coeff_single_mul,
          show ((N : ℤ) - 2 * k - -k : ℤ) = (N : ℤ) - k by omega, one_mul]
      exact coeff_mul_eq_zero_of_not_dvd_below hr_nn htM_nn hr_v htM_v ((N : ℤ) - k) (by omega) hN_mk_nd
    have hFM0 := hint_M_0 0 uM tuM (hS_inv uM).symm hr3_0.1 hr3_0.2 htuM_nn
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.1)
    have hFM1 := hint_M_0 1 vM tvM (hS_inv vM).symm hr3_1.1 hr3_1.2 htvM_nn
      (fun l hl hndl => (hbelow6 l hl hndl).2.2.2.2.2)
    have hFM3 := hint_M_0 3 w3M (tvM - tuM) (by rw [hw3M_eq, mul_sub, hS_inv, hS_inv])
      hr3_3_v.1 hr3_3_v.2 (orderTop_sub_ge htvM_nn htuM_nn)
      (fun l hl hndl => by
        rw [HahnSeries.coeff_sub, (hbelow6 l hl hndl).2.2.2.2.2, (hbelow6 l hl hndl).2.2.2.2.1, sub_zero])
    have hEuM_0 : EuM.coeff ((N : ℤ) - 2 * k) = 0 := by
      rw [hEuM_def, HahnSeries.coeff_sub,
          hext_van 4 hn4 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 1 ((N : ℤ) - 2 * k) (by omega) hN_m2k_nd,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 0 ((N : ℤ) - 2 * k) (by omega) hN_m2k_nd, sub_zero]
    have hEvM_0 : EvM.coeff ((N : ℤ) - 2 * k) = 0 := by
      rw [hEvM_def, HahnSeries.coeff_sub,
          hext_van 5 hn5 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 2 ((N : ℤ) - 2 * k) (by omega) hN_m2k_nd,
          hext_van 2 hn2 M.qM M.qM_orderTop_nonneg (fun i l hl hndl => (hq_below i l hl hndl).2)
            3 0 ((N : ℤ) - 2 * k) (by omega) hN_m2k_nd, sub_zero]
    have htuM_N0 : tuM.coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 2 * k)) hNM_u
      change (M.Dt (M.Dt uM)).coeff ((N : ℤ) - 2 * k) =
        (-2 * (M.r 0) ^ 3 * uM - (M.r 1) ^ 3 * vM +
          (M.r 3) ^ 3 * w3M + EuM).coeff ((N : ℤ) - 2 * k) at hc
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_sub,
          hcoeff_neg2, hFM0, hFM1, hFM3, hEuM_0, mul_zero, sub_zero, add_zero, add_zero,
          hnorm.coeff_Dt_sq uM ((N : ℤ) - 2 * k), hmt_eq_2k,
          show ((N : ℤ) - 2 * k + 2 * (2 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
          show ((N : ℤ) - 2 * k + 2 * k : ℤ) = (N : ℤ) by omega,
          show uM.coeff ((N : ℤ) + 2 * k) = tuM.coeff (N : ℤ) by
            dsimp only [tuM]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul]] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    have htvM_N0 : tvM.coeff (N : ℤ) = 0 := by
      have hc := congrArg (fun f : LaurentSeries κ => f.coeff ((N : ℤ) - 2 * k)) hNM_v
      change (M.Dt (M.Dt vM)).coeff ((N : ℤ) - 2 * k) =
        (-(M.r 0) ^ 3 * uM - 2 * (M.r 1) ^ 3 * vM -
          (M.r 3) ^ 3 * w3M + EvM).coeff ((N : ℤ) - 2 * k) at hc
      rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
          hcoeff_neg1, hcoeff_pos2,
          hFM0, hFM1, hFM3, hEvM_0, neg_zero, mul_zero, sub_zero, sub_zero, add_zero,
          hnorm.coeff_Dt_sq vM ((N : ℤ) - 2 * k), hmt_eq_2k,
          show ((N : ℤ) - 2 * k + 2 * (2 * k) : ℤ) = (N : ℤ) + 2 * k by omega,
          show ((N : ℤ) - 2 * k + 2 * k : ℤ) = (N : ℤ) by omega,
          show vM.coeff ((N : ℤ) + 2 * k) = tvM.coeff (N : ℤ) by
            dsimp only [tvM]; rw [HahnSeries.coeff_single_mul, show ((N : ℤ) - -2 * k : ℤ) = (N : ℤ) + 2 * k by omega, one_mul]] at hc
      exact (mul_eq_zero.mp hc).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2k_ne_κ))
          (Int.cast_ne_zero.mpr (by omega))) (Int.cast_ne_zero.mpr (by omega)))
    exact hN_bad ⟨hqP3_N0, hqM3_N0, huP_N0, hvP_N0, htuM_N0, htvM_N0⟩
  have hq_van : ∀ (i : Fin 4) (m : ℤ), ¬(k ∣ m) →
      (M.qP i).coeff m = 0 ∧ (M.qM i).coeff m = 0 := fun i m hnd =>
    hq_from_6 (m + 1) (fun l _ hl => h6_all l hl) i m (by omega) hnd
  -- Deflate `z^k ↦ X` with `k.toNat ≥ 1` and `m' = 2`:
  have hk_nat_pos : 1 ≤ k.toNat := by omega
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hd_dvd : ∀ e : Fin 6, ((k.toNat : ℕ) : ℤ) ∣ (M.d e).order := by
    rw [hk_cast]
    intro e; fin_cases e
    · exact dvd_refl k
    · change k ∣ (M.d 1).order; rw [hs1_k]
    · change k ∣ (M.d 2).order; rw [hn2]; exact dvd_zero k
    · change k ∣ (M.d 3).order; rw [hs3_k]
    · change k ∣ (M.d 4).order; rw [hn4]; exact dvd_zero k
    · change k ∣ (M.d 5).order; rw [hn5]; exact dvd_zero k
  obtain ⟨_, M0, hnorm0, hU0, hL0, hm0, hq0_c, hd0_ord, _⟩ :=
    M.exists_deflatedTime hnorm (k := k.toNat) (m' := 2) hk_nat_pos (by omega)
      (by rw [hk_cast, hmt_eq_2k]; ring) hd_dvd (by rwa [hk_cast])
  have hk_ne_0 : k ≠ 0 := by omega
  have hd0_0 : (M0.d 0).order = 1 := by
    have h := hd0_ord 0; rw [hk_cast, hs0_k, ← mul_one k] at h
    rw [mul_assoc, one_mul] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_1 : (M0.d 1).order = 1 := by
    have h := hd0_ord 1; rw [hk_cast, hs1_k, ← mul_one k] at h
    rw [mul_assoc, one_mul] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_2 : (M0.d 2).order = 0 := by
    have h := hd0_ord 2; rw [hk_cast, hn2] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hd0_3 : (M0.d 3).order = 1 := by
    have h := hd0_ord 3; rw [hk_cast, hs3_k, ← mul_one k] at h
    rw [mul_assoc, one_mul] at h; exact mul_left_cancel₀ hk_ne_0 h
  have hd0_4 : (M0.d 4).order = 0 := by
    have h := hd0_ord 4; rw [hk_cast, hn4] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hd0_5 : (M0.d 5).order = 0 := by
    have h := hd0_ord 5; rw [hk_cast, hn5] at h; exact (mul_eq_zero.mp h).resolve_left hk_ne_0
  have hsubP_c0 : ∀ (i j : Fin 4),
      (M0.qP j - M0.qP i).coeff 0 = (M.qP j - M.qP i).coeff 0 := fun i j => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, (hq0_c j 0).1, (hq0_c i 0).1, mul_zero]
  have hsubM_c : ∀ (i j : Fin 4) (n : ℤ),
      (M0.qM j - M0.qM i).coeff n = (M.qM j - M.qM i).coeff (k * n) := fun i j n => by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, ← hk_cast, (hq0_c j n).2, (hq0_c i n).2]
  refine ⟨M0, hnorm0, hU0, hL0, hm0, hd0_0, hd0_1, hd0_3, hd0_2, hd0_4, hd0_5,
    by rw [hsubP_c0]; exact huP0,
    by rw [hsubP_c0]; exact hvP0,
    by rw [hsubP_c0]; exact hwP0,
    (order_sub_of_coeff_mul_eq hk_pos huM_ne (by rw [huM_ord0, hs0_k]; ring) (hsubM_c 0 1)).2,
    (order_sub_of_coeff_mul_eq hk_pos hvM_ne (by rw [hvM_ord0, hs1_k]; ring) (hsubM_c 0 2)).2,
    (order_sub_of_coeff_mul_eq hk_pos hw3M_ne (by rw [hw3M_ord0, hs3_k]; ring) (hsubM_c 1 2)).2⟩

/-- **Master `3`-Zero Reduction (`saari_equal_mass.tex:3460–3512, 3603–3736`, `0 sorry`):**
Every finite-shape `FiniteInertialLaurentModel κ` with `3` vanishing distances reduces (via `S₄`,
`chiralSwap`, `exists_normalizedTime`, and `exists_deflatedTime`) to either a `k = 1` Normalized
True Triple (`M0.m_t = 3`) or a `k = 1` Normalized Order-`1/2` Nontrue Triangle (`M0.m_t = 2`). -/
theorem three_zeros_true_triple_or_half_nontrue_triangle [IsAlgClosed κ]
    (M : FiniteInertialLaurentModel κ)
    (hfin : ∀ e : Fin 6, 0 ≤ (M.d e).order)
    (hmc3 : maskCount (fun e => decide (1 ≤ (M.d e).order)) = 3) :
    (∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      (M0.L0 = M.L0 ∨ M0.L0 = -M.L0) ∧
      M0.m_t = 3 ∧
      (M0.d 0).order = 2 ∧ (M0.d 1).order = 2 ∧ (M0.d 3).order = 2 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).order = 2 ∧ (M0.qP 2 - M0.qP 0).order = 2 ∧
      (M0.qP 2 - M0.qP 1).order = 2 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧ (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2 ∧
      ((M0.r 0).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 1).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      ((M0.r 3).coeff (-2)) ^ 3 = (2 : κ) * (27 : κ)⁻¹ ∧
      (M0.r 0).coeff (-2) + (M0.r 1).coeff (-2) + (M0.r 3).coeff (-2) = 0) ∨
    (∃ M0 : FiniteInertialLaurentModel κ,
      M0.IsNormalizedTime ∧
      M0.U0 = M.U0 ∧
      (M0.L0 = M.L0 ∨ M0.L0 = -M.L0) ∧
      M0.m_t = 2 ∧
      (M0.d 0).order = 1 ∧ (M0.d 1).order = 1 ∧ (M0.d 3).order = 1 ∧
      (M0.d 2).order = 0 ∧ (M0.d 4).order = 0 ∧ (M0.d 5).order = 0 ∧
      (M0.qP 1 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 0).coeff 0 ≠ 0 ∧
      (M0.qP 2 - M0.qP 1).coeff 0 ≠ 0 ∧
      (M0.qM 1 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 0).order = 2 ∧
      (M0.qM 2 - M0.qM 1).order = 2) := by
  obtain ⟨σ, htri | hpath | hstar⟩ := exists_perm_of_maskCount_eq_three' hmc3
  · -- Triangle `{0, 1, 3}`:
    obtain ⟨M1, _, hnorm1, hU1, hL1, _, hΦ_ord, _, _, _, hΦ_Zrd⟩ :=
      (M.perm σ).exists_normalizedTime
    have hd_eq : ∀ e : Fin 6, (M1.d e).order = ((M.perm σ).d e).order :=
      fun e => by rw [(hΦ_Zrd e).2.2, hΦ_ord]
    have hmask : ∀ e : Fin 6,
        decide (1 ≤ (M1.d e).order) = decide (e = 0 ∨ e = 1 ∨ e = 3) := fun e => by
      rw [hd_eq e]; exact htri e
    have hfin1 : ∀ e : Fin 6, 0 ≤ (M1.d e).order := fun e => by
      rw [hd_eq e, M.perm_d]; exact hfin _
    have hz0 : 1 ≤ (M1.d 0).order := of_decide_eq_true (by rw [hmask 0]; decide)
    have hz1 : 1 ≤ (M1.d 1).order := of_decide_eq_true (by rw [hmask 1]; decide)
    have hz3 : 1 ≤ (M1.d 3).order := of_decide_eq_true (by rw [hmask 3]; decide)
    have hn2 : (M1.d 2).order = 0 := by
      have hnot : ¬(1 ≤ (M1.d 2).order) := of_decide_eq_false (by rw [hmask 2]; decide)
      have := hfin1 2; omega
    have hn4 : (M1.d 4).order = 0 := by
      have hnot : ¬(1 ≤ (M1.d 4).order) := of_decide_eq_false (by rw [hmask 4]; decide)
      have := hfin1 4; omega
    have hn5 : (M1.d 5).order = 0 := by
      have hnot : ¬(1 ≤ (M1.d 5).order) := of_decide_eq_false (by rw [hmask 5]; decide)
      have := hfin1 5; omega
    obtain ⟨_, _, _, hiff⟩ := M1.limiting_circular_invariants
    dsimp only at hiff
    have hz0' := (hiff 0 (by omega)).mp hz0
    have hz1' := (hiff 1 (by omega)).mp hz1
    have hz3' := (hiff 3 (by omega)).mp hz3
    dsimp only [sqDistPair, Matrix.cons_val] at hz0' hz1' hz3'
    rw [← HahnSeries.coeff_sub, ← HahnSeries.coeff_sub] at hz0' hz1' hz3'
    have hlinP : (M1.qP 2 - M1.qP 1).coeff 0 =
        (M1.qP 2 - M1.qP 0).coeff 0 - (M1.qP 1 - M1.qP 0).coeff 0 := by
      rw [show M1.qP 2 - M1.qP 1 = (M1.qP 2 - M1.qP 0) - (M1.qP 1 - M1.qP 0) by ring,
          HahnSeries.coeff_sub]
    have hlinM : (M1.qM 2 - M1.qM 1).coeff 0 =
        (M1.qM 2 - M1.qM 0).coeff 0 - (M1.qM 1 - M1.qM 0).coeff 0 := by
      rw [show M1.qM 2 - M1.qM 1 = (M1.qM 2 - M1.qM 0) - (M1.qM 1 - M1.qM 0) by ring,
          HahnSeries.coeff_sub]
    -- Split on whether any of the 3 edges `{0, 1, 3}` is a true coincidence:
    by_cases htrue0 : (M1.qP 1 - M1.qP 0).coeff 0 = 0 ∧ (M1.qM 1 - M1.qM 0).coeff 0 = 0
    · by_cases htrue1 : (M1.qP 2 - M1.qP 0).coeff 0 = 0 ∧ (M1.qM 2 - M1.qM 0).coeff 0 = 0
      · -- True Triple!
        obtain ⟨M0, h1, h2, h3, hrest⟩ := M1.canonical_true_triple_normalized hnorm1
          hz0 hz1 hn2 hz3 hn4 hn5 htrue0.1 htrue1.1 htrue0.2 htrue1.2
        exact Or.inl ⟨M0, h1, h2.trans hU1, Or.inl (h3.trans hL1), hrest⟩
      · exfalso
        have hnt : (M1.qP 2 - M1.qP 0).coeff 0 ≠ 0 ∨ (M1.qM 2 - M1.qM 0).coeff 0 ≠ 0 := by
          push Not at htrue1
          by_cases hP : (M1.qP 2 - M1.qP 0).coeff 0 = 0
          · exact Or.inr (htrue1 hP)
          · exact Or.inl hP
        exact M1.no_canonical_one_true_pair_triangle hz0 hz1 hn2 hz3 hn4 hn5
          htrue0.1 htrue0.2 hnt
    · have hnt0 : (M1.qP 1 - M1.qP 0).coeff 0 ≠ 0 ∨ (M1.qM 1 - M1.qM 0).coeff 0 ≠ 0 := by
        push Not at htrue0
        by_cases hP : (M1.qP 1 - M1.qP 0).coeff 0 = 0
        · exact Or.inr (htrue0 hP)
        · exact Or.inl hP
      by_cases htrue1 : (M1.qP 2 - M1.qP 0).coeff 0 = 0 ∧ (M1.qM 2 - M1.qM 0).coeff 0 = 0
      · exfalso
        exact (M1.perm (Equiv.swap 1 2)).no_canonical_one_true_pair_triangle
          (by change 1 ≤ (M1.d 1).order; exact hz1)
          (by change 1 ≤ (M1.d 0).order; exact hz0)
          (by change (M1.d 2).order = 0; exact hn2)
          (by change 1 ≤ (M1.d 3).order; exact hz3)
          (by change (M1.d 5).order = 0; exact hn5)
          (by change (M1.d 4).order = 0; exact hn4)
          (by change (M1.qP 2 - M1.qP 0).coeff 0 = 0; exact htrue1.1)
          (by change (M1.qM 2 - M1.qM 0).coeff 0 = 0; exact htrue1.2)
          (by change (M1.qP 1 - M1.qP 0).coeff 0 ≠ 0 ∨ (M1.qM 1 - M1.qM 0).coeff 0 ≠ 0; exact hnt0)
      · by_cases htrue3 : (M1.qP 2 - M1.qP 1).coeff 0 = 0 ∧ (M1.qM 2 - M1.qM 1).coeff 0 = 0
        · exfalso
          exact (M1.perm (Equiv.swap 0 2)).no_canonical_one_true_pair_triangle
            (by change 1 ≤ (M1.d 3).order; exact hz3)
            (by change 1 ≤ (M1.d 1).order; exact hz1)
            (by change (M1.d 5).order = 0; exact hn5)
            (by change 1 ≤ (M1.d 0).order; exact hz0)
            (by change (M1.d 4).order = 0; exact hn4)
            (by change (M1.d 2).order = 0; exact hn2)
            (by change (M1.qP 1 - M1.qP 2).coeff 0 = 0
                rw [show M1.qP 1 - M1.qP 2 = -(M1.qP 2 - M1.qP 1) by ring,
                    HahnSeries.coeff_neg, htrue3.1, neg_zero])
            (by change (M1.qM 1 - M1.qM 2).coeff 0 = 0
                rw [show M1.qM 1 - M1.qM 2 = -(M1.qM 2 - M1.qM 1) by ring,
                    HahnSeries.coeff_neg, htrue3.2, neg_zero])
            (by change (M1.qP 0 - M1.qP 2).coeff 0 ≠ 0 ∨ (M1.qM 0 - M1.qM 2).coeff 0 ≠ 0
                rw [show M1.qP 0 - M1.qP 2 = -(M1.qP 2 - M1.qP 0) by ring,
                    show M1.qM 0 - M1.qM 2 = -(M1.qM 2 - M1.qM 0) by ring,
                    HahnSeries.coeff_neg, HahnSeries.coeff_neg, neg_ne_zero, neg_ne_zero]
                push Not at htrue1
                by_cases hP : (M1.qP 2 - M1.qP 0).coeff 0 = 0
                · exact Or.inr (htrue1 hP)
                · exact Or.inl hP)
        · -- Pure Nontrue Triangle: all three edges share one common vanishing circular component!
          rcases hz0' with hP0 | hM0 <;> rcases hz1' with hP1 | hM1
          · -- `P` vanishes on `0` and `1`, hence also on `3`, while `M` is nonzero on `0, 1, 3`:
            have hP3 : (M1.qP 2 - M1.qP 1).coeff 0 = 0 := by rw [hlinP, hP0, hP1, sub_zero]
            have hM0_ne : (M1.qM 1 - M1.qM 0).coeff 0 ≠ 0 := fun h => htrue0 ⟨hP0, h⟩
            have hM1_ne : (M1.qM 2 - M1.qM 0).coeff 0 ≠ 0 := fun h => htrue1 ⟨hP1, h⟩
            have hM3_ne : (M1.qM 2 - M1.qM 1).coeff 0 ≠ 0 := fun h => htrue3 ⟨hP3, h⟩
            obtain ⟨M0, h1, h2, h3, hrest⟩ := M1.chiralSwap.canonical_nontrue_triangle_normalized
              hnorm1 hz0 hz1 hn2 hz3 hn4 hn5 hM0_ne hM1_ne hM3_ne hP0 hP1
            refine Or.inr ⟨M0, h1, h2.trans hU1, Or.inr ?_, hrest⟩
            have hcL : M1.chiralSwap.L0 = -M1.L0 := rfl
            rw [h3, hcL, hL1]; rfl
          · -- `P` vanishes on `0` (`M` nonzero on `0`), `M` vanishes on `1` (`P` nonzero on `1`):
            -- Then `(qP 2 - qP 1)(0) = (qP 2 - qP 0)(0) ≠ 0` AND `(qM 2 - qM 1)(0) = -(qM 1 - qM 0)(0) ≠ 0`,
            -- contradicting `hz3'`!
            exfalso
            have hM0_ne : (M1.qM 1 - M1.qM 0).coeff 0 ≠ 0 := fun h => htrue0 ⟨hP0, h⟩
            have hP1_ne : (M1.qP 2 - M1.qP 0).coeff 0 ≠ 0 := fun h => htrue1 ⟨h, hM1⟩
            rcases hz3' with hP3 | hM3
            · rw [hlinP, hP0, sub_zero] at hP3; exact hP1_ne hP3
            · rw [hlinM, hM1, zero_sub, neg_eq_zero] at hM3; exact hM0_ne hM3
          · exfalso
            have hP0_ne : (M1.qP 1 - M1.qP 0).coeff 0 ≠ 0 := fun h => htrue0 ⟨h, hM0⟩
            have hM1_ne : (M1.qM 2 - M1.qM 0).coeff 0 ≠ 0 := fun h => htrue1 ⟨hP1, h⟩
            rcases hz3' with hP3 | hM3
            · rw [hlinP, hP1, zero_sub, neg_eq_zero] at hP3; exact hP0_ne hP3
            · rw [hlinM, hM0, sub_zero] at hM3; exact hM1_ne hM3
          · -- `M` vanishes on `0` and `1`, hence also on `3`, while `P` is nonzero on `0, 1, 3`:
            have hM3 : (M1.qM 2 - M1.qM 1).coeff 0 = 0 := by rw [hlinM, hM0, hM1, sub_zero]
            have hP0_ne : (M1.qP 1 - M1.qP 0).coeff 0 ≠ 0 := fun h => htrue0 ⟨h, hM0⟩
            have hP1_ne : (M1.qP 2 - M1.qP 0).coeff 0 ≠ 0 := fun h => htrue1 ⟨h, hM1⟩
            have hP3_ne : (M1.qP 2 - M1.qP 1).coeff 0 ≠ 0 := fun h => htrue3 ⟨h, hM3⟩
            obtain ⟨M0, h1, h2, h3, hrest⟩ := M1.canonical_nontrue_triangle_normalized
              hnorm1 hz0 hz1 hn2 hz3 hn4 hn5 hP0_ne hP1_ne hP3_ne hM0 hM1
            exact Or.inr ⟨M0, h1, h2.trans hU1, Or.inl (h3.trans hL1), hrest⟩
  · -- `3`-Path `{0, 3, 5}`:
    exfalso
    have hfin_p : ∀ e : Fin 6, 0 ≤ ((M.perm σ).d e).order := fun e => by
      rw [M.perm_d]; exact hfin _
    have hmask_p : ∀ e : Fin 6,
        decide (1 ≤ ((M.perm σ).d e).order) = decide (e = 0 ∨ e = 3 ∨ e = 5) := hpath
    have hz0 : 1 ≤ ((M.perm σ).d 0).order := of_decide_eq_true (by rw [hmask_p 0]; decide)
    have hz3 : 1 ≤ ((M.perm σ).d 3).order := of_decide_eq_true (by rw [hmask_p 3]; decide)
    have hz5 : 1 ≤ ((M.perm σ).d 5).order := of_decide_eq_true (by rw [hmask_p 5]; decide)
    have hn : ∀ e : Fin 6, decide (e = 0 ∨ e = 3 ∨ e = 5) = false → ((M.perm σ).d e).order = 0 := by
      intro e hf
      have hnot : ¬(1 ≤ ((M.perm σ).d e).order) := of_decide_eq_false (by rw [hmask_p e, hf])
      have := hfin_p e; omega
    exact (M.perm σ).no_canonical_three_path hz0 (hn 1 (by decide)) (hn 2 (by decide))
      hz3 (hn 4 (by decide)) hz5
  · -- `3`-Star `{2, 4, 5}`:
    exfalso
    have hfin_p : ∀ e : Fin 6, 0 ≤ ((M.perm σ).d e).order := fun e => by
      rw [M.perm_d]; exact hfin _
    have hmask_s : ∀ e : Fin 6,
        decide (1 ≤ ((M.perm σ).d e).order) = decide (e = 2 ∨ e = 4 ∨ e = 5) := hstar
    have hz2 : 1 ≤ ((M.perm σ).d 2).order := of_decide_eq_true (by rw [hmask_s 2]; decide)
    have hz4 : 1 ≤ ((M.perm σ).d 4).order := of_decide_eq_true (by rw [hmask_s 4]; decide)
    have hz5 : 1 ≤ ((M.perm σ).d 5).order := of_decide_eq_true (by rw [hmask_s 5]; decide)
    have hn : ∀ e : Fin 6, decide (e = 2 ∨ e = 4 ∨ e = 5) = false → ((M.perm σ).d e).order = 0 := by
      intro e hf
      have hnot : ¬(1 ≤ ((M.perm σ).d e).order) := of_decide_eq_false (by rw [hmask_s e, hf])
      have := hfin_p e; omega
    exact (M.perm σ).no_canonical_three_star (hn 0 (by decide)) (hn 1 (by decide))
      hz2 (hn 3 (by decide)) hz4 hz5

end ThreeZeros
end FiniteInertialLaurentModel
end Saari.EqualMass
