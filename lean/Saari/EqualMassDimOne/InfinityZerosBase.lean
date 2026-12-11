import Saari.EqualMassDimOne.InfinityBase

/-!
# Equal-Mass (`d ∈ {1, 2}`): Section 8.2 Base — Algebraic Bézout Certificates, Regime-2 Force Balance, & Two-Maximal-Pole Exclusion (`0 sorry`)

Part 1 of Section 8.2 (`saari_equal_mass.tex:4750–4862`) over any
`[Field κ] [CharZero κ] [Algebra ℂ κ]`:
- **Section 1:** Algebraic Bézout & cube-root exclusion certificates (`G1`, 4-equal-cubes
  Nullstellensatz certificate, `G3`, and `equal_cubes_of_sq_sum_zero_and_inv_sum_zero`).
- **Section 2:** Constant `i_sign` lemma, leading order-`(-s)` reciprocal table `uLeadZero`,
  leading order-`(-n - 3s)` force formulas, unconditional Regime-1 `orderTop` bound, and
  `regime2_leading_force_balance`.
- **Section 3:** Permutation transfer helpers and exclusion of 2 maximal poles (complementary
  `{0, 5}` & adjacent `{0, 1}`) with any distance zero (`s ≥ 1`).
-/

open scoped BigOperators Polynomial PowerSeries LaurentSeries nonZeroDivisors Classical
open Finset Set

namespace Saari.EqualMass

/-! ## 1. Algebraic Bézout & Cube-Root Exclusion Certificates (`0 sorry`) -/

/-- `G1` (`saari_equal_mass.tex:4789–4792`): `u^3 + 2 = 0`, `v^3 + 2 = 0`, `u + v + 1 = 0` has
no solution over any characteristic-zero field `κ` (`15 = 0`). -/
lemma no_sol_cube_neg_two_sum_neg_one {κ : Type*} [Field κ] [CharZero κ]
    {u v : κ} (hu : u ^ 3 + 2 = 0) (hv : v ^ 3 + 2 = 0) (hsum : u + v + 1 = 0) : False := by
  have h15 : (15 : κ) = 0 := by
    linear_combination
      (2 * v ^ 2 - v + 3) * hu +
      (2 * u ^ 2 - u + 3) * hv -
      (2 * u ^ 2 * v ^ 2 - u ^ 2 * v + 3 * u ^ 2 - u * v ^ 2 - 2 * u * v + u +
        3 * v ^ 2 + v - 3) * hsum
  exact (by norm_num : (15 : κ) ≠ 0) h15

/-- Four nonzero elements with equal cubes cannot sum to zero over any characteristic-zero field
(`saari_equal_mass.tex:4838–4840`, direct degree-6 Nullstellensatz certificate `28 = 0`). -/
lemma no_sol_four_equal_cubes_sum_zero {κ : Type*} [Field κ] [CharZero κ]
    {u1 u2 u3 u4 c : κ} (hc : c ≠ 0)
    (h1 : u1 ^ 3 = c) (h2 : u2 ^ 3 = c) (h3 : u3 ^ 3 = c) (h4 : u4 ^ 3 = c)
    (hsum : u1 + u2 + u3 + u4 = 0) : False := by
  have hu4 : u4 ≠ 0 := fun h0 => hc (by rw [← h4, h0]; ring)
  let x1 : κ := u1 * u4⁻¹
  let x2 : κ := u2 * u4⁻¹
  let x3 : κ := u3 * u4⁻¹
  have hx1 : x1 ^ 3 - 1 = 0 := by
    dsimp [x1]; rw [mul_pow, h1, inv_pow, h4, mul_inv_cancel₀ hc, sub_self]
  have hx2 : x2 ^ 3 - 1 = 0 := by
    dsimp [x2]; rw [mul_pow, h2, inv_pow, h4, mul_inv_cancel₀ hc, sub_self]
  have hx3 : x3 ^ 3 - 1 = 0 := by
    dsimp [x3]; rw [mul_pow, h3, inv_pow, h4, mul_inv_cancel₀ hc, sub_self]
  have hx_sum : x1 + x2 + x3 + 1 = 0 := by
    dsimp [x1, x2, x3]
    calc u1 * u4⁻¹ + u2 * u4⁻¹ + u3 * u4⁻¹ + 1
        = (u1 + u2 + u3 + u4) * u4⁻¹ := by rw [← inv_mul_cancel₀ hu4]; ring
      _ = 0 := by rw [hsum, zero_mul]
  let A0 : κ := -9 * x1 ^ 2 * x2 ^ 2 + 3 * x1 ^ 2 * x2 + 3 * x1 ^ 2 - 27 * x1 * x2 ^ 3 -
    15 * x1 * x2 ^ 2 + 15 * x1 * x2 + 12 * x1 - 36 * x2 ^ 3 + 3 * x2 ^ 2 + 3 * x2 + 11
  let B0 : κ := -27 * x1 ^ 3 * x2 - 9 * x1 ^ 2 * x2 ^ 2 - 15 * x1 ^ 2 * x2 + 3 * x1 ^ 2 +
    3 * x1 * x2 ^ 2 + 15 * x1 * x2 + 3 * x1 + 3 * x2 ^ 2 + 12 * x2 - 25
  let C0 : κ := -9 * x1 ^ 2 * x2 ^ 2 + 3 * x1 ^ 2 * x2 + 3 * x1 ^ 2 + 3 * x1 * x2 ^ 2 -
    3 * x1 * x2 + 3 * x1 + 3 * x2 ^ 2 + 3 * x2 - 7
  have h28 : (28 : κ) = 0 := by
    linear_combination
      A0 * hx1 + B0 * hx2 + C0 * hx3 -
      C0 * ((x1 + x2 + 1) ^ 2 - (x1 + x2 + 1) * x3 + x3 ^ 2) * hx_sum
  exact (by norm_num : (28 : κ) ≠ 0) h28

/-- `G3` (`saari_equal_mass.tex:4854–4861`): if `u12, u13, u23 ≠ 0` satisfy `u13 ^ 3 = u23 ^ 3`,
`u12 + u13 + u23 = 0`, and `(u12⁻¹) ^ 2 = 2 * ((u13⁻¹) ^ 2 + (u23⁻¹) ^ 2)`, contradiction (`15 = 0`). -/
lemma no_sol_adj_three_zeros_profile {κ : Type*} [Field κ] [CharZero κ]
    {u12 u13 u23 : κ} (h12 : u12 ≠ 0) (h13 : u13 ≠ 0) (h23 : u23 ≠ 0)
    (hcube : u13 ^ 3 = u23 ^ 3)
    (hsum : u12 + u13 + u23 = 0)
    (hsq : (u12⁻¹) ^ 2 = 2 * ((u13⁻¹) ^ 2 + (u23⁻¹) ^ 2)) : False := by
  let x : κ := u23 * u13⁻¹
  have hx3 : x ^ 3 - 1 = 0 := by
    dsimp [x]; rw [mul_pow, inv_pow, ← hcube, mul_inv_cancel₀ (pow_ne_zero 3 h13), sub_self]
  have hu12_eq : u12 = -(u13 + u23) := by linear_combination hsum
  have hclr : (u13 * u23) ^ 2 = 2 * (u23 ^ 2 + u13 ^ 2) * u12 ^ 2 := by
    have h12_2 : u12 ^ 2 ≠ 0 := pow_ne_zero 2 h12
    have h13_2 : u13 ^ 2 ≠ 0 := pow_ne_zero 2 h13
    have h23_2 : u23 ^ 2 ≠ 0 := pow_ne_zero 2 h23
    have h1 := congrArg (fun z => z * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2)) hsq
    have hlhs : (u12⁻¹) ^ 2 * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2) = (u13 * u23) ^ 2 := by
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h12_2, one_mul]; ring
    have hrhs : 2 * ((u13⁻¹) ^ 2 + (u23⁻¹) ^ 2) * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2) =
        2 * (u23 ^ 2 + u13 ^ 2) * u12 ^ 2 := by
      rw [inv_pow, inv_pow]
      calc 2 * ((u13 ^ 2)⁻¹ + (u23 ^ 2)⁻¹) * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2)
          = 2 * (((u13 ^ 2)⁻¹ * u13 ^ 2) * u23 ^ 2 + ((u23 ^ 2)⁻¹ * u23 ^ 2) * u13 ^ 2) *
              u12 ^ 2 := by ring
        _ = 2 * (u23 ^ 2 + u13 ^ 2) * u12 ^ 2 := by
          rw [inv_mul_cancel₀ h13_2, inv_mul_cancel₀ h23_2]; ring
    change (u12⁻¹) ^ 2 * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2) =
      2 * ((u13⁻¹) ^ 2 + (u23⁻¹) ^ 2) * (u12 ^ 2 * u13 ^ 2 * u23 ^ 2) at h1
    rw [hlhs, hrhs] at h1
    exact h1
  rw [hu12_eq] at hclr
  have hx_poly : 2 * (x ^ 2 + 1) * (x + 1) ^ 2 - x ^ 2 = 0 := by
    dsimp [x]
    have h13_4 : u13 ^ 4 ≠ 0 := pow_ne_zero 4 h13
    apply mul_right_cancel₀ h13_4
    rw [zero_mul]
    have hrew : (2 * ((u23 * u13⁻¹) ^ 2 + 1) * (u23 * u13⁻¹ + 1) ^ 2 - (u23 * u13⁻¹) ^ 2) *
        u13 ^ 4 =
        2 * (u23 ^ 2 + u13 ^ 2) * (-(u13 + u23)) ^ 2 - (u13 * u23) ^ 2 := by
      have hi : u13⁻¹ * u13 = 1 := inv_mul_cancel₀ h13
      calc (2 * ((u23 * u13⁻¹) ^ 2 + 1) * (u23 * u13⁻¹ + 1) ^ 2 - (u23 * u13⁻¹) ^ 2) * u13 ^ 4
          = 2 * (u23 ^ 2 * (u13⁻¹ * u13) ^ 2 + u13 ^ 2) *
              (u23 * (u13⁻¹ * u13) + u13) ^ 2 -
              u23 ^ 2 * (u13⁻¹ * u13) ^ 2 * u13 ^ 2 := by ring
        _ = 2 * (u23 ^ 2 + u13 ^ 2) * (-(u13 + u23)) ^ 2 - (u13 * u23) ^ 2 := by
          rw [hi]; ring
    rw [hrew, hclr, sub_self]
  have h15 : (15 : κ) = 0 := by
    linear_combination (-4 * x ^ 3 - 2 * x ^ 2 + 2 * x - 11) * hx3 +
      (2 * x ^ 2 - 3 * x + 2) * hx_poly
  exact (by norm_num : (15 : κ) ≠ 0) h15

/-- If `u1, u2, u3 ≠ 0` satisfy `u1 + u2 + u3 = 0` and `(u1⁻¹)^2 + (u2⁻¹)^2 + (u3⁻¹)^2 = 0`,
then `u1^3 = u1 * u2 * u3`, `u2^3 = u1 * u2 * u3`, and `u3^3 = u1 * u2 * u3` (`0 sorry`). -/
lemma equal_cubes_of_sq_sum_zero_and_inv_sum_zero {κ : Type*} [Field κ]
    {u1 u2 u3 : κ} (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0)
    (hsum : u1 + u2 + u3 = 0)
    (hsq_inv : (u1⁻¹) ^ 2 + (u2⁻¹) ^ 2 + (u3⁻¹) ^ 2 = 0) :
    u1 ^ 3 = u1 * u2 * u3 ∧ u2 ^ 3 = u1 * u2 * u3 ∧ u3 ^ 3 = u1 * u2 * u3 := by
  let a := u1⁻¹
  let b := u2⁻¹
  let c := u3⁻¹
  have he2 : b * c + a * c + a * b = 0 := by
    dsimp [a, b, c]
    have hmul : (u1 + u2 + u3) * (u1⁻¹ * u2⁻¹ * u3⁻¹) = 0 := by rw [hsum, zero_mul]
    have hrew : (u1 + u2 + u3) * (u1⁻¹ * u2⁻¹ * u3⁻¹) =
        u2⁻¹ * u3⁻¹ + u1⁻¹ * u3⁻¹ + u1⁻¹ * u2⁻¹ := by
      calc (u1 + u2 + u3) * (u1⁻¹ * u2⁻¹ * u3⁻¹)
          = (u1 * u1⁻¹) * (u2⁻¹ * u3⁻¹) + (u2 * u2⁻¹) * (u1⁻¹ * u3⁻¹) +
              (u3 * u3⁻¹) * (u1⁻¹ * u2⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_inv_cancel₀ h3]; ring
    rwa [hrew] at hmul
  have he1_sq : (a + b + c) ^ 2 = 0 := by
    dsimp [a, b, c] at hsq_inv ⊢
    linear_combination hsq_inv + 2 * he2
  have he1 : a + b + c = 0 := sq_eq_zero_iff.mp he1_sq
  have hu_e2 : u2 * u3 + u1 * u3 + u1 * u2 = 0 := by
    have hmul : (a + b + c) * (u1 * u2 * u3) = 0 := by rw [he1, zero_mul]
    have hrew : (a + b + c) * (u1 * u2 * u3) = u2 * u3 + u1 * u3 + u1 * u2 := by
      dsimp [a, b, c]
      calc (u1⁻¹ + u2⁻¹ + u3⁻¹) * (u1 * u2 * u3)
          = (u1⁻¹ * u1) * (u2 * u3) + (u2⁻¹ * u2) * (u1 * u3) +
              (u3⁻¹ * u3) * (u1 * u2) := by ring
        _ = _ := by rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3]; ring
    rwa [hrew] at hmul
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u1 ^ 2 * hsum - u1 * hu_e2
  · linear_combination u2 ^ 2 * hsum - u2 * hu_e2
  · linear_combination u3 ^ 2 * hsum - u3 * hu_e2

/-! ## 2. Unconditional Regime-1 `orderTop`, Leading-Zero Reciprocals, & Regime-2 Force Balance (`0 sorry`) -/

/-- Unconditional `orderTop` version of Regime 1 (`i_ω.order < τ_inv.order - 1`):
for ANY `f` (including `f = 0` or `f.coeff m = 0`) with `m ≤ f.orderTop`,
`m + 2 * i_ω.order ≤ (covDeriv^2 f).orderTop`. -/
lemma orderTop_covDeriv_sq_of_lt {κ : Type*} [Field κ] [CharZero κ]
    {τ_inv i_ω f : LaurentSeries κ}
    (hτ : τ_inv ≠ 0) (hω : i_ω ≠ 0)
    (hlt : i_ω.order < τ_inv.order - 1)
    {m : ℤ} (hf : (m : WithTop ℤ) ≤ f.orderTop) :
    ((m + 2 * i_ω.order : ℤ) : WithTop ℤ) ≤
      (covDeriv τ_inv i_ω (covDeriv τ_inv i_ω f)).orderTop := by
  have step : ∀ {g : LaurentSeries κ} {a : ℤ}, (a : WithTop ℤ) ≤ g.orderTop →
      ((a + i_ω.order : ℤ) : WithTop ℤ) ≤ (covDeriv τ_inv i_ω g).orderTop := by
    intro g a hg
    dsimp [covDeriv]
    have hτ_ord : ((τ_inv.order : ℤ) : WithTop ℤ) ≤ τ_inv.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hτ]
    have hω_ord : ((i_ω.order : ℤ) : WithTop ℤ) ≤ i_ω.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hω]
    have hdf : ((τ_inv.order + (a - 1) : ℤ) : WithTop ℤ) ≤ (τ_inv * derivLaurent g).orderTop :=
      orderTop_mul_ge hτ_ord (orderTop_derivLaurent_ge g hg)
    have hωg : ((a + i_ω.order : ℤ) : WithTop ℤ) ≤ (i_ω * g).orderTop := by
      rw [add_comm]; exact orderTop_mul_ge hω_ord hg
    have hle_z : a + i_ω.order ≤ τ_inv.order + (a - 1) := by omega
    exact orderTop_add_ge (le_trans (WithTop.coe_le_coe.mpr hle_z) hdf) hωg
  have h1 := step hf
  have h2 := step h1
  rwa [show (m + i_ω.order + i_ω.order : ℤ) = m + 2 * i_ω.order by omega] at h2

/-- Quotient valuation lemma in `LaurentSeries κ`: if `f * g = h` with `f ≠ 0`, `f.order = a`,
and `c ≤ h.orderTop`, then `(c - a) ≤ g.orderTop` and `g.coeff (c - a) = h.coeff c * (f.coeff a)⁻¹`. -/
lemma orderTop_and_coeff_of_mul_eq {κ : Type*} [Field κ]
    {f g h : LaurentSeries κ} {a c : ℤ}
    (hf_ne : f ≠ 0) (hf_ord : f.order = a)
    (hh : (c : WithTop ℤ) ≤ h.orderTop) (hprod : f * g = h) :
    (((c - a : ℤ) : WithTop ℤ) ≤ g.orderTop) ∧
      g.coeff (c - a) = h.coeff c * (f.coeff a)⁻¹ := by
  have hg_eq : g = h * f⁻¹ := by
    rw [← hprod, mul_comm f g, mul_assoc, mul_inv_cancel₀ hf_ne, mul_one]
  obtain ⟨hinv_ord, hinv_c⟩ := order_inv_laurent hf_ne
  have hinv_ge : ((-a : ℤ) : WithTop ℤ) ≤ (f⁻¹).orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hf_ne), hinv_ord, hf_ord]
  have hge : ((c - a : ℤ) : WithTop ℤ) ≤ g.orderTop := by
    rw [hg_eq, show (c - a : ℤ) = c + -a by omega]
    exact orderTop_mul_ge hh hinv_ge
  refine ⟨hge, ?_⟩
  rw [hg_eq, show (c - a : ℤ) = c + -a by omega, coeff_mul_at_sum_orderTop hh hinv_ge]
  subst hf_ord
  rw [hinv_c]

namespace CovariantCircularArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (C : CovariantCircularArc κ)

/-- `C.i_sign` is automatically a constant Laurent series (`C.i_sign ^ 2 = -1` implies
`derivLaurent C.i_sign = 0`, so `C.i_sign.coeff m = 0` for all `m ≠ 0`). -/
lemma i_sign_coeff_of_ne_zero {m : ℤ} (hm : m ≠ 0) : C.i_sign.coeff m = 0 := by
  have hi_ne : C.i_sign ≠ 0 := fun h0 => by
    have h := C.hi_sq; rw [h0, zero_pow (by norm_num)] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  have hd := congrArg derivLaurent C.hi_sq
  have hd_rhs : derivLaurent (-1 : LaurentSeries κ) = 0 := by
    rw [map_neg, derivLaurent.map_one_eq_zero, neg_zero]
  have hd_lhs : derivLaurent (C.i_sign ^ 2) = 2 * C.i_sign * derivLaurent C.i_sign := by
    rw [sq, derivLaurent.leibniz, smul_eq_mul]; ring
  rw [hd_lhs, hd_rhs] at hd
  have h2i_ne : (2 : LaurentSeries κ) * C.i_sign ≠ 0 :=
    mul_ne_zero (by norm_num) hi_ne
  have hderiv0 : derivLaurent C.i_sign = 0 := (mul_eq_zero.mp hd).resolve_left h2i_ne
  have hc := congrArg (fun s : LaurentSeries κ => s.coeff (m - 1)) hderiv0
  rw [coeff_derivLaurent, sub_add_cancel, HahnSeries.coeff_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr hm)

/-- Leading reciprocal table at maximal zero order `s` (`u_s i j = (C.rM i j).coeff (-s)`). -/
noncomputable def uLeadZero (s : ℤ) (i j : Fin 4) : κ :=
  (C.rM i j).coeff (-s)

lemma uLeadZero_diag (s : ℤ) (i : Fin 4) : C.uLeadZero s i i = 0 := by
  dsimp [uLeadZero]; rw [C.hr_diag i, HahnSeries.coeff_zero]

lemma uLeadZero_comm (s : ℤ) (i j : Fin 4) : C.uLeadZero s i j = C.uLeadZero s j i := by
  dsimp [uLeadZero]; rw [C.hr_comm i j]

lemma rM_orderTop_ge_neg_max {s : ℤ}
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    {i j : Fin 4} (hij : i ≠ j) :
    ((-s : ℤ) : WithTop ℤ) ≤ (C.rM i j).orderTop := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.rM_ne_zero hij),
      (C.order_rM hij).1, WithTop.coe_le_coe]
  have h := hmax i j hij
  omega

lemma uLeadZero_ne_zero_iff {s : ℤ}
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    {i j : Fin 4} (hij : i ≠ j) :
    C.uLeadZero s i j ≠ 0 ↔ (C.dM i j).order = s := by
  dsimp [uLeadZero]
  obtain ⟨hr_ord, hr_c⟩ := C.order_rM hij
  constructor
  · intro hne
    have hle := hmax i j hij
    by_contra hne_s
    have hlt : (C.dM i j).order < s := lt_of_le_of_ne hle hne_s
    have hgt : ((-s : ℤ) : WithTop ℤ) < (C.rM i j).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.rM_ne_zero hij), hr_ord]
      exact WithTop.coe_lt_coe.mpr (by omega)
    exact hne (HahnSeries.coeff_eq_zero_of_lt_orderTop hgt)
  · intro heq
    rw [heq] at hr_c
    rw [hr_c]
    exact inv_ne_zero (by
      rw [← heq]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hij))

lemma uLeadZero_inv_eq_dM_coeff {s : ℤ} {i j : Fin 4} (hij : i ≠ j)
    (heq : (C.dM i j).order = s) :
    (C.uLeadZero s i j)⁻¹ = (C.dM i j).coeff s := by
  dsimp [uLeadZero]
  obtain ⟨_, hr_c⟩ := C.order_rM hij
  rw [heq] at hr_c
  rw [hr_c, inv_inv]

lemma sum_uLeadZero_eq_zero {s : ℤ} (hs : 1 ≤ s) :
    C.uLeadZero s 0 1 + C.uLeadZero s 0 2 + C.uLeadZero s 0 3 +
      C.uLeadZero s 1 2 + C.uLeadZero s 1 3 + C.uLeadZero s 2 3 = 0 := by
  have hc := congrArg (fun f : LaurentSeries κ => f.coeff (-s)) C.hr_sum
  have hrhs0 : (HahnSeries.C (algebraMap ℂ κ (C.U0 : ℂ)) : LaurentSeries κ).coeff (-s) = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
  rw [hrhs0, Fin.sum_univ_six] at hc
  simp only [HahnSeries.coeff_add, sqDistPair, Matrix.cons_val] at hc
  exact hc

/-- Exact `orderTop ≥ -n - 3s` and `-n - 3s` coefficient formula for `Dp^2 (C.qP i)` and
`Dm^2 (C.qM i)` in any leading-`-n` frame (`0 sorry`). -/
lemma accel_orderTop_and_coeff_neg_n_sub_three_s
    {n s : ℤ}
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop)
    (i : Fin 4) :
    (((-n - 3 * s : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i))).orderTop) ∧
    (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i))).coeff (-n - 3 * s) =
      (∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qP j).coeff (-n) - (C.qP i).coeff (-n))) ∧
    (((-n - 3 * s : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i))).orderTop) ∧
    (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i))).coeff (-n - 3 * s) =
      (∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qM j).coeff (-n) - (C.qM i).coeff (-n))) := by
  have hr3 : ∀ {j : Fin 4}, j ≠ i →
      (((-3 * s : ℤ) : WithTop ℤ) ≤ ((C.rM i j) ^ 3).orderTop) ∧
        ((C.rM i j) ^ 3).coeff (-3 * s) = (C.uLeadZero s i j) ^ 3 := by
    intro j hji
    have hr1 := C.rM_orderTop_ge_neg_max hmax hji.symm
    have hr2 : ((-2 * s : ℤ) : WithTop ℤ) ≤ ((C.rM i j) ^ 2).orderTop := by
      rw [sq, show (-2 * s : ℤ) = -s + -s by omega]
      exact orderTop_mul_ge hr1 hr1
    have hr2_c : ((C.rM i j) ^ 2).coeff (-2 * s) = (C.uLeadZero s i j) ^ 2 := by
      rw [sq, show (-2 * s : ℤ) = -s + -s by omega, coeff_mul_at_sum_orderTop hr1 hr1, ← sq]
      rfl
    have hr3_ge : ((-3 * s : ℤ) : WithTop ℤ) ≤ ((C.rM i j) ^ 3).orderTop := by
      rw [show (C.rM i j) ^ 3 = (C.rM i j) ^ 2 * C.rM i j by ring,
          show (-3 * s : ℤ) = -2 * s + -s by omega]
      exact orderTop_mul_ge hr2 hr1
    refine ⟨hr3_ge, ?_⟩
    rw [show (C.rM i j) ^ 3 = (C.rM i j) ^ 2 * C.rM i j by ring,
        show (-3 * s : ℤ) = -2 * s + -s by omega,
        coeff_mul_at_sum_orderTop hr2 hr1, hr2_c]
    dsimp [uLeadZero]; ring
  have hP_ge : ((-n - 3 * s : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i))).orderTop := by
    rw [C.Dp_sq_qP i]
    refine orderTop_sum_ge (Finset.univ.erase i) _ (-n - 3 * s) fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [show (-n - 3 * s : ℤ) = -3 * s + -n by omega]
    exact orderTop_mul_ge (hr3 hji).1 (orderTop_sub_ge (hP j) (hP i))
  have hM_ge : ((-n - 3 * s : ℤ) : WithTop ℤ) ≤
      (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i))).orderTop := by
    rw [C.Dm_sq_qM i]
    refine orderTop_sum_ge (Finset.univ.erase i) _ (-n - 3 * s) fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [show (-n - 3 * s : ℤ) = -3 * s + -n by omega]
    exact orderTop_mul_ge (hr3 hji).1 (orderTop_sub_ge (hM j) (hM i))
  have hP_c : (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i))).coeff (-n - 3 * s) =
      ∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qP j).coeff (-n) - (C.qP i).coeff (-n)) := by
    rw [C.Dp_sq_qP i]
    have hsum_eq : (∑ j ∈ Finset.univ.erase i, (C.rM i j) ^ 3 * (C.qP j - C.qP i)) =
        ∑ j : Fin 4, (C.rM i j) ^ 3 * (C.qP j - C.qP i) := by
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
    rw [hsum_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [HahnSeries.coeff_add]
    have hterm : ∀ j : Fin 4,
        ((C.rM i j) ^ 3 * (C.qP j - C.qP i)).coeff (-n - 3 * s) =
          (C.uLeadZero s i j) ^ 3 * ((C.qP j).coeff (-n) - (C.qP i).coeff (-n)) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [C.uLeadZero_diag]
      · rw [show (-n - 3 * s : ℤ) = -3 * s + -n by omega,
            coeff_mul_at_sum_orderTop (hr3 hji).1 (orderTop_sub_ge (hP j) (hP i)),
            (hr3 hji).2, HahnSeries.coeff_sub]
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
  have hM_c : (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i))).coeff (-n - 3 * s) =
      ∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qM j).coeff (-n) - (C.qM i).coeff (-n)) := by
    rw [C.Dm_sq_qM i]
    have hsum_eq : (∑ j ∈ Finset.univ.erase i, (C.rM i j) ^ 3 * (C.qM j - C.qM i)) =
        ∑ j : Fin 4, (C.rM i j) ^ 3 * (C.qM j - C.qM i) := by
      simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, sub_self, mul_zero, sub_zero]
    rw [hsum_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [HahnSeries.coeff_add]
    have hterm : ∀ j : Fin 4,
        ((C.rM i j) ^ 3 * (C.qM j - C.qM i)).coeff (-n - 3 * s) =
          (C.uLeadZero s i j) ^ 3 * ((C.qM j).coeff (-n) - (C.qM i).coeff (-n)) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [C.uLeadZero_diag]
      · rw [show (-n - 3 * s : ℤ) = -3 * s + -n by omega,
            coeff_mul_at_sum_orderTop (hr3 hji).1 (orderTop_sub_ge (hM j) (hM i)),
            (hr3 hji).2, HahnSeries.coeff_sub]
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
  exact ⟨hP_ge, hP_c, hM_ge, hM_c⟩

/-- **Master Regime-2 Force-Balance Theorem (`saari_equal_mass.tex:4818–4828, 4895–4906`, `0 sorry`):**
In any leading-`-n` frame (`n ≥ 1`, `s ≥ 1`) with `∃ i, P_lead i ≠ 0`, `∃ j, M_lead j ≠ 0`,
and `-1 ≤ (C.i_ω * C.τ_inv⁻¹).orderTop`:
1. `2 - 3 * s ≤ 2 * C.τ_inv.order` ALWAYS;
2. Whenever `2 * C.τ_inv.order ≤ 2 - 3 * s`, `¬(μ_P = 0 ∧ μ_M = 0)`;
3. If any body has a nonzero `-n - 3s` force in `(+)` or `(-)`, then `2 * C.τ_inv.order = 2 - 3 * s`
   and for every `i : Fin 4`,
   `μ_P * P_lead i = ∑ j, (uLeadZero s i j)^3 * (P_lead j - P_lead i)` and
   `μ_M * M_lead i = ∑ j, (uLeadZero s i j)^3 * (M_lead j - M_lead i)`. -/
theorem regime2_leading_force_balance
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop)
    (hP_nz : ∃ i : Fin 4, (C.qP i).coeff (-n) ≠ 0)
    (hM_nz : ∃ j : Fin 4, (C.qM j).coeff (-n) ≠ 0)
    (hα : ((-1 : ℤ) : WithTop ℤ) ≤ (C.i_ω * C.τ_inv⁻¹).orderTop) :
    let k := C.τ_inv.order
    let T_inv := C.τ_inv.coeff k
    let c_α := (C.i_ω * C.τ_inv⁻¹).coeff (-1)
    let μ_P := T_inv ^ 2 * (((-n : ℤ) : κ) + c_α) * (((-n + k - 1 : ℤ) : κ) + c_α)
    let μ_M := T_inv ^ 2 * (((-n : ℤ) : κ) - c_α) * (((-n + k - 1 : ℤ) : κ) - c_α)
    (2 - 3 * s ≤ 2 * k) ∧
    (2 * k ≤ 2 - 3 * s → ¬(μ_P = 0 ∧ μ_M = 0)) ∧
    ((∃ i : Fin 4,
        (∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qP j).coeff (-n) - (C.qP i).coeff (-n))) ≠ 0 ∨
        (∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qM j).coeff (-n) - (C.qM i).coeff (-n))) ≠ 0) →
      2 * k = 2 - 3 * s ∧
      ¬(μ_P = 0 ∧ μ_M = 0) ∧
      (∀ i : Fin 4,
        μ_P * (C.qP i).coeff (-n) =
          ∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qP j).coeff (-n) - (C.qP i).coeff (-n))) ∧
      (∀ i : Fin 4,
        μ_M * (C.qM i).coeff (-n) =
          ∑ j : Fin 4, (C.uLeadZero s i j) ^ 3 * ((C.qM j).coeff (-n) - (C.qM i).coeff (-n)))) := by
  intro k T_inv c_α μ_P μ_M
  have hT_ne : T_inv ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr C.hτ_ne
  have hα_neg : ((-1 : ℤ) : WithTop ℤ) ≤ ((-C.i_ω) * C.τ_inv⁻¹).orderTop := by
    rw [neg_mul, orderTop_neg_eq]; exact hα
  have hc_α_neg : ((-C.i_ω) * C.τ_inv⁻¹).coeff (-1) = -c_α := by
    rw [neg_mul, HahnSeries.coeff_neg]
  have hnot_both_zero : 2 * k ≤ 2 - 3 * s → ¬(μ_P = 0 ∧ μ_M = 0) := by
    intro hk_le ⟨hμP, hμM⟩
    dsimp [μ_P, μ_M] at hμP hμM
    have hT2_ne : T_inv ^ 2 ≠ 0 := pow_ne_zero 2 hT_ne
    have hP_roots : ((-n : ℤ) : κ) + c_α = 0 ∨ ((-n + k - 1 : ℤ) : κ) + c_α = 0 := by
      rcases mul_eq_zero.mp hμP with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left hT2_ne)
      · exact Or.inr h2
    have hM_roots : ((-n : ℤ) : κ) - c_α = 0 ∨ ((-n + k - 1 : ℤ) : κ) - c_α = 0 := by
      rcases mul_eq_zero.mp hμM with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left hT2_ne)
      · exact Or.inr h2
    rcases hP_roots with hP1 | hP2 <;> rcases hM_roots with hM1 | hM2
    · have h : ((-2 * n : ℤ) : κ) = 0 := by push_cast at hP1 hM1 ⊢; linear_combination hP1 + hM1
      have hz := Int.cast_eq_zero.mp h; omega
    · have h : ((-2 * n + k - 1 : ℤ) : κ) = 0 := by
        push_cast at hP1 hM2 ⊢; linear_combination hP1 + hM2
      have hz := Int.cast_eq_zero.mp h; omega
    · have h : ((-2 * n + k - 1 : ℤ) : κ) = 0 := by
        push_cast at hP2 hM1 ⊢; linear_combination hP2 + hM1
      have hz := Int.cast_eq_zero.mp h; omega
    · have h : ((-2 * n + 2 * k - 2 : ℤ) : κ) = 0 := by
        push_cast at hP2 hM2 ⊢; linear_combination hP2 + hM2
      have hz := Int.cast_eq_zero.mp h; omega
  have hk_ge : 2 - 3 * s ≤ 2 * k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨iP, hiP⟩ := hP_nz
    obtain ⟨jM, hjM⟩ := hM_nz
    obtain ⟨hFP_ge, _, _, _⟩ := C.accel_orderTop_and_coeff_neg_n_sub_three_s hmax hP hM iP
    obtain ⟨_, _, hFM_ge, _⟩ := C.accel_orderTop_and_coeff_neg_n_sub_three_s hmax hP hM jM
    obtain ⟨_, haccP⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα (hP iP)
    obtain ⟨_, haccM⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα_neg (hM jM)
    rw [hc_α_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at haccM
    have hP0 : (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP iP))).coeff
        (-n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hFP_ge)
    have hM0 : (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM jM))).coeff
        (-n + 2 * k - 2) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hFM_ge)
    rw [hP0] at haccP
    rw [hM0] at haccM
    have hμP0 : μ_P = 0 := (mul_eq_zero.mp haccP.symm).resolve_right hiP
    have hμM0 : μ_M = 0 := (mul_eq_zero.mp haccM.symm).resolve_right hjM
    exact hnot_both_zero (by omega) ⟨hμP0, hμM0⟩
  refine ⟨hk_ge, hnot_both_zero, ?_⟩
  rintro ⟨i0, hi0_nz⟩
  have hk_le : 2 * k ≤ 2 - 3 * s := by
    by_contra hgt
    push Not at hgt
    obtain ⟨_, hFP_c, _, hFM_c⟩ := C.accel_orderTop_and_coeff_neg_n_sub_three_s hmax hP hM i0
    obtain ⟨haccP_ge, _⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα (hP i0)
    obtain ⟨haccM_ge, _⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα_neg (hM i0)
    have hP0 : (covDeriv C.τ_inv C.i_ω (covDeriv C.τ_inv C.i_ω (C.qP i0))).coeff (-n - 3 * s) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) haccP_ge)
    have hM0 : (covDeriv C.τ_inv (-C.i_ω) (covDeriv C.τ_inv (-C.i_ω) (C.qM i0))).coeff
        (-n - 3 * s) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) haccM_ge)
    rw [hP0] at hFP_c
    rw [hM0] at hFM_c
    rcases hi0_nz with h1 | h2
    · exact h1 hFP_c.symm
    · exact h2 hFM_c.symm
  have hk_eq : 2 * k = 2 - 3 * s := by omega
  have hidx : -n + 2 * k - 2 = -n - 3 * s := by omega
  refine ⟨hk_eq, hnot_both_zero (by omega), fun i => ?_, fun i => ?_⟩
  · obtain ⟨_, hFP_c, _, _⟩ := C.accel_orderTop_and_coeff_neg_n_sub_three_s hmax hP hM i
    obtain ⟨_, haccP⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα (hP i)
    rw [hidx] at haccP
    exact haccP.symm.trans hFP_c
  · obtain ⟨_, _, _, hFM_c⟩ := C.accel_orderTop_and_coeff_neg_n_sub_three_s hmax hP hM i
    obtain ⟨_, haccM⟩ := coeff_covDeriv_sq_of_ge_neg_one C.hτ_ne hα_neg (hM i)
    rw [hc_α_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, hidx] at haccM
    exact haccM.symm.trans hFM_c

/-! ## 3. Permutation Transfer Helpers & Exclusion of Two Maximal Poles (`0 sorry`) -/

lemma dM_sqDistPair_edgeOfPair {a b : Fin 4} (hab : a ≠ b) :
    C.dM (sqDistPair (edgeOfPair a b)).1 (sqDistPair (edgeOfPair a b)).2 = C.dM a b := by
  revert hab
  fin_cases a <;> fin_cases b <;>
    first | (intro h; exact absurd rfl h) |
      (intro _; dsimp [edgeOfPair, sqDistPair, Matrix.cons_val]; first | rfl | exact C.hd_comm _ _)

end CovariantCircularArc

lemma permEdgeMask_left_inv (σ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    edgeOfPair (σ.symm (sqDistPair (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))).1)
      (σ.symm (sqDistPair (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))).2) = e := by
  have h1 : (sqDistPair (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)) =
      (σ (sqDistPair e).1, σ (sqDistPair e).2)) ∨
    (sqDistPair (edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2)) =
      (σ (sqDistPair e).2, σ (sqDistPair e).1)) := by
    have hne : σ (sqDistPair e).1 ≠ σ (sqDistPair e).2 :=
      σ.injective.ne (sqDistPair_fst_ne_snd e)
    generalize σ (sqDistPair e).1 = x at hne ⊢
    generalize σ (sqDistPair e).2 = y at hne ⊢
    revert hne
    fin_cases x <;> fin_cases y <;>
      first | (intro h; exact absurd rfl h) | (intro _; decide)
  have he_sym : ∀ u v : Fin 4, edgeOfPair u v = edgeOfPair v u := by
    intro u v; fin_cases u <;> fin_cases v <;> rfl
  have he_id : edgeOfPair (sqDistPair e).1 (sqDistPair e).2 = e := by
    fin_cases e <;> rfl
  rcases h1 with hp | hp
  · rw [congrArg Prod.fst hp, congrArg Prod.snd hp, σ.symm_apply_apply, σ.symm_apply_apply, he_id]
  · rw [congrArg Prod.fst hp, congrArg Prod.snd hp, σ.symm_apply_apply, σ.symm_apply_apply,
        he_sym, he_id]

lemma maskCount_permEdgeMask (σ : Equiv.Perm (Fin 4)) (mask : Fin 6 → Bool) :
    maskCount (permEdgeMask σ mask) = maskCount mask := by
  dsimp [maskCount]
  refine Finset.card_bij (fun e _ => edgeOfPair (σ (sqDistPair e).1) (σ (sqDistPair e).2))
    (fun e he => ?_) (fun e1 _ e2 _ h12 => ?_) (fun e' he' => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he
  · have h1 := permEdgeMask_left_inv σ e1
    have h2 := permEdgeMask_left_inv σ e2
    rw [h12] at h1
    exact h1.symm.trans h2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    let e0 := edgeOfPair (σ.symm (sqDistPair e').1) (σ.symm (sqDistPair e').2)
    have hinv : edgeOfPair (σ (sqDistPair e0).1) (σ (sqDistPair e0).2) = e' := by
      simpa [e0] using permEdgeMask_left_inv σ.symm e'
    refine ⟨e0, ?_, hinv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [permEdgeMask]
    rwa [hinv]

namespace CovariantCircularArc

variable {κ : Type*} [Field κ] [CharZero κ] [Algebra ℂ κ] (C : CovariantCircularArc κ)

lemma perm_order_mask_eq (σ : Equiv.Perm (Fin 4)) (m : ℤ) (e : Fin 6) :
    decide (((C.perm σ).dM (sqDistPair e).1 (sqDistPair e).2).order = m) =
      permEdgeMask σ (fun e' => decide ((C.dM (sqDistPair e').1 (sqDistPair e').2).order = m)) e := by
  have h := C.dM_sqDistPair_edgeOfPair (σ.injective.ne (sqDistPair_fst_ne_snd e))
  by_cases hx : (C.dM (σ (sqDistPair e).1) (σ (sqDistPair e).2)).order = m <;>
    simp [permEdgeMask, perm, h, hx]

/-- Helper for complementary 2 maximal poles (`{0, 5}`): when `P = (-p, p, -p, p)` and
`M = (-p, p, p, -p)` (`p ≠ 0`) and ALL FOUR nonmaximal edges `(0,2), (0,3), (1,2), (1,3)` have
order `s` (`n ≥ 1`, `s ≥ 1`), the angular form `C.Az` satisfies
`((2 * s - 1 : ℤ) : WithTop ℤ) ≤ C.Az.orderTop`. -/
lemma az_orderTop_of_compl_two_poles_four_zeros
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s) {p : κ} (hp : p ≠ 0)
    (hP : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qP k).orderTop)
    (hM : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (C.qM k).orderTop)
    (hP_vec : (C.qP 0).coeff (-n) = -p ∧ (C.qP 1).coeff (-n) = p ∧
              (C.qP 2).coeff (-n) = -p ∧ (C.qP 3).coeff (-n) = p)
    (hM_vec : (C.qM 0).coeff (-n) = -p ∧ (C.qM 1).coeff (-n) = p ∧
              (C.qM 2).coeff (-n) = p ∧ (C.qM 3).coeff (-n) = -p)
    (h02 : (C.dM 0 2).order = s) (h03 : (C.dM 0 3).order = s)
    (h12 : (C.dM 1 2).order = s) (h13 : (C.dM 1 3).order = s) :
    ((2 * s - 1 : ℤ) : WithTop ℤ) ≤ C.Az.orderTop := by
  rcases hP_vec with ⟨hP0, hP1, hP2, hP3⟩
  rcases hM_vec with ⟨hM0, hM1, hM2, hM3⟩
  have h2p : (2 : κ) * p ≠ 0 := mul_ne_zero (by norm_num) hp
  have hn2p : -(2 : κ) * p ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr h2p
  have hZ_ord : ∀ {a b : Fin 4} (hab : a ≠ b), (C.dM a b).order = s →
      ((2 * s : ℤ) : WithTop ℤ) ≤ ((C.dM a b) ^ 2).orderTop := by
    intro a b hab heq
    rw [sq, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hab),
        heq, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by omega)
  have hΔP02 : ((2 * s + n : ℤ) : WithTop ℤ) ≤ (C.qP 2 - C.qP 0).orderTop := by
    have hM02_c : (C.qM 2 - C.qM 0).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_sub, hM2, hM0, show p - -p = (2 : κ) * p by ring]; exact h2p
    obtain ⟨hM02_ne, hM02_ord⟩ :=
      order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_sub_ge (hM 2) (hM 0), hM02_c⟩
    have h := (orderTop_and_coeff_of_mul_eq hM02_ne hM02_ord
      (hZ_ord (by decide : (0 : Fin 4) ≠ 2) h02)
      (by rw [mul_comm, ← C.hd_sq 0 2])).1
    rwa [show (2 * s - -n : ℤ) = 2 * s + n by omega] at h
  have hΔP13 : ((2 * s + n : ℤ) : WithTop ℤ) ≤ (C.qP 3 - C.qP 1).orderTop := by
    have hM13_c : (C.qM 3 - C.qM 1).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_sub, hM3, hM1, show -p - p = -(2 : κ) * p by ring]; exact hn2p
    obtain ⟨hM13_ne, hM13_ord⟩ :=
      order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_sub_ge (hM 3) (hM 1), hM13_c⟩
    have h := (orderTop_and_coeff_of_mul_eq hM13_ne hM13_ord
      (hZ_ord (by decide : (1 : Fin 4) ≠ 3) h13)
      (by rw [mul_comm, ← C.hd_sq 1 3])).1
    rwa [show (2 * s - -n : ℤ) = 2 * s + n by omega] at h
  have hΔM03 : ((2 * s + n : ℤ) : WithTop ℤ) ≤ (C.qM 3 - C.qM 0).orderTop := by
    have hP03_c : (C.qP 3 - C.qP 0).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_sub, hP3, hP0, show p - -p = (2 : κ) * p by ring]; exact h2p
    obtain ⟨hP03_ne, hP03_ord⟩ :=
      order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_sub_ge (hP 3) (hP 0), hP03_c⟩
    have h := (orderTop_and_coeff_of_mul_eq hP03_ne hP03_ord
      (hZ_ord (by decide : (0 : Fin 4) ≠ 3) h03)
      (C.hd_sq 0 3).symm).1
    rwa [show (2 * s - -n : ℤ) = 2 * s + n by omega] at h
  have hΔM12 : ((2 * s + n : ℤ) : WithTop ℤ) ≤ (C.qM 2 - C.qM 1).orderTop := by
    have hP12_c : (C.qP 2 - C.qP 1).coeff (-n) ≠ 0 := by
      rw [HahnSeries.coeff_sub, hP2, hP1, show -p - p = -(2 : κ) * p by ring]; exact hn2p
    obtain ⟨hP12_ne, hP12_ord⟩ :=
      order_eq_iff_orderTop_and_coeff.mpr ⟨orderTop_sub_ge (hP 2) (hP 1), hP12_c⟩
    have h := (orderTop_and_coeff_of_mul_eq hP12_ne hP12_ord
      (hZ_ord (by decide : (1 : Fin 4) ≠ 2) h12)
      (C.hd_sq 1 2).symm).1
    rwa [show (2 * s - -n : ℤ) = 2 * s + n by omega] at h
  let uP := C.qP 1 - C.qP 0
  let uM := C.qM 1 - C.qM 0
  let dP02 := C.qP 2 - C.qP 0
  let dP13 := C.qP 3 - C.qP 1
  let dM03 := C.qM 3 - C.qM 0
  let dM12 := C.qM 2 - C.qM 1
  have h4Az : (4 : LaurentSeries κ) * C.Az =
      dM03 * (derivLaurent dP02 - 3 * derivLaurent dP13 - 2 * derivLaurent uP) +
      dM12 * (-3 * derivLaurent dP02 + derivLaurent dP13 + 2 * derivLaurent uP) +
      dP02 * (-derivLaurent dM03 + 3 * derivLaurent dM12 + 2 * derivLaurent uM) +
      dP13 * (3 * derivLaurent dM03 - derivLaurent dM12 - 2 * derivLaurent uM) +
      2 * uP * (derivLaurent dM03 - derivLaurent dM12) -
      2 * uM * (derivLaurent dP02 - derivLaurent dP13) := by
    have hsP := C.hsum_qP
    have hsM := C.hsum_qM
    rw [Fin.sum_univ_four] at hsP hsM
    dsimp [Az, uP, uM, dP02, dP13, dM03, dM12]
    rw [Fin.sum_univ_four]
    simp only [map_sub]
    linear_combination
      (derivLaurent (C.qM 0) + derivLaurent (C.qM 1) + derivLaurent (C.qM 2) +
        derivLaurent (C.qM 3)) * hsP -
      (derivLaurent (C.qP 0) + derivLaurent (C.qP 1) + derivLaurent (C.qP 2) +
        derivLaurent (C.qP 3)) * hsM
  have hc2_ord : ∀ {g : LaurentSeries κ} {m : ℤ},
      (m : WithTop ℤ) ≤ g.orderTop → (m : WithTop ℤ) ≤ ((2 : LaurentSeries κ) * g).orderTop := by
    intro g m hg
    have hce : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
      (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
    rw [hce]; have h1 := orderTop_mul_ge (orderTop_C_nonneg (2 : κ)) hg
    rwa [zero_add] at h1
  have hc3_ord : ∀ {g : LaurentSeries κ} {m : ℤ},
      (m : WithTop ℤ) ≤ g.orderTop → (m : WithTop ℤ) ≤ ((3 : LaurentSeries κ) * g).orderTop := by
    intro g m hg
    have hce : (3 : LaurentSeries κ) = HahnSeries.C (3 : κ) :=
      (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 3).symm
    rw [hce]; have h1 := orderTop_mul_ge (orderTop_C_nonneg (3 : κ)) hg
    rwa [zero_add] at h1
  have huP_ge : ((-n : ℤ) : WithTop ℤ) ≤ uP.orderTop := orderTop_sub_ge (hP 1) (hP 0)
  have huM_ge : ((-n : ℤ) : WithTop ℤ) ≤ uM.orderTop := orderTop_sub_ge (hM 1) (hM 0)
  have hduP : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent uP).orderTop :=
    orderTop_derivLaurent_ge uP huP_ge
  have hduM : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent uM).orderTop :=
    orderTop_derivLaurent_ge uM huM_ge
  have hddP02 : ((2 * s + n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dP02).orderTop :=
    orderTop_derivLaurent_ge dP02 hΔP02
  have hddP13 : ((2 * s + n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dP13).orderTop :=
    orderTop_derivLaurent_ge dP13 hΔP13
  have hddM03 : ((2 * s + n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dM03).orderTop :=
    orderTop_derivLaurent_ge dM03 hΔM03
  have hddM12 : ((2 * s + n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dM12).orderTop :=
    orderTop_derivLaurent_ge dM12 hΔM12
  have hddP02_ge : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dP02).orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hddP02
  have hddP13_ge : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dP13).orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hddP13
  have hddM03_ge : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dM03).orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hddM03
  have hddM12_ge : ((-n - 1 : ℤ) : WithTop ℤ) ≤ (derivLaurent dM12).orderTop :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) hddM12
  have hsum1 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (dM03 * (derivLaurent dP02 - 3 * derivLaurent dP13 - 2 * derivLaurent uP)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (2 * s + n) + (-n - 1) by omega]
    exact orderTop_mul_ge hΔM03
      (orderTop_sub_ge (orderTop_sub_ge hddP02_ge (hc3_ord hddP13_ge)) (hc2_ord hduP))
  have hsum2 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (dM12 * (-3 * derivLaurent dP02 + derivLaurent dP13 + 2 * derivLaurent uP)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (2 * s + n) + (-n - 1) by omega]
    exact orderTop_mul_ge hΔM12
      (orderTop_add_ge (orderTop_add_ge
        (by rw [neg_mul, orderTop_neg_eq]; exact hc3_ord hddP02_ge) hddP13_ge) (hc2_ord hduP))
  have hsum3 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (dP02 * (-derivLaurent dM03 + 3 * derivLaurent dM12 + 2 * derivLaurent uM)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (2 * s + n) + (-n - 1) by omega]
    exact orderTop_mul_ge hΔP02
      (orderTop_add_ge (orderTop_add_ge (by rw [orderTop_neg_eq]; exact hddM03_ge)
        (hc3_ord hddM12_ge)) (hc2_ord hduM))
  have hsum4 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (dP13 * (3 * derivLaurent dM03 - derivLaurent dM12 - 2 * derivLaurent uM)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (2 * s + n) + (-n - 1) by omega]
    exact orderTop_mul_ge hΔP13
      (orderTop_sub_ge (orderTop_sub_ge (hc3_ord hddM03_ge) hddM12_ge) (hc2_ord hduM))
  have hsum5 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (2 * uP * (derivLaurent dM03 - derivLaurent dM12)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (-n) + (2 * s + n - 1) by omega]
    exact orderTop_mul_ge (hc2_ord huP_ge) (orderTop_sub_ge hddM03 hddM12)
  have hsum6 : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤
      (2 * uM * (derivLaurent dP02 - derivLaurent dP13)).orderTop := by
    rw [show (2 * s - 1 : ℤ) = (-n) + (2 * s + n - 1) by omega]
    exact orderTop_mul_ge (hc2_ord huM_ge) (orderTop_sub_ge hddP02 hddP13)
  have h4Az_ge : ((2 * s - 1 : ℤ) : WithTop ℤ) ≤ ((4 : LaurentSeries κ) * C.Az).orderTop := by
    rw [h4Az]
    exact orderTop_sub_ge
      (orderTop_add_ge (orderTop_add_ge (orderTop_add_ge (orderTop_add_ge hsum1 hsum2) hsum3)
        hsum4) hsum5) hsum6
  have hc4 : HahnSeries.C ((4 : κ)⁻¹) * (4 : LaurentSeries κ) = 1 := by
    have h4 : (4 : LaurentSeries κ) = HahnSeries.C (4 : κ) :=
      (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 4).symm
    rw [h4, ← map_mul, inv_mul_cancel₀ (by norm_num : (4 : κ) ≠ 0), map_one]
  have hAz_eq : C.Az = HahnSeries.C ((4 : κ)⁻¹) * ((4 : LaurentSeries κ) * C.Az) := by
    rw [← mul_assoc, hc4, one_mul]
  rw [hAz_eq]
  have h1 := orderTop_mul_ge (orderTop_C_nonneg ((4 : κ)⁻¹)) h4Az_ge
  rwa [zero_add] at h1

/-- Exclude complementary 2 maximal poles (`{0, 5}`, i.e. `(0,1)` and `(2,3)` have order `-n`,
while `(0,2), (0,3), (1,2), (1,3)` have order `> -n`) with any zero of max order `s ≥ 1`. -/
theorem exclude_two_max_poles_compl
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hpole0 : (C.dM 0 1).order = -n) (hpole5 : (C.dM 2 3).order = -n)
    (hnon1 : -n < (C.dM 0 2).order) (hnon2 : -n < (C.dM 0 3).order)
    (hnon3 : -n < (C.dM 1 2).order) (hnon4 : -n < (C.dM 1 3).order)
    (hzero_ex : ∃ e : Fin 6, (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s) : False := by
  have hne01 : (0 : Fin 4) ≠ 1 := by decide
  let R0 := C.reorient hne01
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne01 hn hmin hpole0
  obtain ⟨hsumP0, hsumM0, hIn00, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hsumP0 hsumM0 hIn00 hPM0
  have hd01_ne : (C.dM 0 1).coeff (-n) ≠ 0 := by
    rw [← hpole0]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne01)
  have hP10_R0 : (R0.qP 1).coeff (-n) - (R0.qP 0).coeff (-n) = (C.dM 0 1).coeff (-n) := by
    rw [← HahnSeries.coeff_sub, C.reorient_qP_sub hne01]
  have hM10_R0 : (R0.qM 1).coeff (-n) - (R0.qM 0).coeff (-n) = (C.dM 0 1).coeff (-n) := by
    rw [← HahnSeries.coeff_sub, C.reorient_qM_sub hne01]
  have hZ0 : ∀ {a b : Fin 4} (hab : a ≠ b), -n < (C.dM a b).order →
      ((R0.dM a b) ^ 2).coeff (-2 * n) = 0 := by
    intro a b hab hgt
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM a b).orderTop + (C.dM a b).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hab), ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  have hZ23_ne : ((R0.dM 2 3) ^ 2).coeff (-2 * n) ≠ 0 := by
    change ((C.dM 2 3) ^ 2).coeff (-2 * n) ≠ 0
    have hd23_ge : ((-n : ℤ) : WithTop ℤ) ≤ (C.dM 2 3).orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), hpole5]
    rw [sq, show (-2 * n : ℤ) = -n + -n by omega, coeff_mul_at_sum_orderTop hd23_ge hd23_ge]
    have hc : (C.dM 2 3).coeff (-n) ≠ 0 := by
      rw [← hpole5]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero (by decide))
    exact mul_ne_zero hc hc
  have hbody2 : ((R0.qP 2).coeff (-n) = (R0.qP 0).coeff (-n) ∧
                 (R0.qM 2).coeff (-n) = (R0.qM 1).coeff (-n)) ∨
                ((R0.qP 2).coeff (-n) = (R0.qP 1).coeff (-n) ∧
                 (R0.qM 2).coeff (-n) = (R0.qM 0).coeff (-n)) := by
    have hz02 := (hPM0 0 2).trans (hZ0 (by decide) hnon1)
    have hz12 := (hPM0 1 2).trans (hZ0 (by decide) hnon3)
    rcases mul_eq_zero.mp hz02 with h1 | h2
    · refine Or.inl ⟨sub_eq_zero.mp h1, ?_⟩
      have hP21 : (R0.qP 2).coeff (-n) - (R0.qP 1).coeff (-n) ≠ 0 := by
        rw [sub_eq_zero.mp h1, ← neg_sub, hP10_R0]; exact neg_ne_zero.mpr hd01_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz12).resolve_left hP21)
    · refine Or.inr ⟨?_, sub_eq_zero.mp h2⟩
      have hM21 : (R0.qM 2).coeff (-n) - (R0.qM 1).coeff (-n) ≠ 0 := by
        rw [sub_eq_zero.mp h2, ← neg_sub, hM10_R0]; exact neg_ne_zero.mpr hd01_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz12).resolve_right hM21)
  have hbody3 : ((R0.qP 3).coeff (-n) = (R0.qP 0).coeff (-n) ∧
                 (R0.qM 3).coeff (-n) = (R0.qM 1).coeff (-n)) ∨
                ((R0.qP 3).coeff (-n) = (R0.qP 1).coeff (-n) ∧
                 (R0.qM 3).coeff (-n) = (R0.qM 0).coeff (-n)) := by
    have hz03 := (hPM0 0 3).trans (hZ0 (by decide) hnon2)
    have hz13 := (hPM0 1 3).trans (hZ0 (by decide) hnon4)
    rcases mul_eq_zero.mp hz03 with h1 | h2
    · refine Or.inl ⟨sub_eq_zero.mp h1, ?_⟩
      have hP31 : (R0.qP 3).coeff (-n) - (R0.qP 1).coeff (-n) ≠ 0 := by
        rw [sub_eq_zero.mp h1, ← neg_sub, hP10_R0]; exact neg_ne_zero.mpr hd01_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz13).resolve_left hP31)
    · refine Or.inr ⟨?_, sub_eq_zero.mp h2⟩
      have hM31 : (R0.qM 3).coeff (-n) - (R0.qM 1).coeff (-n) ≠ 0 := by
        rw [sub_eq_zero.mp h2, ← neg_sub, hM10_R0]; exact neg_ne_zero.mpr hd01_ne
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz13).resolve_right hM31)
  have hex_R : ∃ (R : CovariantCircularArc κ) (p : κ),
      p ≠ 0 ∧
      (∀ a b : Fin 4, a ≠ b → -n ≤ (R.dM a b).order) ∧
      (∀ a b : Fin 4, a ≠ b → (R.dM a b).order ≤ s) ∧
      (R.dM 0 1).order = -n ∧ (R.dM 2 3).order = -n ∧
      (∃ e : Fin 6, (R.dM (sqDistPair e).1 (sqDistPair e).2).order = s) ∧
      (∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop) ∧
      (∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop) ∧
      ((R.qP 0).coeff (-n) = -p ∧ (R.qP 1).coeff (-n) = p ∧
       (R.qP 2).coeff (-n) = -p ∧ (R.qP 3).coeff (-n) = p) ∧
      ((R.qM 0).coeff (-n) = -p ∧ (R.qM 1).coeff (-n) = p ∧
       (R.qM 2).coeff (-n) = p ∧ (R.qM 3).coeff (-n) = -p) := by
    let p : κ := (2 : κ)⁻¹ * (C.dM 0 1).coeff (-n)
    have hp_ne : p ≠ 0 := mul_ne_zero (inv_ne_zero (by norm_num)) hd01_ne
    have h23_ne := hPM0 2 3
    rcases hbody2 with ⟨hP2, hM2⟩ | ⟨hP2, hM2⟩
    · rcases hbody3 with ⟨hP3, _⟩ | ⟨hP3, hM3⟩
      · exfalso; apply hZ23_ne; rw [← h23_ne, hP2, hP3, sub_self, zero_mul]
      · refine ⟨R0, p, hp_ne, hmin, hmax, hpole0, hpole5, hzero_ex, hP_R0, hM_R0, ?_, ?_⟩
        · rw [Fin.sum_univ_four] at hsumP0
          have hp0 : (R0.qP 0).coeff (-n) = -p := by
            dsimp [p]; linear_combination (4 : κ)⁻¹ * hsumP0 - (2 : κ)⁻¹ * hP10_R0 -
              (4 : κ)⁻¹ * hP2 - (4 : κ)⁻¹ * hP3
          have hp1 : (R0.qP 1).coeff (-n) = p := by
            dsimp [p] at hp0 ⊢; linear_combination hP10_R0 + hp0
          exact ⟨hp0, hp1, hP2.trans hp0, hP3.trans hp1⟩
        · rw [Fin.sum_univ_four] at hsumM0
          have hm0 : (R0.qM 0).coeff (-n) = -p := by
            dsimp [p]; linear_combination (4 : κ)⁻¹ * hsumM0 - (2 : κ)⁻¹ * hM10_R0 -
              (4 : κ)⁻¹ * hM2 - (4 : κ)⁻¹ * hM3
          have hm1 : (R0.qM 1).coeff (-n) = p := by
            dsimp [p] at hm0 ⊢; linear_combination hM10_R0 + hm0
          exact ⟨hm0, hm1, hM2.trans hm1, hM3.trans hm0⟩
    · rcases hbody3 with ⟨hP3, hM3⟩ | ⟨hP3, _⟩
      · let σ23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
        let R1 := R0.perm σ23
        have hs0 : σ23 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs1 : σ23 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        have hs2 : σ23 2 = 3 := Equiv.swap_apply_left 2 3
        have hs3 : σ23 3 = 2 := Equiv.swap_apply_right 2 3
        have hmin1 : ∀ a b : Fin 4, a ≠ b → -n ≤ (R1.dM a b).order :=
          fun a b hab => hmin (σ23 a) (σ23 b) (σ23.injective.ne hab)
        have hmax1 : ∀ a b : Fin 4, a ≠ b → (R1.dM a b).order ≤ s :=
          fun a b hab => hmax (σ23 a) (σ23 b) (σ23.injective.ne hab)
        have hp5_1 : (R1.dM 2 3).order = -n := by
          change (C.dM (σ23 2) (σ23 3)).order = -n
          rw [hs2, hs3, C.hd_comm 3 2]; exact hpole5
        have hzero1 : ∃ e : Fin 6, (R1.dM (sqDistPair e).1 (sqDistPair e).2).order = s := by
          obtain ⟨e0, he0⟩ := hzero_ex
          let a := σ23.symm (sqDistPair e0).1
          let b := σ23.symm (sqDistPair e0).2
          have hab : a ≠ b := σ23.symm.injective.ne (sqDistPair_fst_ne_snd e0)
          refine ⟨edgeOfPair a b, ?_⟩
          change (R0.dM (σ23 (sqDistPair (edgeOfPair a b)).1)
            (σ23 (sqDistPair (edgeOfPair a b)).2)).order = s
          rw [← R0.dM_sqDistPair_edgeOfPair
                (σ23.injective.ne (sqDistPair_fst_ne_snd (edgeOfPair a b)))]
          have hinv : edgeOfPair (σ23 (sqDistPair (edgeOfPair a b)).1)
              (σ23 (sqDistPair (edgeOfPair a b)).2) = e0 := by
            have h1 := permEdgeMask_left_inv σ23.symm e0
            simpa [a, b] using h1
          rw [hinv]; exact he0
        have hp0_1 : (R1.dM 0 1).order = -n := by
          change (C.dM (σ23 0) (σ23 1)).order = -n
          rw [hs0, hs1]; exact hpole0
        refine ⟨R1, p, hp_ne, hmin1, hmax1, hp0_1, hp5_1, hzero1,
          fun k => hP_R0 (σ23 k), fun k => hM_R0 (σ23 k), ?_, ?_⟩
        · rw [Fin.sum_univ_four] at hsumP0
          have hp0 : (R0.qP 0).coeff (-n) = -p := by
            dsimp [p]; linear_combination (4 : κ)⁻¹ * hsumP0 - (2 : κ)⁻¹ * hP10_R0 -
              (4 : κ)⁻¹ * hP2 - (4 : κ)⁻¹ * hP3
          have hp1 : (R0.qP 1).coeff (-n) = p := by
            dsimp [p] at hp0 ⊢; linear_combination hP10_R0 + hp0
          change (R0.qP (σ23 0)).coeff (-n) = -p ∧ (R0.qP (σ23 1)).coeff (-n) = p ∧
            (R0.qP (σ23 2)).coeff (-n) = -p ∧ (R0.qP (σ23 3)).coeff (-n) = p
          rw [hs0, hs1, hs2, hs3]
          exact ⟨hp0, hp1, hP3.trans hp0, hP2.trans hp1⟩
        · rw [Fin.sum_univ_four] at hsumM0
          have hm0 : (R0.qM 0).coeff (-n) = -p := by
            dsimp [p]; linear_combination (4 : κ)⁻¹ * hsumM0 - (2 : κ)⁻¹ * hM10_R0 -
              (4 : κ)⁻¹ * hM2 - (4 : κ)⁻¹ * hM3
          have hm1 : (R0.qM 1).coeff (-n) = p := by
            dsimp [p] at hm0 ⊢; linear_combination hM10_R0 + hm0
          change (R0.qM (σ23 0)).coeff (-n) = -p ∧ (R0.qM (σ23 1)).coeff (-n) = p ∧
            (R0.qM (σ23 2)).coeff (-n) = p ∧ (R0.qM (σ23 3)).coeff (-n) = -p
          rw [hs0, hs1, hs2, hs3]
          exact ⟨hm0, hm1, hM3.trans hm1, hM2.trans hm0⟩
      · exfalso; apply hZ23_ne; rw [← h23_ne, hP2, hP3, sub_self, zero_mul]
  obtain ⟨R, p, hp, _, hmaxR, hp0R, hp5R, ⟨e_z, he_z⟩, hPR, hMR, hP_vec, hM_vec⟩ := hex_R
  rcases hP_vec with ⟨hP0, hP1, hP2, hP3⟩
  rcases hM_vec with ⟨hM0, hM1, hM2, hM3⟩
  have h2p : (2 : κ) * p ≠ 0 := mul_ne_zero (by norm_num) hp
  have hu01 : R.uLeadZero s 0 1 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne; omega
  have hu23 : R.uLeadZero s 2 3 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne; omega
  have hu_sum : R.uLeadZero s 0 2 + R.uLeadZero s 0 3 + R.uLeadZero s 1 2 +
      R.uLeadZero s 1 3 = 0 := by
    have h := R.sum_uLeadZero_eq_zero hs; rw [hu01, hu23] at h; linear_combination h
  have hu_ex : R.uLeadZero s 0 2 ≠ 0 ∨ R.uLeadZero s 0 3 ≠ 0 ∨
      R.uLeadZero s 1 2 ≠ 0 ∨ R.uLeadZero s 1 3 ≠ 0 := by
    have hne_z : R.uLeadZero s (sqDistPair e_z).1 (sqDistPair e_z).2 ≠ 0 :=
      (R.uLeadZero_ne_zero_iff hmaxR (sqDistPair_fst_ne_snd e_z)).mpr he_z
    fin_cases e_z <;> dsimp [sqDistPair, Matrix.cons_val] at hne_z
    · exact absurd hu01 hne_z
    · exact Or.inl hne_z
    · exact Or.inr (Or.inl hne_z)
    · exact Or.inr (Or.inr (Or.inl hne_z))
    · exact Or.inr (Or.inr (Or.inr hne_z))
    · exact absurd hu23 hne_z
  have hFP0 : (∑ j : Fin 4, (R.uLeadZero s 0 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 0).coeff (-n))) =
      (R.uLeadZero s 0 3) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, hu01, hP0, hP1, hP2, hP3]; ring
  have hFP1 : (∑ j : Fin 4, (R.uLeadZero s 1 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 1).coeff (-n))) =
      -(R.uLeadZero s 1 2) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 1 0, hu01, hP0, hP1, hP2, hP3]; ring
  have hFP2 : (∑ j : Fin 4, (R.uLeadZero s 2 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 2).coeff (-n))) =
      (R.uLeadZero s 1 2) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 1, hu23, hP0, hP1, hP2, hP3]; ring
  have hFP3 : (∑ j : Fin 4, (R.uLeadZero s 3 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 3).coeff (-n))) =
      -(R.uLeadZero s 0 3) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 3 0, R.uLeadZero_comm s 3 2, hu23,
        hP0, hP1, hP2, hP3]; ring
  have hFM0 : (∑ j : Fin 4, (R.uLeadZero s 0 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 0).coeff (-n))) =
      (R.uLeadZero s 0 2) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, hu01, hM0, hM1, hM2, hM3]; ring
  have hFM1 : (∑ j : Fin 4, (R.uLeadZero s 1 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 1).coeff (-n))) =
      -(R.uLeadZero s 1 3) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 1 0, hu01, hM0, hM1, hM2, hM3]; ring
  have hFM2 : (∑ j : Fin 4, (R.uLeadZero s 2 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 2).coeff (-n))) =
      -(R.uLeadZero s 0 2) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 0, hu23, hM0, hM1, hM2, hM3]; ring
  have hFM3 : (∑ j : Fin 4, (R.uLeadZero s 3 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 3).coeff (-n))) =
      (R.uLeadZero s 1 3) ^ 3 * (2 * p) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 3 1, R.uLeadZero_comm s 3 2, hu23,
        hM0, hM1, hM2, hM3]; ring
  have hforce_nz : ∃ i : Fin 4,
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP i).coeff (-n))) ≠ 0 ∨
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM i).coeff (-n))) ≠ 0 := by
    rcases hu_ex with h | h | h | h
    · exact ⟨0, Or.inr (by rw [hFM0]; exact mul_ne_zero (pow_ne_zero 3 h) h2p)⟩
    · exact ⟨0, Or.inl (by rw [hFP0]; exact mul_ne_zero (pow_ne_zero 3 h) h2p)⟩
    · exact ⟨2, Or.inl (by rw [hFP2]; exact mul_ne_zero (pow_ne_zero 3 h) h2p)⟩
    · exact ⟨3, Or.inr (by rw [hFM3]; exact mul_ne_zero (pow_ne_zero 3 h) h2p)⟩
  have hα : ((-1 : ℤ) : WithTop ℤ) ≤ (R.i_ω * R.τ_inv⁻¹).orderTop := by
    by_cases hω0 : R.i_ω = 0
    · rw [hω0, zero_mul]; simp
    · have hge_k1 : R.τ_inv.order - 1 ≤ R.i_ω.order := by
        by_contra hlt
        push Not at hlt
        have hlt_neg : (-R.i_ω).order < R.τ_inv.order - 1 := by rwa [HahnSeries.order_neg]
        have hqP_ord : ∀ i : Fin 4, R.qP i ≠ 0 ∧ (R.qP i).order = -n := by
          intro i
          refine order_eq_iff_orderTop_and_coeff.mpr ⟨hPR i, ?_⟩
          fin_cases i <;> dsimp only <;> simp [hP0, hP1, hP2, hP3, hp]
        have hqM_ord : ∀ i : Fin 4, R.qM i ≠ 0 ∧ (R.qM i).order = -n := by
          intro i
          refine order_eq_iff_orderTop_and_coeff.mpr ⟨hMR i, ?_⟩
          fin_cases i <;> dsimp only <;> simp [hM0, hM1, hM2, hM3, hp]
        have h2a_ge : -n - 3 * s ≤ -n + 2 * R.i_ω.order := by
          obtain ⟨hne_g, hord, _⟩ := order_covDeriv_sq_of_lt R.hτ_ne hω0 (hqP_ord 0).1 hlt
          obtain ⟨hFP_ge, _, _, _⟩ :=
            R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 0
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne_g, hord, (hqP_ord 0).2,
              WithTop.coe_le_coe] at hFP_ge
          exact hFP_ge
        have h2a_le : -n + 2 * R.i_ω.order ≤ -n - 3 * s := by
          by_contra hgt
          push Not at hgt
          obtain ⟨i0, hi0⟩ := hforce_nz
          obtain ⟨_, hFP_c, _, hFM_c⟩ :=
            R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR i0
          have hP_gt := orderTop_covDeriv_sq_of_lt R.hτ_ne hω0 hlt (hPR i0)
          have hM_gt := orderTop_covDeriv_sq_of_lt R.hτ_ne (neg_ne_zero.mpr hω0) hlt_neg (hMR i0)
          rw [HahnSeries.order_neg] at hM_gt
          rcases hi0 with h1 | h2
          · exact h1 (hFP_c.symm.trans (HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hgt) hP_gt)))
          · exact h2 (hFM_c.symm.trans (HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hgt) hM_gt)))
        have h2a_eq : 2 * R.i_ω.order = -3 * s := by omega
        have hu03_nz : R.uLeadZero s 0 3 ≠ 0 := by
          obtain ⟨_, _, hc⟩ := order_covDeriv_sq_of_lt R.hτ_ne hω0 (hqP_ord 0).1 hlt
          rw [(hqP_ord 0).2, show -n + 2 * R.i_ω.order = -n - 3 * s by omega,
              (R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 0).2.1, hFP0] at hc
          intro h0; rw [h0] at hc; simp [hP0] at hc
          exact hc.elim hω0 hp
        have hu12_nz : R.uLeadZero s 1 2 ≠ 0 := by
          obtain ⟨_, _, hc⟩ := order_covDeriv_sq_of_lt R.hτ_ne hω0 (hqP_ord 1).1 hlt
          rw [(hqP_ord 1).2, show -n + 2 * R.i_ω.order = -n - 3 * s by omega,
              (R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 1).2.1, hFP1] at hc
          intro h0; rw [h0] at hc; simp [hP1] at hc
          exact hc.elim hω0 hp
        have hu02_nz : R.uLeadZero s 0 2 ≠ 0 := by
          obtain ⟨_, _, hc⟩ :=
            order_covDeriv_sq_of_lt R.hτ_ne (neg_ne_zero.mpr hω0) (hqM_ord 0).1 hlt_neg
          rw [(hqM_ord 0).2, HahnSeries.order_neg, show -n + 2 * R.i_ω.order = -n - 3 * s by omega,
              (R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 0).2.2.2, hFM0] at hc
          intro h0; rw [h0] at hc; simp [hM0] at hc
          exact hc.elim hω0 hp
        have hu13_nz : R.uLeadZero s 1 3 ≠ 0 := by
          obtain ⟨_, _, hc⟩ :=
            order_covDeriv_sq_of_lt R.hτ_ne (neg_ne_zero.mpr hω0) (hqM_ord 1).1 hlt_neg
          rw [(hqM_ord 1).2, HahnSeries.order_neg, show -n + 2 * R.i_ω.order = -n - 3 * s by omega,
              (R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 1).2.2.2, hFM1] at hc
          intro h0; rw [h0] at hc; simp [hM1] at hc
          exact hc.elim hω0 hp
        have hAz_ge := R.az_orderTop_of_compl_two_poles_four_zeros hn hs hp hPR hMR
          ⟨hP0, hP1, hP2, hP3⟩ ⟨hM0, hM1, hM2, hM3⟩
          ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu02_nz)
          ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu03_nz)
          ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu12_nz)
          ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu13_nz)
        have hτ_ord : ((R.τ_inv.order : ℤ) : WithTop ℤ) ≤ R.τ_inv.orderTop := by
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero R.hτ_ne]
        have hterm1 : ((R.i_ω.order + 1 : ℤ) : WithTop ℤ) ≤ (R.τ_inv * R.Az).orderTop :=
          le_trans (WithTop.coe_le_coe.mpr (by omega)) (orderTop_mul_ge hτ_ord hAz_ge)
        have hterm2 : ((R.i_ω.order + 1 : ℤ) : WithTop ℤ) ≤
            (2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ))).orderTop := by
          have h2_nn : ((0 : ℤ) : WithTop ℤ) ≤ ((2 : LaurentSeries κ)).orderTop := by
            have h2e : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
              (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
            rw [h2e]; exact orderTop_C_nonneg _
          have h0_nn : ((0 : ℤ) : WithTop ℤ) ≤
              (2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ))).orderTop := by
            have h1 := orderTop_mul_ge (orderTop_mul_ge h2_nn R.hi_ord)
              (orderTop_C_nonneg (algebraMap ℂ κ (R.L0 : ℂ)))
            rwa [zero_add, zero_add] at h1
          exact le_trans (WithTop.coe_le_coe.mpr (by omega)) h0_nn
        have h2ω_ge : ((R.i_ω.order + 1 : ℤ) : WithTop ℤ) ≤ (2 * R.i_ω).orderTop := by
          rw [R.ang_rel]; exact orderTop_add_ge hterm1 hterm2
        have h2ω_c0 : (2 * R.i_ω).coeff R.i_ω.order = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h2ω_ge)
        have h2e : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
          (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
        rw [h2e, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul] at h2ω_c0
        exact HahnSeries.coeff_order_eq_zero.not.mpr hω0
          ((mul_eq_zero.mp h2ω_c0).resolve_left (by norm_num))
      obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
      have hprod_ne : R.i_ω * R.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero R.hτ_ne)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hprod_ne,
          HahnSeries.order_mul hω0 (inv_ne_zero R.hτ_ne), hinv_ord, WithTop.coe_le_coe]
      omega
  obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
    ⟨1, by rw [hP1]; exact hp⟩ ⟨1, by rw [hM1]; exact hp⟩ hα
  obtain ⟨hk_eq, hnot_both, hbalP, hbalM⟩ := hbal hforce_nz
  let k := R.τ_inv.order
  let T_inv := R.τ_inv.coeff k
  let c_α := (R.i_ω * R.τ_inv⁻¹).coeff (-1)
  let μ_P := T_inv ^ 2 * (((-n : ℤ) : κ) + c_α) * (((-n + k - 1 : ℤ) : κ) + c_α)
  let μ_M := T_inv ^ 2 * (((-n : ℤ) : κ) - c_α) * (((-n + k - 1 : ℤ) : κ) - c_α)
  have hP0_eq : μ_P * (R.qP 0).coeff (-n) = _ := hbalP 0; rw [hFP0, hP0] at hP0_eq
  have hP1_eq : μ_P * (R.qP 1).coeff (-n) = _ := hbalP 1; rw [hFP1, hP1] at hP1_eq
  have hM0_eq : μ_M * (R.qM 0).coeff (-n) = _ := hbalM 0; rw [hFM0, hM0] at hM0_eq
  have hM1_eq : μ_M * (R.qM 1).coeff (-n) = _ := hbalM 1; rw [hFM1, hM1] at hM1_eq
  have hu03_cube : (R.uLeadZero s 0 3) ^ 3 = -(2 : κ)⁻¹ * μ_P := by
    apply mul_right_cancel₀ h2p
    calc (R.uLeadZero s 0 3) ^ 3 * (2 * p) = μ_P * (-p) := hP0_eq.symm
      _ = -(2 : κ)⁻¹ * μ_P * (2 * p) := by
        have h2 : (2 : κ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination μ_P * p * h2
  have hu12_cube : (R.uLeadZero s 1 2) ^ 3 = -(2 : κ)⁻¹ * μ_P := by
    apply mul_right_cancel₀ h2p
    calc (R.uLeadZero s 1 2) ^ 3 * (2 * p) = -(μ_P * p) := by linear_combination hP1_eq
      _ = -(2 : κ)⁻¹ * μ_P * (2 * p) := by
        have h2 : (2 : κ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination μ_P * p * h2
  have hu02_cube : (R.uLeadZero s 0 2) ^ 3 = -(2 : κ)⁻¹ * μ_M := by
    apply mul_right_cancel₀ h2p
    calc (R.uLeadZero s 0 2) ^ 3 * (2 * p) = μ_M * (-p) := hM0_eq.symm
      _ = -(2 : κ)⁻¹ * μ_M * (2 * p) := by
        have h2 : (2 : κ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination μ_M * p * h2
  have hu13_cube : (R.uLeadZero s 1 3) ^ 3 = -(2 : κ)⁻¹ * μ_M := by
    apply mul_right_cancel₀ h2p
    calc (R.uLeadZero s 1 3) ^ 3 * (2 * p) = -(μ_M * p) := by linear_combination hM1_eq
      _ = -(2 : κ)⁻¹ * μ_M * (2 * p) := by
        have h2 : (2 : κ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
        linear_combination μ_M * p * h2
  by_cases hμP0 : μ_P = 0
  · have hμM_ne : μ_M ≠ 0 := fun hμM0 => hnot_both ⟨hμP0, hμM0⟩
    have hu03_0 : R.uLeadZero s 0 3 = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hu03_cube, hμP0, mul_zero])
    have hu12_0 : R.uLeadZero s 1 2 = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hu12_cube, hμP0, mul_zero])
    rw [hu03_0, hu12_0] at hu_sum
    have hneg : R.uLeadZero s 1 3 = -R.uLeadZero s 0 2 := by linear_combination hu_sum
    have h2c : (2 : κ) * (R.uLeadZero s 0 2) ^ 3 = 0 := by
      have hc_eq : (R.uLeadZero s 0 2) ^ 3 = (R.uLeadZero s 1 3) ^ 3 :=
        hu02_cube.trans hu13_cube.symm
      rw [hneg] at hc_eq; linear_combination hc_eq
    have hc_ne : (R.uLeadZero s 0 2) ^ 3 ≠ 0 := by
      rw [hu02_cube]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) hμM_ne
    exact mul_ne_zero (by norm_num : (2 : κ) ≠ 0) hc_ne h2c
  · by_cases hμM0 : μ_M = 0
    · have hu02_0 : R.uLeadZero s 0 2 = 0 :=
        eq_zero_of_pow_eq_zero (by rw [hu02_cube, hμM0, mul_zero])
      have hu13_0 : R.uLeadZero s 1 3 = 0 :=
        eq_zero_of_pow_eq_zero (by rw [hu13_cube, hμM0, mul_zero])
      rw [hu02_0, hu13_0] at hu_sum
      have hneg : R.uLeadZero s 1 2 = -R.uLeadZero s 0 3 := by linear_combination hu_sum
      have h2c : (2 : κ) * (R.uLeadZero s 0 3) ^ 3 = 0 := by
        have hc_eq : (R.uLeadZero s 0 3) ^ 3 = (R.uLeadZero s 1 2) ^ 3 :=
          hu03_cube.trans hu12_cube.symm
        rw [hneg] at hc_eq; linear_combination hc_eq
      have hc_ne : (R.uLeadZero s 0 3) ^ 3 ≠ 0 := by
        rw [hu03_cube]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) hμP0
      exact mul_ne_zero (by norm_num : (2 : κ) ≠ 0) hc_ne h2c
    · have hcP : -(2 : κ)⁻¹ * μ_P ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) hμP0
      have hcM : -(2 : κ)⁻¹ * μ_M ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by norm_num))) hμM0
      have hu03_nz : R.uLeadZero s 0 3 ≠ 0 := fun h => hcP (by rw [← hu03_cube, h]; ring)
      have hu12_nz : R.uLeadZero s 1 2 ≠ 0 := fun h => hcP (by rw [← hu12_cube, h]; ring)
      have hu02_nz : R.uLeadZero s 0 2 ≠ 0 := fun h => hcM (by rw [← hu02_cube, h]; ring)
      have hu13_nz : R.uLeadZero s 1 3 ≠ 0 := fun h => hcM (by rw [← hu13_cube, h]; ring)
      have hAz_ge := R.az_orderTop_of_compl_two_poles_four_zeros hn hs hp hPR hMR
        ⟨hP0, hP1, hP2, hP3⟩ ⟨hM0, hM1, hM2, hM3⟩
        ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu02_nz)
        ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu03_nz)
        ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu12_nz)
        ((R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu13_nz)
      have hα_eq : R.i_ω * R.τ_inv⁻¹ =
          HahnSeries.C ((2 : κ)⁻¹) * R.Az +
            R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ)) * R.τ_inv⁻¹ := by
        have hc2 : HahnSeries.C ((2 : κ)⁻¹) * (2 : LaurentSeries κ) = 1 := by
          have h2 : (2 : LaurentSeries κ) = HahnSeries.C (2 : κ) :=
            (map_ofNat (HahnSeries.C : κ →+* LaurentSeries κ) 2).symm
          rw [h2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : κ) ≠ 0), map_one]
        apply mul_left_cancel₀ (by norm_num : (2 : LaurentSeries κ) ≠ 0)
        apply mul_right_cancel₀ R.hτ_ne
        have hτi : R.τ_inv⁻¹ * R.τ_inv = 1 := inv_mul_cancel₀ R.hτ_ne
        linear_combination (2 * R.i_ω - 2 * R.i_sign * HahnSeries.C (algebraMap ℂ κ (R.L0 : ℂ))) * hτi +
          R.ang_rel - (R.Az * R.τ_inv) * hc2
      obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
      have hinv_ge : ((-k : ℤ) : WithTop ℤ) ≤ (R.τ_inv⁻¹).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero R.hτ_ne), hinv_ord]
      have hα_ge0 : ((0 : ℤ) : WithTop ℤ) ≤ (R.i_ω * R.τ_inv⁻¹).orderTop := by
        rw [hα_eq]
        refine orderTop_add_ge ?_ ?_
        · refine le_trans (WithTop.coe_le_coe.mpr (by omega : 0 ≤ 0 + (2 * s - 1)))
            (orderTop_mul_ge (orderTop_C_nonneg _) hAz_ge)
        · refine le_trans
            (WithTop.coe_le_coe.mpr (by dsimp [k] at hk_eq ⊢; omega : 0 ≤ (0 + 0) + -k))
            (orderTop_mul_ge (orderTop_mul_ge R.hi_ord (orderTop_C_nonneg _)) hinv_ge)
      have hcα0 : c_α = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega : (-1 : ℤ) < 0)) hα_ge0)
      have hμ_eq : μ_M = μ_P := by dsimp [μ_P, μ_M]; rw [hcα0]; ring
      rw [hμ_eq] at hu02_cube hu13_cube
      exact no_sol_four_equal_cubes_sum_zero hcP hu02_cube hu03_cube hu12_cube hu13_cube hu_sum

/-- Exclude adjacent 2 maximal poles (`{0, 1}`, i.e. `(0,1)` and `(0,2)` have order `-n`,
while `(0,3), (1,2), (1,3), (2,3)` have order `> -n`) with any zero of max order `s ≥ 1`. -/
theorem exclude_two_max_poles_adj
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hpole0 : (C.dM 0 1).order = -n) (hpole1 : (C.dM 0 2).order = -n)
    (hnon2 : -n < (C.dM 0 3).order) (hnon3 : -n < (C.dM 1 2).order)
    (hnon4 : -n < (C.dM 1 3).order) (hnon5 : -n < (C.dM 2 3).order)
    (hzero_card : 2 ≤ (Finset.univ.filter
      fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s).card) : False := by
  have hne01 : (0 : Fin 4) ≠ 1 := by decide
  let R0 := C.reorient hne01
  obtain ⟨hP_R0, hM_R0⟩ := C.reorient_orderTop_ge_neg_maxPole hne01 hn hmin hpole0
  obtain ⟨_, _, _, hPM0, _, _⟩ := R0.leading_pole_invariants hn hP_R0 hM_R0
  dsimp only at hPM0
  have hz12 : ((R0.qP 2).coeff (-n) - (R0.qP 1).coeff (-n)) *
      ((R0.qM 2).coeff (-n) - (R0.qM 1).coeff (-n)) = 0 := by
    rw [hPM0 1 2]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul]
    change ((-2 * n : ℤ) : WithTop ℤ) < (C.dM 1 2).orderTop + (C.dM 1 2).orderTop
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero (by decide)), ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  let R : CovariantCircularArc κ :=
    if (R0.qM 2).coeff (-n) - (R0.qM 1).coeff (-n) = 0 then R0 else R0.conjSwap
  have hR_dM : R.dM = C.dM := by dsimp [R]; split_ifs <;> rfl
  have hPR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qP k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hP_R0 k
    · exact hM_R0 k
  have hMR : ∀ k : Fin 4, ((-n : ℤ) : WithTop ℤ) ≤ (R.qM k).orderTop := by
    intro k
    dsimp only [R]
    split_ifs
    · exact hM_R0 k
    · exact hP_R0 k
  have hM21_eq : (R.qM 2).coeff (-n) = (R.qM 1).coeff (-n) := by
    dsimp [R]
    split_ifs with h
    · exact sub_eq_zero.mp h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hz12).resolve_right h)
  have hd : (R.qP 1).coeff (-n) - (R.qP 0).coeff (-n) = (C.dM 0 1).coeff (-n) ∧
      (R.qM 1).coeff (-n) - (R.qM 0).coeff (-n) = (C.dM 0 1).coeff (-n) := by
    have h1 : (R0.qP 1).coeff (-n) - (R0.qP 0).coeff (-n) = (C.dM 0 1).coeff (-n) := by
      rw [← HahnSeries.coeff_sub, C.reorient_qP_sub hne01]
    have h2 : (R0.qM 1).coeff (-n) - (R0.qM 0).coeff (-n) = (C.dM 0 1).coeff (-n) := by
      rw [← HahnSeries.coeff_sub, C.reorient_qM_sub hne01]
    dsimp [R]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  let d : κ := (C.dM 0 1).coeff (-n)
  have hd_ne : d ≠ 0 := by
    dsimp [d]; rw [← hpole0]; exact HahnSeries.coeff_order_eq_zero.not.mpr (C.dM_ne_zero hne01)
  obtain ⟨hsumP, hsumM, _, hPM, hZ_sum, _⟩ := R.leading_pole_invariants hn hPR hMR
  dsimp only at hsumP hsumM hPM hZ_sum
  have hZ0 : ∀ {a b : Fin 4} (hab : a ≠ b), -n < (C.dM a b).order →
      ((R.dM a b) ^ 2).coeff (-2 * n) = 0 := by
    intro a b hab hgt
    rw [hR_dM]
    refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
    rw [sq, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero (C.dM_ne_zero hab),
        ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  have hZ0_plus_Z1 : ((R.dM 0 1) ^ 2).coeff (-2 * n) + ((R.dM 0 2) ^ 2).coeff (-2 * n) = 0 := by
    rw [Fin.sum_univ_six] at hZ_sum
    dsimp [sqDistPair, Matrix.cons_val] at hZ_sum
    rw [hZ0 (by decide) hnon2, hZ0 (by decide) hnon3, hZ0 (by decide) hnon4,
        hZ0 (by decide) hnon5] at hZ_sum
    linear_combination hZ_sum
  have hP20_eq : (R.qP 2).coeff (-n) - (R.qP 0).coeff (-n) = -d := by
    have h1 := hPM 0 1; rw [hd.1, hd.2] at h1
    have h2 := hPM 0 2; rw [hM21_eq, hd.2] at h2
    apply mul_right_cancel₀ hd_ne
    dsimp [d] at h1 h2 ⊢
    linear_combination h2 + h1 + hZ0_plus_Z1
  have hM31_eq : (R.qM 3).coeff (-n) = (R.qM 1).coeff (-n) := by
    by_contra hne_m
    have hsm : (R.qM 3).coeff (-n) - (R.qM 1).coeff (-n) ≠ 0 := sub_ne_zero.mpr hne_m
    have hP31 : (R.qP 3).coeff (-n) = (R.qP 1).coeff (-n) :=
      sub_eq_zero.mp ((mul_eq_zero.mp ((hPM 1 3).trans (hZ0 (by decide) hnon4))).resolve_right hsm)
    have hP32 : (R.qP 3).coeff (-n) = (R.qP 2).coeff (-n) := by
      have hz23 := (hPM 2 3).trans (hZ0 (by decide) hnon5)
      rw [hM21_eq] at hz23
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz23).resolve_right hsm)
    have h2d : (2 : κ) * d = 0 := by
      dsimp [d] at hP20_eq ⊢; linear_combination -hd.1 + hP20_eq + (hP31.symm.trans hP32)
    exact mul_ne_zero (by norm_num) hd_ne h2d
  have hP30_eq : (R.qP 3).coeff (-n) = (R.qP 0).coeff (-n) := by
    have hz03 := (hPM 0 3).trans (hZ0 (by decide) hnon2)
    rw [hM31_eq, hd.2] at hz03
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz03).resolve_right hd_ne)
  rw [Fin.sum_univ_four] at hsumP hsumM
  have hP0 : (R.qP 0).coeff (-n) = 0 := by
    linear_combination (4 : κ)⁻¹ * (hsumP - hd.1 - hP20_eq - hP30_eq)
  have hP1 : (R.qP 1).coeff (-n) = d := by dsimp [d]; linear_combination hd.1 + hP0
  have hP2 : (R.qP 2).coeff (-n) = -d := by linear_combination hP20_eq + hP0
  have hP3 : (R.qP 3).coeff (-n) = 0 := hP30_eq.trans hP0
  let w : κ := (4 : κ)⁻¹ * d
  have hw_ne : w ≠ 0 := mul_ne_zero (inv_ne_zero (by norm_num)) hd_ne
  have hM1 : (R.qM 1).coeff (-n) = w := by
    dsimp [w, d]; linear_combination (4 : κ)⁻¹ * (hsumM + hd.2 - hM21_eq - hM31_eq)
  have hM0 : (R.qM 0).coeff (-n) = -3 * w := by
    dsimp [w, d] at hM1 ⊢; linear_combination hM1 - hd.2
  have hM2 : (R.qM 2).coeff (-n) = w := hM21_eq.trans hM1
  have hM3 : (R.qM 3).coeff (-n) = w := hM31_eq.trans hM1
  have hmaxR : ∀ a b : Fin 4, a ≠ b → (R.dM a b).order ≤ s := by
    rw [hR_dM]; exact hmax
  have hu01 : R.uLeadZero s 0 1 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu02 : R.uLeadZero s 0 2 = 0 := by
    by_contra hne; have h := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hne
    rw [hR_dM] at h; omega
  have hu_sum : R.uLeadZero s 0 3 + R.uLeadZero s 1 2 + R.uLeadZero s 1 3 +
      R.uLeadZero s 2 3 = 0 := by
    have h := R.sum_uLeadZero_eq_zero hs; rw [hu01, hu02] at h; linear_combination h
  have htwo_nz : ¬(R.uLeadZero s 0 3 = 0 ∧ R.uLeadZero s 1 2 = 0 ∧ R.uLeadZero s 1 3 = 0) := by
    rintro ⟨h03, h12, h13⟩
    have h23 : R.uLeadZero s 2 3 = 0 := by rw [h03, h12, h13] at hu_sum; linear_combination hu_sum
    have hempty : (Finset.univ.filter
        fun e : Fin 6 => (C.dM (sqDistPair e).1 (sqDistPair e).2).order = s) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro he
      have hne_u : R.uLeadZero s (sqDistPair e).1 (sqDistPair e).2 ≠ 0 :=
        (R.uLeadZero_ne_zero_iff hmaxR (sqDistPair_fst_ne_snd e)).mpr (by rwa [hR_dM])
      fin_cases e <;> dsimp [sqDistPair, Matrix.cons_val] at hne_u
      · exact hne_u hu01
      · exact hne_u hu02
      · exact hne_u h03
      · exact hne_u h12
      · exact hne_u h13
      · exact hne_u h23
    rw [hempty, Finset.card_empty] at hzero_card
    omega
  have hFM1 : (∑ j : Fin 4, (R.uLeadZero s 1 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 1).coeff (-n))) =
      0 := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 1 0, hu01, hM0, hM1, hM2, hM3]; ring
  have hFM0 : (∑ j : Fin 4, (R.uLeadZero s 0 j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM 0).coeff (-n))) =
      (R.uLeadZero s 0 3) ^ 3 * (4 * w) := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, hu01, hu02, hM0, hM1, hM2, hM3]; ring
  have hFP1 : (∑ j : Fin 4, (R.uLeadZero s 1 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 1).coeff (-n))) =
      -(2 * (R.uLeadZero s 1 2) ^ 3 + (R.uLeadZero s 1 3) ^ 3) * d := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 1 0, hu01, hP0, hP1, hP2, hP3]; ring
  have hFP2 : (∑ j : Fin 4, (R.uLeadZero s 2 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 2).coeff (-n))) =
      (2 * (R.uLeadZero s 1 2) ^ 3 + (R.uLeadZero s 2 3) ^ 3) * d := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 2 0, R.uLeadZero_comm s 2 1, hu02,
        hP0, hP1, hP2, hP3]; ring
  have hFP3 : (∑ j : Fin 4, (R.uLeadZero s 3 j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP 3).coeff (-n))) =
      ((R.uLeadZero s 1 3) ^ 3 - (R.uLeadZero s 2 3) ^ 3) * d := by
    rw [Fin.sum_univ_four, R.uLeadZero_diag, R.uLeadZero_comm s 3 0, R.uLeadZero_comm s 3 1,
        R.uLeadZero_comm s 3 2, hP0, hP1, hP2, hP3]; ring
  have hforce_nz : ∃ i : Fin 4,
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qP j).coeff (-n) - (R.qP i).coeff (-n))) ≠ 0 ∨
      (∑ j : Fin 4, (R.uLeadZero s i j) ^ 3 * ((R.qM j).coeff (-n) - (R.qM i).coeff (-n))) ≠ 0 := by
    by_cases hu03 : R.uLeadZero s 0 3 ≠ 0
    · exact ⟨0, Or.inr (by
        rw [hFM0]; exact mul_ne_zero (pow_ne_zero 3 hu03) (mul_ne_zero (by norm_num) hw_ne))⟩
    · push Not at hu03
      by_contra hall0
      push Not at hall0
      have hf1 := (hall0 1).1; rw [hFP1] at hf1
      have hf2 := (hall0 2).1; rw [hFP2] at hf2
      have heq1 : 2 * (R.uLeadZero s 1 2) ^ 3 + (R.uLeadZero s 1 3) ^ 3 = 0 := by
        have h := (mul_eq_zero.mp hf1).resolve_right hd_ne; linear_combination -h
      have heq2 : 2 * (R.uLeadZero s 1 2) ^ 3 + (R.uLeadZero s 2 3) ^ 3 = 0 :=
        (mul_eq_zero.mp hf2).resolve_right hd_ne
      have hu12_nz : R.uLeadZero s 1 2 ≠ 0 := by
        intro h0
        rw [h0] at heq1 heq2
        have h13_0 : R.uLeadZero s 1 3 = 0 :=
          eq_zero_of_pow_eq_zero (show (R.uLeadZero s 1 3) ^ 3 = 0 by linear_combination heq1)
        exact htwo_nz ⟨hu03, h0, h13_0⟩
      let u := R.uLeadZero s 1 3 * (R.uLeadZero s 1 2)⁻¹
      let v := R.uLeadZero s 2 3 * (R.uLeadZero s 1 2)⁻¹
      have hu_c : u ^ 3 + 2 = 0 := by
        dsimp [u]
        rw [mul_pow, inv_pow]
        apply mul_right_cancel₀ (pow_ne_zero 3 hu12_nz)
        rw [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hu12_nz), mul_one]
        linear_combination heq1
      have hv_c : v ^ 3 + 2 = 0 := by
        dsimp [v]
        rw [mul_pow, inv_pow]
        apply mul_right_cancel₀ (pow_ne_zero 3 hu12_nz)
        rw [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hu12_nz), mul_one]
        linear_combination heq2
      have huv_s : u + v + 1 = 0 := by
        dsimp [u, v]
        apply mul_right_cancel₀ hu12_nz
        rw [zero_mul, add_mul, add_mul, one_mul, mul_assoc, mul_assoc,
            inv_mul_cancel₀ hu12_nz, mul_one, mul_one]
        rw [hu03] at hu_sum
        linear_combination hu_sum
      exact no_sol_cube_neg_two_sum_neg_one hu_c hv_c huv_s
  have hα : ((-1 : ℤ) : WithTop ℤ) ≤ (R.i_ω * R.τ_inv⁻¹).orderTop := by
    by_cases hω0 : R.i_ω = 0
    · rw [hω0, zero_mul]; simp
    · have hge_k1 : R.τ_inv.order - 1 ≤ R.i_ω.order := by
        by_contra hlt
        push Not at hlt
        have hlt_neg : (-R.i_ω).order < R.τ_inv.order - 1 := by rwa [HahnSeries.order_neg]
        obtain ⟨hqM1_ne, hqM1_ord⟩ :=
          order_eq_iff_orderTop_and_coeff.mpr ⟨hMR 1, by rw [hM1]; exact hw_ne⟩
        obtain ⟨hg_ne, hg_ord, _⟩ :=
          order_covDeriv_sq_of_lt R.hτ_ne (neg_ne_zero.mpr hω0) hqM1_ne hlt_neg
        obtain ⟨_, _, hFM1_ge, hFM1_c⟩ :=
          R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR 1
        have hFM1_gt := succ_le_orderTop_of_coeff_eq_zero hFM1_ge (hFM1_c.trans hFM1)
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hg_ne, hg_ord, hqM1_ord,
            HahnSeries.order_neg, WithTop.coe_le_coe] at hFM1_gt
        obtain ⟨i0, hi0⟩ := hforce_nz
        obtain ⟨_, hFP_c, _, hFM_c⟩ :=
          R.accel_orderTop_and_coeff_neg_n_sub_three_s hmaxR hPR hMR i0
        have hP_gt := orderTop_covDeriv_sq_of_lt R.hτ_ne hω0 hlt (hPR i0)
        have hM_gt := orderTop_covDeriv_sq_of_lt R.hτ_ne (neg_ne_zero.mpr hω0) hlt_neg (hMR i0)
        rw [HahnSeries.order_neg] at hM_gt
        rcases hi0 with h1 | h2
        · exact h1 (hFP_c.symm.trans (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hP_gt)))
        · exact h2 (hFM_c.symm.trans (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hM_gt)))
      obtain ⟨hinv_ord, _⟩ := order_inv_laurent R.hτ_ne
      have hprod_ne : R.i_ω * R.τ_inv⁻¹ ≠ 0 := mul_ne_zero hω0 (inv_ne_zero R.hτ_ne)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hprod_ne,
          HahnSeries.order_mul hω0 (inv_ne_zero R.hτ_ne), hinv_ord, WithTop.coe_le_coe]
      omega
  obtain ⟨_, _, hbal⟩ := R.regime2_leading_force_balance hn hs hmaxR hPR hMR
    ⟨1, by rw [hP1]; exact hd_ne⟩ ⟨1, by rw [hM1]; exact hw_ne⟩ hα
  obtain ⟨_, _, hbalP, hbalM⟩ := hbal hforce_nz
  have hM1_eq := hbalM 1; rw [hFM1, hM1] at hM1_eq
  have hμM0 := (mul_eq_zero.mp hM1_eq).resolve_right hw_ne
  have hM0_eq := hbalM 0; rw [hFM0, hμM0, zero_mul] at hM0_eq
  have hu03_0 : R.uLeadZero s 0 3 = 0 :=
    eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hM0_eq.symm).resolve_right (mul_ne_zero (by norm_num) hw_ne))
  have hP3_eq := hbalP 3; rw [hFP3, hP3, mul_zero] at hP3_eq
  have hu_cube : (R.uLeadZero s 1 3) ^ 3 = (R.uLeadZero s 2 3) ^ 3 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hP3_eq.symm).resolve_right hd_ne)
  have hu13_nz : R.uLeadZero s 1 3 ≠ 0 := by
    intro h0
    have h23_0 : R.uLeadZero s 2 3 = 0 := eq_zero_of_pow_eq_zero (by rw [← hu_cube, h0]; ring)
    rw [hu03_0, h0, h23_0] at hu_sum
    have h12_0 : R.uLeadZero s 1 2 = 0 := by linear_combination hu_sum
    exact htwo_nz ⟨hu03_0, h12_0, h0⟩
  have hu23_nz : R.uLeadZero s 2 3 ≠ 0 := fun h0 =>
    hu13_nz (eq_zero_of_pow_eq_zero (by rw [hu_cube, h0]; ring))
  rw [hu03_0, zero_add] at hu_sum
  by_cases hu12_0 : R.uLeadZero s 1 2 = 0
  · rw [hu12_0, zero_add] at hu_sum
    have hneg : R.uLeadZero s 2 3 = -R.uLeadZero s 1 3 := by linear_combination hu_sum
    rw [hneg] at hu_cube
    have h2c : (2 : κ) * (R.uLeadZero s 1 3) ^ 3 = 0 := by linear_combination hu_cube
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hu13_nz) h2c
  · have ho12 : (R.dM 1 2).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu12_0
    have ho13 : (R.dM 1 3).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu13_nz
    have ho23 : (R.dM 2 3).order = s := (R.uLeadZero_ne_zero_iff hmaxR (by decide)).mp hu23_nz
    have hZ_c : ∀ {a b : Fin 4} (hab : a ≠ b), (R.dM a b).order = s →
        (((2 * s : ℤ) : WithTop ℤ) ≤ ((R.dM a b) ^ 2).orderTop) ∧
          ((R.dM a b) ^ 2).coeff (2 * s) = ((R.uLeadZero s a b)⁻¹) ^ 2 := by
      intro a b hab heq
      have hd_ge : ((s : ℤ) : WithTop ℤ) ≤ (R.dM a b).orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (R.dM_ne_zero hab), heq]
      refine ⟨?_, ?_⟩
      · rw [sq, show (2 * s : ℤ) = s + s by omega]; exact orderTop_mul_ge hd_ge hd_ge
      · rw [sq, show (2 * s : ℤ) = s + s by omega, coeff_mul_at_sum_orderTop hd_ge hd_ge,
            ← R.uLeadZero_inv_eq_dM_coeff hab heq, ← sq]
    have hM12_c : (R.qM 2 - R.qM 1).coeff (2 * s + n) =
        ((R.uLeadZero s 1 2)⁻¹) ^ 2 * (-2 * d)⁻¹ := by
      have hP12 : (R.qP 2 - R.qP 1).coeff (-n) = -2 * d := by
        rw [HahnSeries.coeff_sub, hP2, hP1]; ring
      obtain ⟨hne_p, hord_p⟩ := order_eq_iff_orderTop_and_coeff.mpr
        ⟨orderTop_sub_ge (hPR 2) (hPR 1), by rw [hP12]; exact mul_ne_zero (by norm_num) hd_ne⟩
      have h := (orderTop_and_coeff_of_mul_eq hne_p hord_p (hZ_c (by decide) ho12).1
        (R.hd_sq 1 2).symm).2
      rw [show (2 * s - -n : ℤ) = 2 * s + n by omega, (hZ_c (by decide) ho12).2, hP12] at h
      exact h
    have hM13_c : (R.qM 3 - R.qM 1).coeff (2 * s + n) =
        ((R.uLeadZero s 1 3)⁻¹) ^ 2 * (-d)⁻¹ := by
      have hP13 : (R.qP 3 - R.qP 1).coeff (-n) = -d := by
        rw [HahnSeries.coeff_sub, hP3, hP1]; ring
      obtain ⟨hne_p, hord_p⟩ := order_eq_iff_orderTop_and_coeff.mpr
        ⟨orderTop_sub_ge (hPR 3) (hPR 1), by rw [hP13]; exact neg_ne_zero.mpr hd_ne⟩
      have h := (orderTop_and_coeff_of_mul_eq hne_p hord_p (hZ_c (by decide) ho13).1
        (R.hd_sq 1 3).symm).2
      rw [show (2 * s - -n : ℤ) = 2 * s + n by omega, (hZ_c (by decide) ho13).2, hP13] at h
      exact h
    have hM23_c : (R.qM 3 - R.qM 2).coeff (2 * s + n) =
        ((R.uLeadZero s 2 3)⁻¹) ^ 2 * d⁻¹ := by
      have hP23 : (R.qP 3 - R.qP 2).coeff (-n) = d := by
        rw [HahnSeries.coeff_sub, hP3, hP2]; ring
      obtain ⟨hne_p, hord_p⟩ := order_eq_iff_orderTop_and_coeff.mpr
        ⟨orderTop_sub_ge (hPR 3) (hPR 2), by rw [hP23]; exact hd_ne⟩
      have h := (orderTop_and_coeff_of_mul_eq hne_p hord_p (hZ_c (by decide) ho23).1
        (R.hd_sq 2 3).symm).2
      rw [show (2 * s - -n : ℤ) = 2 * s + n by omega, (hZ_c (by decide) ho23).2, hP23] at h
      exact h
    have hadd_M : (R.qM 2 - R.qM 1) + (R.qM 3 - R.qM 2) = R.qM 3 - R.qM 1 := by ring
    have hc_rel := congrArg (fun f : LaurentSeries κ => f.coeff (2 * s + n)) hadd_M
    rw [HahnSeries.coeff_add, hM12_c, hM23_c, hM13_c] at hc_rel
    have hsq : ((R.uLeadZero s 1 2)⁻¹) ^ 2 =
        2 * (((R.uLeadZero s 1 3)⁻¹) ^ 2 + ((R.uLeadZero s 2 3)⁻¹) ^ 2) := by
      have hmul := congrArg (fun z => z * (-2 * d)) hc_rel
      have h1 : (-2 * d)⁻¹ * (-2 * d) = 1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) hd_ne)
      have h2 : (-d)⁻¹ * (-2 * d) = 2 := by
        have hnd : (-d)⁻¹ * (-d) = 1 := inv_mul_cancel₀ (neg_ne_zero.mpr hd_ne)
        linear_combination 2 * hnd
      have h3 : d⁻¹ * (-2 * d) = -2 := by
        have hd1 : d⁻¹ * d = 1 := inv_mul_cancel₀ hd_ne
        linear_combination -2 * hd1
      linear_combination hmul - ((R.uLeadZero s 1 2)⁻¹) ^ 2 * h1 -
        ((R.uLeadZero s 2 3)⁻¹) ^ 2 * h3 + ((R.uLeadZero s 1 3)⁻¹) ^ 2 * h2
    exact no_sol_adj_three_zeros_profile hu12_0 hu13_nz hu23_nz hu_cube hu_sum hsq

/-- Exclude ANY 2-maximal-pole configuration with max zero order `s ≥ 1` (`0 sorry`). -/
theorem exclude_two_max_poles
    {n s : ℤ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hmin : ∀ a b : Fin 4, a ≠ b → -n ≤ (C.dM a b).order)
    (hmax : ∀ a b : Fin 4, a ≠ b → (C.dM a b).order ≤ s)
    (hpole_cnt : maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = -n)) = 2)
    (hzero_cnt : 2 ≤ maskCount (fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s))) :
    False := by
  let zmask : Fin 6 → Bool := fun e => decide ((C.dM (sqDistPair e).1 (sqDistPair e).2).order = s)
  change 2 ≤ maskCount zmask at hzero_cnt
  obtain ⟨σ, hσ_adj | hσ_compl⟩ := exists_perm_of_maskCount_eq_two hpole_cnt
  · let C' := C.perm σ
    have hmin' : ∀ a b : Fin 4, a ≠ b → -n ≤ (C'.dM a b).order :=
      fun a b hab => hmin (σ a) (σ b) (σ.injective.ne hab)
    have hmax' : ∀ a b : Fin 4, a ≠ b → (C'.dM a b).order ≤ s :=
      fun a b hab => hmax (σ a) (σ b) (σ.injective.ne hab)
    have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) = decide (e = 0 ∨ e = 1) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_adj e)
    have hp0 : (C'.dM 0 1).order = -n := of_decide_eq_true (hp' 0)
    have hp1 : (C'.dM 0 2).order = -n := of_decide_eq_true (hp' 1)
    have hn2 : -n < (C'.dM 0 3).order :=
      lt_of_le_of_ne (hmin' 0 3 (by decide)) (Ne.symm (of_decide_eq_false (hp' 2)))
    have hn3 : -n < (C'.dM 1 2).order :=
      lt_of_le_of_ne (hmin' 1 2 (by decide)) (Ne.symm (of_decide_eq_false (hp' 3)))
    have hn4 : -n < (C'.dM 1 3).order :=
      lt_of_le_of_ne (hmin' 1 3 (by decide)) (Ne.symm (of_decide_eq_false (hp' 4)))
    have hn5 : -n < (C'.dM 2 3).order :=
      lt_of_le_of_ne (hmin' 2 3 (by decide)) (Ne.symm (of_decide_eq_false (hp' 5)))
    have hz' : 2 ≤ (Finset.univ.filter
        fun e : Fin 6 => (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s).card := by
      have heq_f : (Finset.univ.filter
          fun e : Fin 6 => (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s) =
        (Finset.univ.filter fun e : Fin 6 => permEdgeMask σ zmask e = true) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← C.perm_order_mask_eq σ s e, decide_eq_true_iff]
      rw [heq_f]; change 2 ≤ maskCount (permEdgeMask σ zmask)
      rw [maskCount_permEdgeMask]; exact hzero_cnt
    exact C'.exclude_two_max_poles_adj hn hs hmin' hmax' hp0 hp1 hn2 hn3 hn4 hn5 hz'
  · let C' := C.perm σ
    have hmin' : ∀ a b : Fin 4, a ≠ b → -n ≤ (C'.dM a b).order :=
      fun a b hab => hmin (σ a) (σ b) (σ.injective.ne hab)
    have hmax' : ∀ a b : Fin 4, a ≠ b → (C'.dM a b).order ≤ s :=
      fun a b hab => hmax (σ a) (σ b) (σ.injective.ne hab)
    have hp' : ∀ e : Fin 6,
        decide ((C'.dM (sqDistPair e).1 (sqDistPair e).2).order = -n) = decide (e = 0 ∨ e = 5) :=
      fun e => (C.perm_order_mask_eq σ (-n) e).trans (hσ_compl e)
    have hp0 : (C'.dM 0 1).order = -n := of_decide_eq_true (hp' 0)
    have hp5 : (C'.dM 2 3).order = -n := of_decide_eq_true (hp' 5)
    have hn1 : -n < (C'.dM 0 2).order :=
      lt_of_le_of_ne (hmin' 0 2 (by decide)) (Ne.symm (of_decide_eq_false (hp' 1)))
    have hn2 : -n < (C'.dM 0 3).order :=
      lt_of_le_of_ne (hmin' 0 3 (by decide)) (Ne.symm (of_decide_eq_false (hp' 2)))
    have hn3 : -n < (C'.dM 1 2).order :=
      lt_of_le_of_ne (hmin' 1 2 (by decide)) (Ne.symm (of_decide_eq_false (hp' 3)))
    have hn4 : -n < (C'.dM 1 3).order :=
      lt_of_le_of_ne (hmin' 1 3 (by decide)) (Ne.symm (of_decide_eq_false (hp' 4)))
    have hz_ex : ∃ e : Fin 6, (C'.dM (sqDistPair e).1 (sqDistPair e).2).order = s := by
      have hpos : 0 < (Finset.univ.filter fun e : Fin 6 => permEdgeMask σ zmask e = true).card := by
        change 0 < maskCount (permEdgeMask σ zmask)
        rw [maskCount_permEdgeMask]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [← C.perm_order_mask_eq σ s e, decide_eq_true_iff] at he
      exact ⟨e, he⟩
    exact C'.exclude_two_max_poles_compl hn hs hmin' hmax' hp0 hp5 hn1 hn2 hn3 hn4 hz_ex

end CovariantCircularArc

end Saari.EqualMass
