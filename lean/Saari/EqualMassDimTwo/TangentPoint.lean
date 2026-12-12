import Saari.EqualMassDimTwo.TangentFlowBox

/-!
# Equal-Mass (`no_dim_two`): uncancelled exterior poles at a point (`0 sorry`)

The recurring local step of `saari_equal_mass.tex` Sections 4.3-4.5: an identity
`(β³ (U - U_ext))''' = λ β⁻³ (β²)'` in the flow-box coordinate `ξ` forbids an uncancelled pole of the
exterior potential `U_ext = ∑ ρᵢ⁻¹` at a finite point `ξ = x₀` where `B = β²` does not vanish
("the right-hand side is holomorphic on every local branch at each finite `ξ` with `B(ξ) ≠ 0`").

A point is a `FlowPoint`: a valuation subring of the coefficient field containing `C[ξ]` in which
`t = ξ - x₀` is not a unit. Each exterior square is `ρᵢ² = (ξ - x₀)^{eᵢ} Rᵢ(ξ)` with `Rᵢ(x₀) ≠ 0`.

* `FlowPoint.pole_term`: `t³ (β³/ρ)''' = (r (r-1) (r-2) + t w) β³/ρ`, `r = -e/2`.
* `FlowPoint.ext_pole_unique`: a unique square of maximal vanishing order `e > 0` is impossible.
* `FlowPoint.ext_pole_double`: two squares of maximal order `e > 0` whose cofactors differ at `x₀`
  (so the two leading reciprocal coefficients cannot cancel) are impossible.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- A point `ξ = x₀` of the flow box. -/
structure FlowPoint (P : FlowCoeff C F) (x₀ : C) where
  V : ValuationSubring F
  hC : ∀ a : C, algebraMap C F a ∈ V
  hξ : P.ξ ∈ V
  ht : V.valuation (P.ξ - algebraMap C F x₀) < 1

theorem FlowCoeff.exists_flowPoint (P : FlowCoeff C F) (x₀ : C) : Nonempty (FlowPoint P x₀) := by
  obtain ⟨V, h1, h2, h3⟩ := P.exists_valuationSubring_at x₀
  exact ⟨⟨V, h1, h2, h3⟩⟩

namespace FlowPoint

variable {P : FlowCoeff C F} {x₀ : C} (pt : FlowPoint P x₀)

/-- the valuation of the point. -/
noncomputable abbrev v : Valuation F pt.V.ValueGroup := pt.V.valuation

/-- the local coordinate `t = ξ - x₀`. -/
def t (_pt : FlowPoint P x₀) : F := P.ξ - algebraMap C F x₀

omit [CharZero C] in
theorem d_t : P.d pt.t = 1 := by
  unfold t; rw [map_sub, P.d_ξ, P.d_algebraMap, sub_zero]

omit [CharZero C] in
theorem v_t : pt.v pt.t < 1 := pt.ht

omit [CharZero C] in
theorem t_ne_zero : pt.t ≠ 0 := by
  intro h
  have := pt.d_t
  rw [h, map_zero] at this
  exact zero_ne_one this

omit [CharZero C] in
theorem v_const (a : C) : pt.v (algebraMap C F a) ≤ 1 :=
  (pt.V.valuation_le_one_iff _).mpr (pt.hC a)

omit [CharZero C] in
theorem v_const_eq_one {a : C} (ha : a ≠ 0) : pt.v (algebraMap C F a) = 1 := by
  refine le_antisymm (pt.v_const a) ?_
  have h1 : pt.v (algebraMap C F a) * pt.v (algebraMap C F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : pt.V.ValueGroup) = pt.v (algebraMap C F a) * pt.v (algebraMap C F a⁻¹) := h1.symm
    _ ≤ pt.v (algebraMap C F a) * 1 := mul_le_mul' le_rfl (pt.v_const _)
    _ = pt.v (algebraMap C F a) := mul_one _

theorem v_two : pt.v (2 : F) = 1 := by
  rw [← map_ofNat (algebraMap C F) 2]; exact pt.v_const_eq_one two_ne_zero

omit [CharZero C] in
theorem v_t_mul_lt {x : F} (hx : pt.v x ≤ 1) : pt.v (pt.t * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' le_rfl hx) (by rw [mul_one]; exact pt.v_t)

omit [CharZero C] in
theorem v_aeval_le (R : C[X]) : pt.v (aeval P.ξ R) ≤ 1 := by
  rw [pt.V.valuation_le_one_iff, aeval_eq_sum_range]
  refine pt.V.toSubring.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact pt.V.toSubring.mul_mem (pt.hC _) (pt.V.toSubring.pow_mem pt.hξ i)

omit [CharZero C] in
theorem sm_aeval (R : C[X]) : ∀ n : ℕ, Sm pt.v P.d n (aeval P.ξ R) := by
  intro n
  induction n generalizing R with
  | zero => exact pt.v_aeval_le R
  | succ n ih => exact ⟨pt.v_aeval_le R, by rw [P.d_aeval]; exact ih _⟩

omit [CharZero C] in
theorem aeval_eq_const_add (R : C[X]) :
    ∃ Q : C[X], aeval P.ξ R = algebraMap C F (R.eval x₀) + pt.t * aeval P.ξ Q := by
  have hd : (X - Polynomial.C x₀) ∣ R - Polynomial.C (R.eval x₀) := by
    rw [dvd_iff_isRoot]; simp
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, ?_⟩
  have h := congrArg (aeval P.ξ) hQ
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  unfold t
  linear_combination h

omit [CharZero C] in
theorem v_aeval_eq_one {R : C[X]} (h : R.eval x₀ ≠ 0) : pt.v (aeval P.ξ R) = 1 := by
  obtain ⟨Q, hQ⟩ := pt.aeval_eq_const_add R
  rw [hQ, ← pt.v_const_eq_one h]
  apply Valuation.map_add_eq_of_lt_left
  rw [pt.v_const_eq_one h]
  exact pt.v_t_mul_lt (pt.v_aeval_le Q)

omit [CharZero C] in
theorem v_aeval_lt_one {R : C[X]} (h : R.eval x₀ = 0) : pt.v (aeval P.ξ R) < 1 := by
  obtain ⟨Q, hQ⟩ := pt.aeval_eq_const_add R
  rw [hQ, h, map_zero, zero_add]
  exact pt.v_t_mul_lt (pt.v_aeval_le Q)

omit [CharZero C] in
theorem t_mul_d_pow (e : ℕ) : pt.t * P.d (pt.t ^ e) = (e : F) * pt.t ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, P.d.leibniz, smul_eq_mul, smul_eq_mul, pt.d_t]
    push_cast
    linear_combination pt.t * ih

/-- the constant `r (r-1) (r-2)` at `r = -e/2`. -/
def poleConst (e : ℕ) : C := (-(e : C) / 2) * (-(e : C) / 2 - 1) * (-(e : C) / 2 - 2)

omit [Algebra C F] in
theorem poleConst_ne_zero {e : ℕ} (he : 0 < e) : poleConst (C := C) e ≠ 0 := by
  unfold poleConst
  have h1 : (e : C) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have h2 : (e : C) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (e + 1))
  have h3 : (e : C) + 4 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (e + 3))
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact div_ne_zero (neg_ne_zero.mpr h1) two_ne_zero
  · intro h; apply h2; linear_combination -2 * h
  · intro h; apply h3; linear_combination -2 * h

/-- **Third derivative of one reciprocal term** `g = β³/ρ`, `ρ² = t^e u`. -/
theorem pole_term {β u ρ : F} (e : ℕ) (hβs : Sm pt.v P.d 3 β) (hβ1 : pt.v β = 1)
    (hus : Sm pt.v P.d 3 u) (hu1 : pt.v u = 1) (hρ : ρ ^ 2 = pt.t ^ e * u) (hρ0 : ρ ≠ 0) :
    (∃ w : F, pt.v w ≤ 1 ∧ pt.t ^ 3 * P.d (P.d (P.d (β ^ 3 * ρ⁻¹))) =
      (algebraMap C F (poleConst e) + pt.t * w) * (β ^ 3 * ρ⁻¹)) ∧
    pt.v (β ^ 3 * ρ⁻¹) ^ 2 * pt.v pt.t ^ e = 1 := by
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, map_zero] at hβ1; exact zero_ne_one hβ1
  have hu0 : u ≠ 0 := by
    intro h; rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have h2F : (2 : F) ≠ 0 := by
    intro h; have := pt.v_two; rw [h, map_zero] at this; exact zero_ne_one this
  have hρi : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
  have hβi : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have h2i : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2F
  set t := pt.t with ht
  have hC := pt.v_const
  refine ⟨?_, ?_⟩
  · set a : F := 3 * P.d β * β⁻¹ - P.d u * (2 : F)⁻¹ * u⁻¹ with ha
    have h3s : Sm pt.v P.d 2 (3 : F) := by
      rw [← map_ofNat (algebraMap C F) 3]; exact Sm.const hC 3 2
    have h2s : Sm pt.v P.d 2 (2 : F)⁻¹ := by
      have : (2 : F)⁻¹ = algebraMap C F (2⁻¹) := by rw [map_inv₀, map_ofNat]
      rw [this]; exact Sm.const hC _ 2
    have has : Sm pt.v P.d 2 a :=
      ((h3s.mul hβs.deriv).mul (hβs.pred.inv hβ1)).sub ((hus.deriv.mul h2s).mul (hus.pred.inv hu1))
    have h1' : 2 * ρ * (t * P.d ρ) = (e : F) * ρ ^ 2 + t * (ρ ^ 2 * u⁻¹) * P.d u := by
      have h := congrArg P.d hρ
      rw [pow_two, P.d.leibniz, P.d.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      have hte : t ^ e = ρ ^ 2 * u⁻¹ := by rw [hρ]; field_simp
      have h4 := pt.t_mul_d_pow e
      rw [← ht] at h4
      rw [← hte]
      linear_combination t * h + u * h4 - (e : F) * hρ
    have hdρ : t * P.d ρ = ((e : F) * (2 : F)⁻¹ + t * P.d u * (2 : F)⁻¹ * u⁻¹) * ρ := by
      apply mul_left_cancel₀ (mul_ne_zero h2F hρ0)
      linear_combination h1' + (-(e : F) * ρ ^ 2 - t * ρ ^ 2 * P.d u * u⁻¹) * h2i
    have hr : algebraMap C F (-(e : C) / 2) = -(e : F) * (2 : F)⁻¹ := by
      rw [map_div₀, map_neg, map_natCast, map_ofNat]; ring
    have hg : t * P.d (β ^ 3 * ρ⁻¹) = (algebraMap C F (-(e : C) / 2) + t * a) * (β ^ 3 * ρ⁻¹) := by
      rw [P.d.leibniz, P.d.leibniz_inv, P.d.leibniz_pow, hr, ha]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      linear_combination (-β ^ 3 * ρ⁻¹ ^ 2) * hdρ
        + (-β ^ 3 * ρ⁻¹ * ((e : F) * (2 : F)⁻¹ + t * P.d u * (2 : F)⁻¹ * u⁻¹)) * hρi
        + (-3 * t * β ^ 2 * P.d β * ρ⁻¹) * hβi
    exact pole_third_derivative hC (-(e : C) / 2) pt.d_t pt.v_t.le has hg
  · rw [map_mul, map_pow, hβ1, one_pow, one_mul, map_inv₀, inv_pow, ← map_pow, hρ, map_mul, hu1,
      mul_one, map_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr pt.t_ne_zero))

/-- valuation inequality from the orders. -/
private lemma lt_of_order {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b τ : Γ} {e e' : ℕ}
    (hτ : τ < 1) (ha : a ^ 2 * τ ^ e = 1) (hb : b ^ 2 * τ ^ e' = 1) (hee : e < e') : a < b := by
  by_contra hcon
  simp only [not_lt] at hcon
  have h1 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left' hcon 2
  have hpow : τ ^ e' = τ ^ e * τ ^ (e' - e) := by rw [← pow_add]; congr 1; omega
  have h2 : τ ^ (e' - e) < 1 := pow_lt_one' hτ (by omega)
  have h3 : (1 : Γ) ≤ a ^ 2 * τ ^ e * τ ^ (e' - e) := by
    calc (1 : Γ) = b ^ 2 * τ ^ e' := hb.symm
      _ ≤ a ^ 2 * τ ^ e' := mul_le_mul' h1 le_rfl
      _ = a ^ 2 * τ ^ e * τ ^ (e' - e) := by rw [hpow, mul_assoc]
  rw [ha, one_mul] at h3
  exact absurd h3 (not_le.mpr h2)

private lemma one_le_of_order {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a τ : Γ} {e : ℕ}
    (hτ : τ < 1) (ha : a ^ 2 * τ ^ e = 1) : 1 ≤ a := by
  by_contra hcon
  simp only [not_le] at hcon
  have h1 : a ^ 2 < 1 := pow_lt_one' hcon (by norm_num)
  have h2 : τ ^ e ≤ 1 := pow_le_one' hτ.le e
  have : a ^ 2 * τ ^ e < 1 := mul_lt_one_of_lt_of_le h1 h2
  rw [ha] at this
  exact lt_irrefl _ this

omit [CharZero C] in
/-- A dominant term cannot be `t³` times an integral element. -/
private lemma dominant_contra {M Rm Y : F} (h : pt.t ^ 3 * Y = M + Rm) (hY : pt.v Y ≤ 1)
    (hR : pt.v Rm < pt.v M) (hM : 1 ≤ pt.v M) : False := by
  have h1 : pt.v (M + Rm) = pt.v M := Valuation.map_add_eq_of_lt_left _ hR
  have h2 : pt.v (pt.t ^ 3 * Y) < 1 := by
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (pow_lt_one' pt.v_t (by norm_num)) hY
  rw [h, h1] at h2
  exact absurd hM (not_le.mpr h2)

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : F} {BP : C[X]} (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval x₀ ≠ 0)
variable {ρ : ι → F} {e : ι → ℕ} {R : ι → C[X]}
variable (hρ : ∀ i, ρ i ^ 2 = aeval P.ξ ((X - Polynomial.C x₀) ^ e i * R i))
variable (hρ₀ : ∀ i, ρ i ≠ 0) (hR : ∀ i, (R i).eval x₀ ≠ 0)

include hβ hB₀ in
theorem beta_sm : Sm pt.v P.d 3 β ∧ pt.v β = 1 :=
  ⟨Sm.sqrt pt.v_two pt.v_const hβ (pt.sm_aeval BP 3) (pt.v_aeval_eq_one hB₀),
    val_eq_one_of_sq hβ (pt.v_aeval_eq_one hB₀)⟩

include hβ hB₀ in
omit [DecidableEq ι] in
/-- The potential identity makes the sum of the third derivatives integral. -/
theorem sum_integral (U lam : C)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) :
    pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1 := by
  obtain ⟨hs, h1⟩ := pt.beta_sm hβ hB₀
  have hC := pt.v_const
  have e1 : ∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹))) =
      algebraMap C F U * P.d (P.d (P.d (β ^ 3))) - algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2) := by
    rw [← hthird, mul_sub, Finset.mul_sum]
    simp only [map_sub, map_sum]
    have : P.d (P.d (P.d (β ^ 3 * algebraMap C F U))) = algebraMap C F U * P.d (P.d (P.d (β ^ 3))) := by
      rw [mul_comm (β ^ 3)]
      simp only [P.d.leibniz, smul_eq_mul, P.d_algebraMap, mul_zero, add_zero]
    rw [this]; ring
  rw [e1]
  have hb3 : Sm pt.v P.d 3 (β ^ 3) := hs.pow hC 3
  have hb2 : Sm pt.v P.d 3 (β ^ 2) := hs.pow hC 2
  have hi : Sm pt.v P.d 0 (β⁻¹ ^ 3) := ((hs.mono (Nat.zero_le 3)).inv h1).pow hC 3
  have A : Sm pt.v P.d 0 (algebraMap C F U * P.d (P.d (P.d (β ^ 3)))) :=
    Sm.mul (hC U) hb3.2.2.2
  have B' : Sm pt.v P.d 0 (algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) :=
    Sm.mul (Sm.mul (hC lam) hi) hb2.2.le_one
  exact A.sub B'

include hβ hB₀ hρ hρ₀ hR in
omit [Fintype ι] [DecidableEq ι] in
theorem terms :
    ∀ i, (∃ w : F, pt.v w ≤ 1 ∧ pt.t ^ 3 * P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹))) =
      (algebraMap C F (poleConst (e i)) + pt.t * w) * (β ^ 3 * (ρ i)⁻¹)) ∧
    pt.v (β ^ 3 * (ρ i)⁻¹) ^ 2 * pt.v pt.t ^ e i = 1 := by
  intro i
  obtain ⟨hs, h1⟩ := pt.beta_sm hβ hB₀
  refine pt.pole_term (e i) hs h1 (pt.sm_aeval (R i) 3) (pt.v_aeval_eq_one (hR i)) ?_ (hρ₀ i)
  rw [hρ i]; simp [t]

include hβ hB₀ hρ hρ₀ hR in
/-- **Unique strongest pole** (Sections 4.3-4.5: "an uncancelled reciprocal pole at a finite point
with `B ≠ 0` is impossible"; also "the only exterior product having two zero factors gives the
strongest reciprocal pole"). -/
theorem ext_pole_unique (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1)
    (i₀ : ι) (he₀ : 0 < e i₀) (hdom : ∀ i, i ≠ i₀ → e i < e i₀) : False := by
  have hT := pt.terms hβ hB₀ hρ hρ₀ hR
  choose w hw hw3 using fun i => (hT i).1
  have hord := fun i => (hT i).2
  set g : ι → F := fun i => β ^ 3 * (ρ i)⁻¹ with hg
  have hsum : pt.t ^ 3 * ∑ i, P.d (P.d (P.d (g i))) =
      algebraMap C F (poleConst (e i₀)) * g i₀ +
        (pt.t * w i₀ * g i₀ + ∑ i ∈ Finset.univ.erase i₀,
          (algebraMap C F (poleConst (e i)) + pt.t * w i) * g i) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hw3 i,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    ring
  have hg₀ : 1 ≤ pt.v (g i₀) := one_le_of_order pt.v_t (hord i₀)
  have hM : pt.v (algebraMap C F (poleConst (e i₀)) * g i₀) = pt.v (g i₀) := by
    rw [map_mul, pt.v_const_eq_one (poleConst_ne_zero he₀), one_mul]
  have hpos : (0 : pt.V.ValueGroup) < pt.v (g i₀) := lt_of_lt_of_le zero_lt_one hg₀
  refine pt.dominant_contra hsum hY ?_ (hM ▸ hg₀)
  rw [hM]
  refine lt_of_le_of_lt (pt.v.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc pt.v (pt.t * w i₀) * pt.v (g i₀) < 1 * pt.v (g i₀) :=
          mul_lt_mul_of_pos_right (pt.v_t_mul_lt (hw i₀)) hpos
      _ = pt.v (g i₀) := one_mul _
  · refine Valuation.map_sum_lt _ hpos.ne' fun i hi => ?_
    have hi' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hlt : pt.v (g i) < pt.v (g i₀) := lt_of_order pt.v_t (hord i) (hord i₀) (hdom i hi')
    rw [map_mul]
    refine lt_of_le_of_lt ?_ hlt
    have : pt.v (algebraMap C F (poleConst (e i)) + pt.t * w i) ≤ 1 :=
      (pt.v.map_add _ _).trans (max_le (pt.v_const _) (pt.v_t_mul_lt (hw i)).le)
    calc _ ≤ 1 * pt.v (g i) := mul_le_mul' this le_rfl
      _ = pt.v (g i) := one_mul _

include hβ hB₀ hρ hρ₀ hR in
/-- **Two strongest poles that cannot cancel** (Section 4.3, opposite axes: "the two leading
reciprocal coefficients cannot cancel: the two nonzero factors from the other component have
distinct values"). -/
theorem ext_pole_double (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1)
    (i₁ i₂ : ι) (h12 : i₁ ≠ i₂) (he₁ : 0 < e i₁) (he : e i₂ = e i₁)
    (hne : (R i₁).eval x₀ ≠ (R i₂).eval x₀)
    (hdom : ∀ i, i ≠ i₁ → i ≠ i₂ → e i < e i₁) : False := by
  have hT := pt.terms hβ hB₀ hρ hρ₀ hR
  choose w hw hw3 using fun i => (hT i).1
  have hord := fun i => (hT i).2
  set g : ι → F := fun i => β ^ 3 * (ρ i)⁻¹ with hg
  set c := algebraMap C F (poleConst (e i₁)) with hc
  have hmem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
  have hsum : pt.t ^ 3 * ∑ i, P.d (P.d (P.d (g i))) =
      c * (g i₁ + g i₂) +
        (pt.t * w i₁ * g i₁ + (pt.t * w i₂ * g i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
          (algebraMap C F (poleConst (e i)) + pt.t * w i) * g i)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hw3 i,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ← Finset.add_sum_erase _ _ hmem, he]
    ring
  have hg₁ : 1 ≤ pt.v (g i₁) := one_le_of_order pt.v_t (hord i₁)
  have hpos : (0 : pt.V.ValueGroup) < pt.v (g i₁) := lt_of_lt_of_le zero_lt_one hg₁
  have hv12 : pt.v (g i₂) = pt.v (g i₁) := by
    have h1 := hord i₁
    have h2 := hord i₂
    rw [he] at h2
    have hτ : pt.v pt.t ^ e i₁ ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr pt.t_ne_zero)
    have : pt.v (g i₂) ^ 2 = pt.v (g i₁) ^ 2 := mul_right_cancel₀ hτ (h2.trans h1.symm)
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp this
  -- no cancellation in `g i₁ + g i₂`
  have hgsum : pt.v (g i₁ + g i₂) = pt.v (g i₁) := by
    set q := ρ i₁ * (ρ i₂)⁻¹ with hq
    have hβ0 : β ≠ 0 := by
      have := (pt.beta_sm hβ hB₀).2
      intro h; rw [h, map_zero] at this; exact zero_ne_one this
    have e1 : g i₁ + g i₂ = g i₁ * (1 + q) := by
      simp only [hg, hq]
      have := hρ₀ i₁; have := hρ₀ i₂
      field_simp
    have hu1 := pt.v_aeval_eq_one (hR i₁)
    have hu2 := pt.v_aeval_eq_one (hR i₂)
    have hu20 : aeval P.ξ (R i₂) ≠ 0 := by
      intro h; rw [h, map_zero] at hu2; exact zero_ne_one hu2
    have hq2 : q ^ 2 * aeval P.ξ (R i₂) = aeval P.ξ (R i₁) := by
      have h1 := hρ i₁
      have h2 := hρ i₂
      rw [he] at h2
      simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h1 h2
      have hte : (P.ξ - algebraMap C F x₀) ^ e i₁ ≠ 0 := pow_ne_zero _ pt.t_ne_zero
      have h20 := hρ₀ i₂
      have h3 : q ^ 2 * ρ i₂ ^ 2 = ρ i₁ ^ 2 := by rw [hq]; field_simp
      rw [h1, h2] at h3
      apply mul_left_cancel₀ hte
      linear_combination h3
    have hvq2 : pt.v q ^ 2 = 1 := by
      have := congrArg pt.v hq2
      rw [map_mul, hu1, hu2, mul_one, map_pow] at this
      exact this
    have hvq : pt.v q = 1 := (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp hvq2
    have h1q : pt.v (1 + q) = 1 := by
      refine le_antisymm ((pt.v.map_add _ _).trans (max_le (by rw [map_one]) hvq.le)) ?_
      by_contra hcon
      simp only [not_le] at hcon
      have hq1 : pt.v (q - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (pt.v.map_add _ _).trans (max_le hvq.le (by rw [Valuation.map_neg, map_one]))
      have h3 : pt.v ((1 + q) * (q - 1)) < 1 := by
        rw [map_mul]; exact mul_lt_one_of_lt_of_le hcon hq1
      have h4 : (1 + q) * (q - 1) * aeval P.ξ (R i₂) = aeval P.ξ (R i₁ - R i₂) := by
        rw [map_sub]; linear_combination hq2
      have h5 : pt.v (aeval P.ξ (R i₁ - R i₂)) = 1 :=
        pt.v_aeval_eq_one (by rw [eval_sub]; exact sub_ne_zero.mpr hne)
      rw [← h4, map_mul, hu2, mul_one] at h5
      rw [h5] at h3
      exact lt_irrefl _ h3
    rw [e1, map_mul, h1q, mul_one]
  have hM : pt.v (c * (g i₁ + g i₂)) = pt.v (g i₁) := by
    rw [map_mul, hc, pt.v_const_eq_one (poleConst_ne_zero he₁), one_mul, hgsum]
  refine pt.dominant_contra hsum hY ?_ (hM ▸ hg₁)
  rw [hM]
  have hsmall : ∀ i, pt.v (pt.t * w i * g i₁) < pt.v (g i₁) := fun i => by
    rw [map_mul]
    calc pt.v (pt.t * w i) * pt.v (g i₁) < 1 * pt.v (g i₁) :=
          mul_lt_mul_of_pos_right (pt.v_t_mul_lt (hw i)) hpos
      _ = pt.v (g i₁) := one_mul _
  refine lt_of_le_of_lt (pt.v.map_add _ _) (max_lt (hsmall i₁) ?_)
  refine lt_of_le_of_lt (pt.v.map_add _ _) (max_lt ?_ ?_)
  · have := hsmall i₂
    rw [map_mul] at this ⊢
    rw [hv12]; exact this
  · refine Valuation.map_sum_lt _ hpos.ne' fun i hi => ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hlt : pt.v (g i) < pt.v (g i₁) := lt_of_order pt.v_t (hord i) (hord i₁) (hdom i hi1 hi2)
    rw [map_mul]
    refine lt_of_le_of_lt ?_ hlt
    have : pt.v (algebraMap C F (poleConst (e i)) + pt.t * w i) ≤ 1 :=
      (pt.v.map_add _ _).trans (max_le (pt.v_const _) (pt.v_t_mul_lt (hw i)).le)
    calc _ ≤ 1 * pt.v (g i) := mul_le_mul' this le_rfl
      _ = pt.v (g i) := one_mul _

end Main

end FlowPoint

end DimTwoTangent
end Saari.EqualMass
