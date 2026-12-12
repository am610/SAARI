import Saari.EqualMassDimTwo.TangentAttachedOpen

/-!
# Equal-Mass (`no_dim_two`): attached triangle, complementary `j = 0` and the
combined statement (`0 sorry`)

`saari_equal_mass.tex` Section 4.16.

* `FlowCoeff.exists_flowPoint_branch`: a point of the flow box over `ξ = x₀` on a prescribed
  branch `β ≡ b₀` of a square root `β² = B(ξ)`, `b₀² = B(x₀)` (`β ∉ C(ξ)`).
* `AttachedComplLog` / `AttachedComplLog.false` (Section `sec:d2-tangent-attached`; `IsAlgClosed C`): `14` and the
  complementary triangle edge `23` maximal, `j = 0`. `C'' = ν B^{-3/2}` gives
  `C = c₀ + c₁ ξ + c₂ √B` with `c₂ ≠ 0`; on a branch over the root of `p` with `C ≠ 0` the left side
  of the order-`ℓ` comparison has a pole of order `7/2`, the right side of order at most `3/2`.
* `attached_pattern_excluded_open`: the analogue of `attached_pattern_excluded` with a concrete
  disjunction of leading-coefficient cases in place of `Other`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section AttachedLog

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **A point on a chosen branch of a square root.** If `β² = B(ξ)`, `β ∉ C(ξ)` and
`b₀² = B(x₀)`, there is a point of the flow box over `ξ = x₀` at which `β ≡ b₀`. -/
theorem FlowCoeff.exists_flowPoint_branch (P : FlowCoeff C F) {β : F} {Bq : C[X]} {x₀ b₀ : C}
    (hβ : β ^ 2 = aeval P.ξ Bq) (hb₀ : b₀ ^ 2 = Bq.eval x₀)
    (hns : β ∉ IntermediateField.adjoin C {P.ξ}) :
    ∃ pt : FlowPoint P x₀, pt.v (β - algebraMap C F b₀) < 1 := by
  let A : Subring F :=
    { carrier := {x | ∃ f g : C[X], x = aeval P.ξ f + aeval P.ξ g * β}
      mul_mem' := by
        rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩
        refine ⟨f₁ * f₂ + g₁ * g₂ * Bq, f₁ * g₂ + g₁ * f₂, ?_⟩
        simp only [map_add, map_mul, ← hβ]; ring
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩
        exact ⟨f₁ + f₂, g₁ + g₂, by simp only [map_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨f, g, rfl⟩
        exact ⟨-f, -g, by simp only [map_neg]; ring⟩ }
  have ht : P.ξ - algebraMap C F x₀ ∈ A := ⟨X - Polynomial.C x₀, 0, by simp⟩
  have hb : β - algebraMap C F b₀ ∈ A := ⟨-Polynomial.C b₀, 1, by simp; ring⟩
  let I : Ideal A := Ideal.span {⟨_, ht⟩, ⟨_, hb⟩}
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    rintro ⟨⟨_, u₁, u₂, rfl⟩, ⟨_, v₁, v₂, rfl⟩, h⟩
    have h' : (aeval P.ξ u₁ + aeval P.ξ u₂ * β) * (P.ξ - algebraMap C F x₀) +
        (aeval P.ξ v₁ + aeval P.ξ v₂ * β) * (β - algebraMap C F b₀) = 1 :=
      congrArg Subtype.val h
    obtain ⟨R0, hR0d⟩ : ∃ R0 : C[X], R0 = u₁ * (X - Polynomial.C x₀) + v₂ * Bq
        - Polynomial.C b₀ * v₁ - 1 := ⟨_, rfl⟩
    obtain ⟨R1, hR1d⟩ : ∃ R1 : C[X], R1 = u₂ * (X - Polynomial.C x₀) + v₁
        - Polynomial.C b₀ * v₂ := ⟨_, rfl⟩
    have hrel : aeval P.ξ R0 + aeval P.ξ R1 * β = 0 := by
      rw [hR0d, hR1d]
      simp only [map_add, map_sub, map_mul, map_one, aeval_X, aeval_C]
      linear_combination h' - aeval P.ξ v₂ * hβ
    have hR1 : R1 = 0 := by
      by_contra hne
      apply hns
      have hne' : aeval P.ξ R1 ≠ 0 := fun h0 => hne (P.aeval_xi_injective (by rw [h0, map_zero]))
      have e : β = -aeval P.ξ R0 / aeval P.ξ R1 := by
        rw [eq_div_iff hne']; linear_combination hrel
      rw [e]
      exact div_mem (neg_mem (aeval_mem_adjoin_ao P _)) (aeval_mem_adjoin_ao P _)
    have hR0 : R0 = 0 := by
      apply P.aeval_xi_injective
      rw [hR1, map_zero, zero_mul, add_zero] at hrel
      rw [map_zero]; exact hrel
    have e0 := congrArg (eval x₀) hR0
    have e1 := congrArg (eval x₀) hR1
    rw [hR0d] at e0
    rw [hR1d] at e1
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_zero] at e0 e1
    have : (1 : C) = 0 := by
      linear_combination -e0 - b₀ * e1 - v₂.eval x₀ * hb₀
    exact one_ne_zero this
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have h1 : (P.ξ - algebraMap C F x₀) ∈ V.nonunits :=
    hIV ⟨⟨_, ht⟩, Ideal.subset_span (by simp), rfl⟩
  have h2 : (β - algebraMap C F b₀) ∈ V.nonunits :=
    hIV ⟨⟨_, hb⟩, Ideal.subset_span (by simp), rfl⟩
  exact ⟨⟨V, fun a => hAV ⟨Polynomial.C a, 0, by simp⟩, hAV ⟨X, 0, by simp⟩,
    V.mem_nonunits_iff.mp h1⟩, V.mem_nonunits_iff.mp h2⟩

/-- **Section `sec:d2-tangent-attached`** (`14` and the complementary triangle edge `23` maximal, `j = 0`,
`δ ≥ ℓ`). `B = c (q - p)` is the common maximal divided square, `β² = B` (`β` the maximal first
coefficient of `14`); `Cc` is the common leading coefficient of the smaller divided minus
differences, with `Cc'' = ν B^{-3/2}`, `ν ≠ 0` (the leading attached force); `γ₂, γ₃` are the
signed roots of the smaller divided squares `p Cc`, `q Cc`, so `γ₂⁻¹ + γ₃⁻¹ = Cc^{-1/2} P`.
The order-`ℓ` comparison of the maximal product difference reads
`k₁ (B^{3/2} Cc^{-1/2} P)''' = k₂ (Cc^{-3/2} P)' + λ B^{-3/2} B'`
(TeX: `k₁ = 2`, `k₂ = -w`, `λ = -4` or `0`); only `k₁ ≠ 0` is assumed. -/
def AttachedComplLog (P : FlowCoeff C F) : Prop :=
  ∃ (p q B β Cc γ₂ γ₃ : F) (p₀ c ν k₁ k₂ lam : C), p₀ ≠ 0 ∧ c ≠ 0 ∧ ν ≠ 0 ∧ k₁ ≠ 0 ∧
    P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧ q = algebraMap C F p₀ - p ∧
    B = algebraMap C F c * (q - p) ∧ β ^ 2 = B ∧
    P.d (P.d Cc) = algebraMap C F ν * β⁻¹ ^ 3 ∧
    γ₂ ^ 2 = p * Cc ∧ γ₃ ^ 2 = q * Cc ∧ γ₂ ≠ 0 ∧ γ₃ ≠ 0 ∧
    P.d (P.d (P.d (algebraMap C F k₁ * (β ^ 3 * (γ₂⁻¹ + γ₃⁻¹))))) =
      algebraMap C F k₂ * P.d (Cc⁻¹ * (γ₂⁻¹ + γ₃⁻¹)) + algebraMap C F lam * β⁻¹ ^ 3 * P.d B

/-- **Section `sec:d2-tangent-attached`**: the case `j = 0` is impossible (pole of order `7/2` against `3/2` on a
branch over the root of `p` where `Cc ≠ 0`). -/
theorem AttachedComplLog.false [IsAlgClosed C] {P : FlowCoeff C F} (H : AttachedComplLog P) :
    False := by
  obtain ⟨p, q, B, β, Cc, γ₂, γ₃, p₀, c, ν, k₁, k₂, lam, hp₀, hc, hν, hk₁, hp1, hp2, hq, hB, hβ,
    hCdd, hγ₂, hγ₃, n₂, n₃, hid⟩ := H
  have := FlowCoeff.charZero P
  obtain ⟨a, b, ha, hpa, hqa, hra⟩ := attached_frame P hp1 hp2 hq
  obtain ⟨xp, xq, xr, hxp, hxq, hxr, qp, rp, pq, rq, pr, qr⟩ := attached_roots two_ne_zero b ha hp₀
  have dk : ∀ (k : C) (x : F), P.d (algebraMap C F k * x) = algebraMap C F k * P.d x := by
    intro k x; rw [P.d.leibniz, P.d_algebraMap]; simp
  -- `B` as a polynomial
  obtain ⟨Bq, hBq⟩ : ∃ Bq : C[X], Bq = Polynomial.C c * aff (-a - a) (p₀ - b - b) := ⟨_, rfl⟩
  have hBa : B = aeval P.ξ Bq := by rw [hBq, map_mul, aeval_C, ← hra]; exact hB
  have hβa : β ^ 2 = aeval P.ξ Bq := hβ.trans hBa
  have hBx : Bq.eval xp ≠ 0 := by
    rw [hBq, eval_mul, eval_C, eval_aff]; exact mul_ne_zero hc rp
  have hBq0 : Bq ≠ 0 := by rintro h; rw [h, eval_zero] at hBx; exact hBx rfl
  have haff0 : aff (-a - a) (p₀ - b - b) ≠ 0 := by
    intro h; rw [hBq, h, mul_zero] at hBq0; exact hBq0 rfl
  obtain ⟨s, hs⟩ : ∃ s : C, s = c * (-a - a) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs]; refine mul_ne_zero hc ?_
    intro h; apply ha; linear_combination (-1 / 2 : C) * h
  have hdB : P.d B = algebraMap C F s := by
    rw [hB, dk, hra, P.d_aeval, hs, map_mul]
    congr 1
    simp [aff]
  have hB0 : B ≠ 0 := by
    rw [hBa]; intro h; exact hBq0 (P.aeval_xi_injective (by rw [h, map_zero]))
  have hβ0 : β ≠ 0 := by rintro rfl; exact hB0 (by rw [← hβ]; ring)
  have hsF : algebraMap C F s ≠ 0 := (_root_.map_ne_zero _).mpr hs0
  -- `β ∉ C(ξ)`
  have hns : β ∉ IntermediateField.adjoin C {P.ξ} := by
    intro hm
    refine not_sq_of_odd_root_ao P (R := Bq) (r := xr) ?_ hBq0 hm hβa
    rw [hBq, rootMultiplicity_mul (by rw [← hBq]; exact hBq0), rootMultiplicity_C,
      rootMultiplicity_aff haff0, vord_eq_one hxr]
    exact odd_one
  -- derivatives of `β`
  have binv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have hinv3 : β ^ 3 * β⁻¹ ^ 3 = 1 := by rw [← mul_pow, binv, one_pow]
  have d2 : P.d (2 : F) = 0 := by rw [← map_ofNat (algebraMap C F) 2]; exact P.d_algebraMap _
  have hdβ : 2 * β * P.d β = algebraMap C F s := by
    have h := congrArg P.d hβ
    rw [pow_two, P.d.leibniz, smul_eq_mul, hdB] at h
    linear_combination h
  have hddβ : P.d (P.d β) = -(algebraMap C F s ^ 2) / 4 * β⁻¹ ^ 3 := by
    have h := congrArg P.d hdβ
    simp only [P.d.leibniz, smul_eq_mul, d2, P.d_algebraMap, mul_zero, add_zero] at h
    have hX : 4 * β ^ 3 * P.d (P.d β) + algebraMap C F s ^ 2 = 0 := by
      linear_combination 2 * β ^ 2 * h - (2 * β * P.d β + algebraMap C F s) * hdβ
    linear_combination (β⁻¹ ^ 3 / 4) * hX - P.d (P.d β) * hinv3
  -- `Cc = c₀ + c₁ ξ - κ β`
  obtain ⟨κ, hκ⟩ : ∃ κ : C, κ = 4 * ν / s ^ 2 := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := by
    rw [hκ]; exact div_ne_zero (mul_ne_zero (by norm_num) hν) (pow_ne_zero 2 hs0)
  have hκs : algebraMap C F κ * algebraMap C F s ^ 2 = 4 * algebraMap C F ν := by
    rw [← map_pow, ← map_mul, hκ, div_mul_cancel₀ _ (pow_ne_zero 2 hs0), map_mul, map_ofNat]
  have hlin : P.d (P.d (Cc + algebraMap C F κ * β)) = 0 := by
    rw [map_add, map_add, hCdd, dk, dk, hddβ]
    linear_combination (-(β⁻¹ ^ 3) / 4) * hκs
  obtain ⟨c1, c0, hC⟩ := P.affine_of_dd_eq_zero hlin
  change Cc + algebraMap C F κ * β = aeval P.ξ (aff c1 c0) at hC
  have hCeq : Cc = aeval P.ξ (aff c1 c0) - algebraMap C F κ * β := by linear_combination hC
  -- the branch over the root of `p` with `Cc ≠ 0`
  obtain ⟨b', hb'⟩ := IsAlgClosed.exists_pow_nat_eq (Bq.eval xp) (n := 2) (by norm_num)
  have hb'0 : b' ≠ 0 := by
    rintro rfl; apply hBx; rw [← hb']; ring
  obtain ⟨b₀, hb₀, hval⟩ : ∃ b₀ : C, b₀ ^ 2 = Bq.eval xp ∧ c1 * xp + c0 - κ * b₀ ≠ 0 := by
    by_cases h : c1 * xp + c0 - κ * b' = 0
    · refine ⟨-b', by rw [neg_sq]; exact hb', ?_⟩
      intro h'
      have e : 2 * κ * b' = 0 := by linear_combination h' - h
      exact mul_ne_zero (mul_ne_zero two_ne_zero hκ0) hb'0 e
    · exact ⟨b', hb', h⟩
  obtain ⟨pt, hβv⟩ := P.exists_flowPoint_branch hβa hb₀ hns
  have hC' := pt.v_const
  -- smoothness and units
  have hβs : ∀ n, Sm pt.v P.d n β := fun n =>
    Sm.sqrt pt.v_two hC' hβa (pt.sm_aeval Bq n) (pt.v_aeval_eq_one hBx)
  have hβ1 : pt.v β = 1 := val_eq_one_of_sq hβa (pt.v_aeval_eq_one hBx)
  have hCs : ∀ n, Sm pt.v P.d n Cc := fun n => by
    rw [hCeq]; exact (pt.sm_aeval _ n).sub ((Sm.const hC' κ n).mul (hβs n))
  have hC1 : pt.v Cc = 1 := by
    obtain ⟨Q, hQ⟩ := pt.aeval_eq_const_add (aff c1 c0)
    have e : Cc = algebraMap C F (c1 * xp + c0 - κ * b₀) +
        (pt.t * aeval P.ξ Q - algebraMap C F κ * (β - algebraMap C F b₀)) := by
      rw [hCeq, hQ, eval_aff]; simp only [map_sub, map_add, map_mul]; ring
    have hsmall : pt.v (pt.t * aeval P.ξ Q - algebraMap C F κ * (β - algebraMap C F b₀)) <
        pt.v (algebraMap C F (c1 * xp + c0 - κ * b₀)) := by
      rw [pt.v_const_eq_one hval]
      refine Valuation.map_sub_lt _ (pt.v_t_mul_lt (pt.v_aeval_le Q)) ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' (hC' κ) le_rfl) (by rw [one_mul]; exact hβv)
    rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, pt.v_const_eq_one hval]
  obtain ⟨u, hu⟩ : ∃ u : F, u = algebraMap C F a * Cc := ⟨_, rfl⟩
  have hpt : p = algebraMap C F a * pt.t := by
    have hb : b = -(a * xp) := by linear_combination hxp
    rw [hpa, aeval_aff, hb]; unfold FlowPoint.t; simp only [map_neg, map_mul]; ring
  have hρ : γ₂ ^ 2 = pt.t ^ 1 * u := by rw [hγ₂, hpt, hu]; ring
  have hρ' : γ₂ ^ 2 = pt.t * u := by rw [hρ, pow_one]
  have hus : ∀ n, Sm pt.v P.d n u := fun n => by
    rw [hu]; exact (Sm.const hC' a n).mul (hCs n)
  have hu1 : pt.v u = 1 := by rw [hu, map_mul, pt.v_const_eq_one ha, hC1, one_mul]
  obtain ⟨⟨w, hw, Ha⟩, -⟩ := pt.pole_term 1 (hβs 3) hβ1 (hus 3) hu1 hρ n₂
  have hq1 : pt.v q = 1 := by rw [hqa]; exact pt.v_aeval_eq_one (by rw [eval_aff]; exact qp)
  have hqs : ∀ n, Sm pt.v P.d n q := fun n => by rw [hqa]; exact pt.sm_aeval _ n
  have hqC1 : pt.v (q * Cc) = 1 := by rw [map_mul, hq1, hC1, one_mul]
  have hγ₃s : ∀ n, Sm pt.v P.d n γ₃ := fun n =>
    Sm.sqrt pt.v_two hC' hγ₃ ((hqs n).mul (hCs n)) hqC1
  have hγ₃1 : pt.v γ₃ = 1 := val_eq_one_of_sq hγ₃ hqC1
  have hD3b : pt.v (P.d (P.d (P.d (β ^ 3 * γ₃⁻¹)))) ≤ 1 :=
    ((((hβs 3).pow hC' 3).mul ((hγ₃s 3).inv hγ₃1))).2.2.2
  have hDgb : pt.v (P.d (Cc⁻¹ * γ₃⁻¹)) ≤ 1 :=
    (((hCs 1).inv hC1).mul ((hγ₃s 1).inv hγ₃1)).2
  have hlamt : pt.v (algebraMap C F lam * β⁻¹ ^ 3 * P.d B) ≤ 1 := by
    rw [hdB]
    exact ((Sm.const hC' lam 0).mul ((Sm.inv (hβs 0) hβ1).pow hC' 3)).mul (Sm.const hC' s 0)
  have hγ₂v : pt.v γ₂ ≤ 1 := by
    have h2 : pt.v γ₂ ^ 2 ≤ 1 := by
      rw [← map_pow, hρ', map_mul, hu1, mul_one]; exact pt.v_t.le
    exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).mp h2
  -- the logarithmic derivative of `Cc⁻¹ γ₂⁻¹`
  have hCc0 : Cc ≠ 0 := by rintro h; rw [h, map_zero] at hC1; exact zero_ne_one hC1
  have hu0 : u ≠ 0 := by rintro h; rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have i2 : γ₂ * γ₂⁻¹ = 1 := mul_inv_cancel₀ n₂
  have iu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hγd : 2 * γ₂ * P.d γ₂ = u + pt.t * P.d u := by
    have h := congrArg P.d hρ'
    rw [pow_two, P.d.leibniz, P.d.leibniz, pt.d_t] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  have key : pt.t * γ₂⁻¹ * P.d γ₂ = 1 / 2 + pt.t * P.d u * u⁻¹ / 2 := by
    have e : 2 * (pt.t * u) * (pt.t * γ₂⁻¹ * P.d γ₂ - 1 / 2 - pt.t * P.d u * u⁻¹ / 2) = 0 := by
      linear_combination -2 * pt.t * γ₂⁻¹ * P.d γ₂ * hρ' + 2 * pt.t * γ₂ * P.d γ₂ * i2
        + pt.t * hγd - pt.t ^ 2 * P.d u * iu
    have hne : 2 * (pt.t * u) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero pt.t_ne_zero hu0)
    have := (mul_eq_zero.mp e).resolve_left hne
    linear_combination this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(P.d Cc * Cc⁻¹) - P.d u * u⁻¹ / 2 := ⟨_, rfl⟩
  have hhv : pt.v h ≤ 1 := by
    rw [hh]
    have h2s : Sm pt.v P.d 0 (2 : F) := pt.v_two.le
    exact (((hCs 1).2.mul (Sm.inv (hCs 0) hC1)).neg).sub
      (Sm.div ((hus 1).2.mul (Sm.inv (hus 0) hu1)) h2s pt.v_two)
  have Hg : pt.t * P.d (Cc⁻¹ * γ₂⁻¹) = (-1 / 2 + pt.t * h) * (Cc⁻¹ * γ₂⁻¹) := by
    rw [P.d.leibniz, P.d.leibniz_inv, P.d.leibniz_inv, hh]
    simp only [smul_eq_mul]
    linear_combination (-(Cc⁻¹ * γ₂⁻¹)) * key
  -- assemble
  obtain ⟨D3a, hD3a⟩ : ∃ x : F, x = P.d (P.d (P.d (β ^ 3 * γ₂⁻¹))) := ⟨_, rfl⟩
  obtain ⟨D3b, hD3b'⟩ : ∃ x : F, x = P.d (P.d (P.d (β ^ 3 * γ₃⁻¹))) := ⟨_, rfl⟩
  obtain ⟨Dga, hDga⟩ : ∃ x : F, x = P.d (Cc⁻¹ * γ₂⁻¹) := ⟨_, rfl⟩
  obtain ⟨Dgb, hDgb'⟩ : ∃ x : F, x = P.d (Cc⁻¹ * γ₃⁻¹) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : F, x = algebraMap C F lam * β⁻¹ ^ 3 * P.d B := ⟨_, rfl⟩
  have E : algebraMap C F k₁ * D3a + algebraMap C F k₁ * D3b =
      algebraMap C F k₂ * (Dga + Dgb) + T := by
    simp only [mul_add, dk, map_add] at hid
    rw [hD3a, hD3b', hDga, hDgb', hT]
    linear_combination hid
  rw [← hD3a] at Ha
  rw [← hDga] at Hg
  rw [← hD3b'] at hD3b
  rw [← hDgb'] at hDgb
  rw [← hT] at hlamt
  obtain ⟨pc, hpc⟩ : ∃ pc : C, pc = FlowPoint.poleConst 1 := ⟨_, rfl⟩
  have hpc0 : pc ≠ 0 := by rw [hpc]; exact FlowPoint.poleConst_ne_zero one_pos
  rw [← hpc] at Ha
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = -(algebraMap C F k₁ * w * β ^ 3)
      + γ₂ * pt.t ^ 2 * (-(algebraMap C F k₁ * D3b) + algebraMap C F k₂ * Dgb + T)
      + algebraMap C F k₂ * pt.t * (-1 / 2 + pt.t * h) * Cc⁻¹ := ⟨_, rfl⟩
  have hX : algebraMap C F k₁ * algebraMap C F pc * β ^ 3 = pt.t * Y := by
    rw [hY]
    linear_combination γ₂ * pt.t ^ 3 * E - algebraMap C F k₁ * γ₂ * Ha
      + algebraMap C F k₂ * pt.t ^ 2 * γ₂ * Hg
      - (algebraMap C F k₁ * (algebraMap C F pc + pt.t * w) * β ^ 3
        - algebraMap C F k₂ * pt.t ^ 2 * (-1 / 2 + pt.t * h) * Cc⁻¹) * i2
  have hYv : pt.v Y ≤ 1 := by
    rw [hY]
    have s0 : ∀ k : C, Sm pt.v P.d 0 (algebraMap C F k) := fun k => hC' k
    have st : Sm pt.v P.d 0 pt.t := pt.v_t.le
    have sγ : Sm pt.v P.d 0 γ₂ := hγ₂v
    have sw : Sm pt.v P.d 0 w := hw
    have sβ : Sm pt.v P.d 0 (β ^ 3) := (hβs 0).pow hC' 3
    have sh : Sm pt.v P.d 0 h := hhv
    have s3b : Sm pt.v P.d 0 D3b := hD3b
    have sgb : Sm pt.v P.d 0 Dgb := hDgb
    have sT : Sm pt.v P.d 0 T := hlamt
    have sC : Sm pt.v P.d 0 Cc⁻¹ := Sm.inv (hCs 0) hC1
    have shalf : Sm pt.v P.d 0 (-1 / 2 : F) := by
      have h1 : Sm pt.v P.d 0 (-1 : F) := by
        have : (-1 : F) = algebraMap C F (-1) := by simp
        rw [this]; exact hC' _
      exact Sm.div h1 (pt.v_two.le : Sm pt.v P.d 0 (2 : F)) pt.v_two
    exact ((((s0 k₁).mul sw).mul sβ).neg.add
      ((sγ.mul (st.pow hC' 2)).mul ((((s0 k₁).mul s3b).neg.add ((s0 k₂).mul sgb)).add sT))).add
      ((((s0 k₂).mul st).mul (shalf.add (st.mul sh))).mul sC)
  have hv1 : pt.v (algebraMap C F k₁ * algebraMap C F pc * β ^ 3) = 1 := by
    rw [map_mul, map_mul, map_pow, hβ1, one_pow, mul_one, pt.v_const_eq_one hk₁,
      pt.v_const_eq_one hpc0, one_mul]
  have hv2 : pt.v (pt.t * Y) < 1 := pt.v_t_mul_lt hYv
  rw [hX] at hv1
  exact (ne_of_lt hv2) hv1

/-! ## The combined statement -/

/-- **Section 4.16-4.17: an attached nontrue triangle is not tangential**, with a concrete list
of leading-coefficient cases. Same conclusion as `attached_pattern_excluded` (the hypothesis `hC`
of `no_complementary_pole` at `mP = eqMask P`, `mM = eqMask M`). `hred` is the series-level
reduction of Section 4.16; the only exclusions left as hypotheses are `hcrit` (Section 4.17, the
critical four-edge system) and `hstar` (Section 4.10, `CriticalStarExclusion`, used for the
sub-case `δ = 0`, `s > 3t`). -/
theorem attached_pattern_excluded_open [IsAlgClosed C] (P : FlowCoeff C F)
    (mP mM : Fin 6 → Bool)
    (hred : PatternC mP mM → AttachedCase P ∨ AttachedAffineTriangle P ∨
      AttachedEqualGeneric P ∨ AttachedCritical P ∨ AttachedSelfLow P ∨ AttachedIncident P ∨
      AttachedComplHigh P ∨ AttachedComplLog P ∨ AttachedCriticalStar P)
    (hcrit : AttachedCritical P → False) (hstar : CriticalStarExclusion P) :
    PatternC mP mM → False := by
  intro hC
  rcases hred hC with h | h | h | h | h | h | h | h | h
  · exact attachedCase_false P h
  · exact h.false
  · exact h.false
  · exact hcrit h
  · exact h.false
  · exact h.false
  · exact h.false
  · exact h.false
  · exact AttachedCriticalStar.false_of_criticalStarExclusion hstar h

end AttachedLog

end DimTwoTangent
end Saari.EqualMass
