import Saari.EqualMassDimTwo.TangentSeriesModel
import Saari.EqualMassDimTwo.TangentInfinite
import Saari.EqualMassDimTwo.TangentInfiniteStarPos

/-!
# Equal-Mass (`no_dim_two`): series-level layer of the star of poles (`0 sorry`)

`saari_equal_mass.tex` Section 4.9 (`sec:d2-tangent-star`), at the level of power series in the divisor
coordinate `z` of a tangential flow box (`D = psD d`, `D z = 0`).

* `StarNewton`, `StarCore P a b`: the divided internal triangle of a star of three maximal poles:
  centred divided columns `PP, MM` (`X_i⁺ = z^{-2n} PP_i`, `X_i⁻ = z^{2s+2n} MM_i`), reciprocal
  divided lengths `s` (`r_ij = z^s / s_ij`), potential `∑ s = O(z)`, and the divided Newton
  equations `z^a D² W = z^b (centred Newtonian matrix with weights s³) W + O(z^{b+1})`
  (`2m - 3s = b - a`).
* `StarCore.false_of_neg` (`δ < 0`), `StarCore.ratio_const_of_pos` (`δ > 0`),
  `StarCore.ratio_const_of_crit` (`δ = 0`, given `CriticalStarExclusion` and the leading kinetic
  identity): the hypotheses of `star_delta_neg`, `star_delta_pos`,
  `star_critical_plus_ratio_const` are DERIVED from the core; in every case the leading centred
  plus column is a constant vector times one function (`StarCore.centered_const`).
* `no_complementary_pole_infinite'`: `no_complementary_pole_infinite` with `hStar` weakened to the
  case actually treated in the TeX (a star of maximal poles TOGETHER WITH two adjacent zeros).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section StarCore

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- Divided Newton equations of a centred triple: weights `s 0 ↔ {0,1}`, `s 1 ↔ {0,2}`,
`s 2 ↔ {1,2}`; `z^a D² W_i = z^b (force)_i + O(z^{b+1})`. -/
def StarNewton (d : Derivation C F F) (a b : ℕ) (s W : Fin 3 → PowerSeries F) : Prop :=
  (∃ E : PowerSeries F, z ^ a * psD d (psD d (W 0)) =
    z ^ b * (s 0 ^ 3 * (W 1 - W 0) + s 1 ^ 3 * (W 2 - W 0)) + z ^ (b + 1) * E) ∧
  (∃ E : PowerSeries F, z ^ a * psD d (psD d (W 1)) =
    z ^ b * (s 0 ^ 3 * (W 0 - W 1) + s 2 ^ 3 * (W 2 - W 1)) + z ^ (b + 1) * E) ∧
  (∃ E : PowerSeries F, z ^ a * psD d (psD d (W 2)) =
    z ^ b * (s 1 ^ 3 * (W 0 - W 2) + s 2 ^ 3 * (W 1 - W 2)) + z ^ (b + 1) * E)

omit [CharZero C] in
private lemma ev_newton (d : Derivation C F F) {a b : ℕ} {W0 G E : PowerSeries F}
    (h : z ^ a * psD d (psD d W0) = z ^ b * G + z ^ (b + 1) * E) :
    (0 : F) ^ a * d (d (ev W0)) = (0 : F) ^ b * ev G := by
  have h' := congrArg ev h
  simpa [map_add, map_mul, map_pow, constantCoeff_psD] using h'

omit [CharZero C] in
/-- `δ < 0`: the leading force vanishes. -/
theorem StarNewton.ev_neg {d : Derivation C F F} {a : ℕ} {s W : Fin 3 → PowerSeries F}
    (h : StarNewton d a 0 s W) (ha : 0 < a) :
    ev (s 0) ^ 3 * (ev (W 1) - ev (W 0)) + ev (s 1) ^ 3 * (ev (W 2) - ev (W 0)) = 0 ∧
    ev (s 0) ^ 3 * (ev (W 0) - ev (W 1)) + ev (s 2) ^ 3 * (ev (W 2) - ev (W 1)) = 0 ∧
    ev (s 1) ^ 3 * (ev (W 0) - ev (W 2)) + ev (s 2) ^ 3 * (ev (W 1) - ev (W 2)) = 0 := by
  obtain ⟨⟨E0, h0⟩, ⟨E1, h1⟩, ⟨E2, h2⟩⟩ := h
  have e0 := ev_newton d h0
  have e1 := ev_newton d h1
  have e2 := ev_newton d h2
  rw [zero_pow (by omega : a ≠ 0), zero_mul, pow_zero, one_mul] at e0 e1 e2
  simp only [map_add, map_mul, map_pow, map_sub] at e0 e1 e2
  exact ⟨e0.symm, e1.symm, e2.symm⟩

omit [CharZero C] in
/-- `δ > 0`: the leading column is affine in fast time. -/
theorem StarNewton.ev_pos {d : Derivation C F F} {b : ℕ} {s W : Fin 3 → PowerSeries F}
    (h : StarNewton d 0 b s W) (hb : 0 < b) :
    d (d (ev (W 0))) = 0 ∧ d (d (ev (W 1))) = 0 ∧ d (d (ev (W 2))) = 0 := by
  obtain ⟨⟨E0, h0⟩, ⟨E1, h1⟩, ⟨E2, h2⟩⟩ := h
  have e0 := ev_newton d h0
  have e1 := ev_newton d h1
  have e2 := ev_newton d h2
  rw [zero_pow (by omega : b ≠ 0), zero_mul, pow_zero, one_mul] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

omit [CharZero C] in
/-- `δ = 0`: the leading column solves the three-body system with weights `σ³ = β⁻³`. -/
theorem StarNewton.ev_crit {d : Derivation C F F} {s W : Fin 3 → PowerSeries F}
    (h : StarNewton d 0 0 s W) :
    d (d (ev (W 0))) =
      ev (s 0) ^ 3 * (ev (W 1) - ev (W 0)) + ev (s 1) ^ 3 * (ev (W 2) - ev (W 0)) ∧
    d (d (ev (W 1))) =
      ev (s 0) ^ 3 * (ev (W 0) - ev (W 1)) + ev (s 2) ^ 3 * (ev (W 2) - ev (W 1)) ∧
    d (d (ev (W 2))) =
      ev (s 1) ^ 3 * (ev (W 0) - ev (W 2)) + ev (s 2) ^ 3 * (ev (W 1) - ev (W 2)) := by
  obtain ⟨⟨E0, h0⟩, ⟨E1, h1⟩, ⟨E2, h2⟩⟩ := h
  have e0 := ev_newton d h0
  have e1 := ev_newton d h1
  have e2 := ev_newton d h2
  rw [pow_zero, one_mul, one_mul] at e0 e1 e2
  simp only [map_add, map_mul, map_pow, map_sub] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-- **Divided internal triangle at a star of three maximal poles** (Section 4.9, `sec:d2-tangent-star`).
Triangle bodies `0,1,2`; `PP i = z^{2n} X_i⁺`, `MM i = z^{-(2s+2n)} X_i⁻` the divided centred
circular columns in the inertial frame; `s 0, s 1, s 2` the reciprocals of the divided signed
lengths `b₀₁, b₀₂, b₁₂` (`r_ij = z^s b_ij`); `2m - 3s = b - a` with `a = 0` or `b = 0`. -/
structure StarCore (P : FlowCoeff C F) (a b : ℕ) where
  PP : Fin 3 → PowerSeries F
  MM : Fin 3 → PowerSeries F
  s : Fin 3 → PowerSeries F
  hP_sum : PP 0 + PP 1 + PP 2 = 0
  hM_sum : MM 0 + MM 1 + MM 2 = 0
  hs0 : s 0 ^ 2 * ((PP 0 - PP 1) * (MM 0 - MM 1)) = 1
  hs1 : s 1 ^ 2 * ((PP 0 - PP 2) * (MM 0 - MM 2)) = 1
  hs2 : s 2 ^ 2 * ((PP 1 - PP 2) * (MM 1 - MM 2)) = 1
  /-- potential: `z^{-s} ∑ s_e + (exterior, order ≥ n) = U`, `s ≥ 1`. -/
  hpot : ∃ V : PowerSeries F, s 0 + s 1 + s 2 = z * V
  hNP : StarNewton P.d a b s PP
  hNM : StarNewton P.d a b s MM

namespace StarCore

variable {P : FlowCoeff C F} {a b : ℕ} (K : StarCore P a b)

/-- leading divided centred plus column. -/
noncomputable def Pc (i : Fin 3) : F := ev (K.PP i)
/-- leading divided centred minus column. -/
noncomputable def Mc (i : Fin 3) : F := ev (K.MM i)
/-- leading divided signed lengths `β₀₁, β₀₂, β₁₂`. -/
noncomputable def β (i : Fin 3) : F := (ev (K.s i))⁻¹

omit [CharZero C] in
theorem sum_Pc : K.Pc 0 + K.Pc 1 + K.Pc 2 = 0 := by
  have h := congrArg ev K.hP_sum
  simpa [Pc] using h

omit [CharZero C] in
theorem sum_Mc : K.Mc 0 + K.Mc 1 + K.Mc 2 = 0 := by
  have h := congrArg ev K.hM_sum
  simpa [Mc] using h

omit [CharZero C] in
theorem β_sq : (K.β 0 ≠ 0 ∧ K.β 0 ^ 2 = (K.Pc 0 - K.Pc 1) * (K.Mc 0 - K.Mc 1)) ∧
    (K.β 1 ≠ 0 ∧ K.β 1 ^ 2 = (K.Pc 0 - K.Pc 2) * (K.Mc 0 - K.Mc 2)) ∧
    (K.β 2 ≠ 0 ∧ K.β 2 ^ 2 = (K.Pc 1 - K.Pc 2) * (K.Mc 1 - K.Mc 2)) := by
  have h0 := congrArg ev K.hs0
  have h1 := congrArg ev K.hs1
  have h2 := congrArg ev K.hs2
  simp only [map_mul, map_pow, map_sub, map_one] at h0 h1 h2
  exact ⟨inv_sq_of_mul h0, inv_sq_of_mul h1, inv_sq_of_mul h2⟩

omit [CharZero C] in
theorem inv_β (i : Fin 3) : (K.β i)⁻¹ = ev (K.s i) := inv_inv _

omit [CharZero C] in
/-- **zero leading signed potential** of the divided triangle. -/
theorem pot : (K.β 0)⁻¹ + (K.β 1)⁻¹ + (K.β 2)⁻¹ = 0 := by
  obtain ⟨V, hV⟩ := K.hpot
  have h := congrArg ev hV
  simp only [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul] at h
  rw [K.inv_β, K.inv_β, K.inv_β]; exact h

/-- **Section 4.9, `δ < 0` is impossible** (Section `sec:d2-tangent-star`), from the series-level core. -/
theorem false_of_neg (K : StarCore P a 0) (ha : 0 < a) : False := by
  obtain ⟨⟨n0, s0⟩, ⟨n1, s1⟩, ⟨n2, s2⟩⟩ := K.β_sq
  obtain ⟨p0, p1, -⟩ := K.hNP.ev_neg ha
  obtain ⟨m0, -, -⟩ := K.hNM.ev_neg ha
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  refine star_delta_neg (p := K.Pc 0 - K.Pc 1) (q := K.Pc 0 - K.Pc 2) (m := K.Mc 0 - K.Mc 1)
    (n := K.Mc 0 - K.Mc 2) s0 s1 (by rw [s2]; ring) n0 n1 n2 ?_ ?_ ?_
  · rw [K.inv_β, K.inv_β]; unfold Pc; linear_combination -p0
  · rw [K.inv_β, K.inv_β]; unfold Pc; linear_combination -p1
  · rw [K.inv_β, K.inv_β]; unfold Mc; linear_combination -m0

/-- **Section 4.9, `δ > 0`** (Section `sec:d2-tangent-star`): the leading plus differences have constant
ratios, from the series-level core. -/
theorem ratio_const_of_pos (K : StarCore P 0 b) (hb : 0 < b) :
    P.d ((K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1)) = 0 := by
  obtain ⟨⟨n0, s0⟩, ⟨n1, s1⟩, ⟨n2, s2⟩⟩ := K.β_sq
  obtain ⟨p0, p1, p2⟩ := K.hNP.ev_pos hb
  obtain ⟨m0, m1, m2⟩ := K.hNM.ev_pos hb
  have hpot := K.pot
  have key := star_delta_pos P (p₀ := K.Pc 0 - K.Pc 1) (p₁ := K.Pc 1 - K.Pc 2)
    (p₂ := K.Pc 2 - K.Pc 0) (m₀ := K.Mc 0 - K.Mc 1) (m₁ := K.Mc 1 - K.Mc 2)
    (m₂ := K.Mc 2 - K.Mc 0) (b₀ := K.β 0) (b₁ := K.β 2) (b₂ := K.β 1)
    (by simp only [map_sub, Pc]; rw [p0, p1, sub_zero])
    (by simp only [map_sub, Pc]; rw [p1, p2, sub_zero])
    (by simp only [map_sub, Pc]; rw [p2, p0, sub_zero])
    (by simp only [map_sub, Mc]; rw [m0, m1, sub_zero])
    (by simp only [map_sub, Mc]; rw [m1, m2, sub_zero])
    (by simp only [map_sub, Mc]; rw [m2, m0, sub_zero])
    n0 n2 n1 s0 s2 (by rw [s1]; ring) (by ring) (by ring) (by linear_combination hpot)
  have e : (K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1) = -((K.Pc 2 - K.Pc 0) / (K.Pc 0 - K.Pc 1)) := by
    rw [← neg_div]; ring
  rw [e, map_neg, key.2, neg_zero]

/-- **Section 4.9-4.10, `δ = 0`**: the hypotheses of `star_critical_plus_ratio_const` (critical
three-body system with force constant `1`, zero signed potential, zero kinetic product) are
derived from the core; `hkin` is the order-`2s` coefficient of the kinetic equation (see
`TangentPoleModel.kinetic`). `CriticalStarExclusion` (Section 4.10) remains a hypothesis. -/
theorem ratio_const_of_crit (K : StarCore P 0 0) (hE : CriticalStarExclusion P)
    (hkin : ∃ V : PowerSeries F, psD P.d (K.PP 0) * psD P.d (K.MM 0) +
      psD P.d (K.PP 1) * psD P.d (K.MM 1) + psD P.d (K.PP 2) * psD P.d (K.MM 2) = z * V) :
    P.d ((K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1)) = 0 := by
  obtain ⟨⟨n0, s0⟩, ⟨n1, s1⟩, ⟨n2, s2⟩⟩ := K.β_sq
  obtain ⟨p0, p1, p2⟩ := K.hNP.ev_crit
  obtain ⟨m0, m1, m2⟩ := K.hNM.ev_crit
  obtain ⟨V, hV⟩ := hkin
  have hk := congrArg ev hV
  simp only [map_add, map_mul, constantCoeff_psD, PowerSeries.constantCoeff_X, zero_mul] at hk
  refine star_critical_plus_ratio_const P hE K.Pc K.Mc (K.β 0) (K.β 1) (K.β 2) 1 one_ne_zero
    n0 n1 n2 s0 s1 s2 K.sum_Pc K.sum_Mc ?_ hk K.pot
  rintro W (rfl | rfl)
  · rw [K.inv_β, K.inv_β, K.inv_β, map_one]
    refine ⟨?_, ?_, ?_⟩
    · unfold Pc; rw [p0]; ring
    · unfold Pc; rw [p1]; ring
    · unfold Pc; rw [p2]; ring
  · rw [K.inv_β, K.inv_β, K.inv_β, map_one]
    refine ⟨?_, ?_, ?_⟩
    · unfold Mc; rw [m0]; ring
    · unfold Mc; rw [m1]; ring
    · unfold Mc; rw [m2]; ring

/-- A constant ratio of the plus differences makes the centred plus column a constant vector times
one function: the leading star squares (proportional to `Pc i`) have constant ratios. -/
theorem centered_const (K : StarCore P a b)
    (h : P.d ((K.Pc 0 - K.Pc 2) / (K.Pc 0 - K.Pc 1)) = 0) :
    ∃ (u : F) (c : Fin 3 → C), u ≠ 0 ∧ ∀ i, K.Pc i = algebraMap C F (c i) * u := by
  obtain ⟨⟨n0, s0⟩, -, -⟩ := K.β_sq
  have hu : K.Pc 0 - K.Pc 1 ≠ 0 := by
    intro h0; apply n0; apply pow_eq_zero_iff (two_ne_zero) |>.mp; rw [s0, h0, zero_mul]
  obtain ⟨r, hr⟩ := P.const _ h
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  have h3C : (3 : C) ≠ 0 := by norm_num
  have e1 : K.Pc 0 - K.Pc 2 = algebraMap C F r * (K.Pc 0 - K.Pc 1) := by
    rw [hr]; field_simp

  have hs := K.sum_Pc
  have m3 : algebraMap C F 3 = 3 := map_ofNat _ 3
  refine ⟨K.Pc 0 - K.Pc 1, ![(1 + r) / 3, (r - 2) / 3, (1 - 2 * r) / 3], hu, fun i => ?_⟩
  have hdiv : ∀ x : C, algebraMap C F (x / 3) = algebraMap C F x / 3 := fun x => by
    rw [map_div₀, m3]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [hdiv, map_add, map_one]; field_simp; linear_combination hs + e1
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hdiv, map_sub, map_ofNat]; field_simp; linear_combination hs + e1
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hdiv, map_sub, map_mul, map_one, map_ofNat]; field_simp; linear_combination hs - 2 * e1

end StarCore

end StarCore

/-! ## The corrected combined statement at shape infinity -/

section Main

variable {C L F : Type*} [Field C] [CharZero C] [Field L] [Field F] [Algebra C L] [Algebra C F]
  {X : Derivation C L L}

/-- **`no_complementary_pole_infinite` with the star hypothesis in the form the TeX proves**.
Sections 4.9-4.10 exclude a star of three maximal poles only when the opposite triangle carries
zeros (Section `sec:d2-tangent-star`; the zeros come from the pole of a complementary potential, Section `sec:d2-forced-tangency`).
`hStar'` therefore receives, besides the star, the two adjacent vanishing distances. A star of
poles whose triangle has no zero gives no pole of any `C_j` and is not excluded by the paper. -/
theorem no_complementary_pole_infinite' (FB : TangentFlowBox C F X) (r : Fin 6 → L)
    (hr0 : ∀ e, r e ≠ 0) (U : C) (hU : ∑ e, (r e)⁻¹ = algebraMap C L U)
    (I₀ : C) (hI : ∑ e, r e ^ 2 = algebraMap C L I₀)
    (hgram : gramExpr (fun e => r e ^ 2) = 0)
    (N : ℤ) (hN : N < 0) (hmin : ∀ e, N ≤ (FB.emb (r e)).order)
    (hcurve : ∃ e f, (FB.emb (r f)).coeff N ≠ 0 ∧
      FB.d ((FB.emb (r e)).coeff N / (FB.emb (r f)).coeff N) ≠ 0)
    (hStar' : (∃ v : Fin 4, ∀ e, (FB.emb (r e)).order = N ↔
      (v = (sqDistPair e).1 ∨ v = (sqDistPair e).2)) →
      (∃ f g : Fin 6, f ≠ g ∧ f ≠ compEdge g ∧ 0 < (FB.emb (r f)).order ∧
        0 < (FB.emb (r g)).order) → False)
    (hFourAdj : ∀ f g : Fin 6, f ≠ g → f ≠ compEdge g → 0 < (FB.emb (r f)).order →
      0 < (FB.emb (r g)).order → (∀ e, e ≠ f → e ≠ g → (FB.emb (r e)).order = N) → False)
    (e : Fin 6) : 0 ≤ (FB.emb ((r e)⁻¹ + (r (compEdge e))⁻¹)).orderTop := by
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨f, hfe, hfc, hfz⟩ : ∃ f, f ≠ e ∧ f ≠ compEdge e ∧ (FB.emb (r f)⁻¹).orderTop < 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd (no_pole_of_others_regular FB r U hU e fun f h1 h2 => hcon f h1 h2)
      (not_le.mpr hneg)
  obtain ⟨g, hg, hgz⟩ : ∃ g, (g = e ∨ g = compEdge e) ∧ (FB.emb (r g)⁻¹).orderTop < 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon e (Or.inl rfl)
    have h2 := hcon (compEdge e) (Or.inr rfl)
    rw [map_add] at hneg
    exact absurd (orderTop_add_nonneg h1 h2) (not_le.mpr hneg)
  have hfg : f ≠ g := by rcases hg with rfl | rfl <;> assumption
  have hfgc : f ≠ compEdge g := by
    rcases hg with rfl | rfl
    · exact hfc
    · rw [compEdge_compEdge]; exact hfe
  have hpos : ∀ x : Fin 6, (FB.emb (r x)⁻¹).orderTop < 0 → 0 < (FB.emb (r x)).order := by
    intro x hx
    have hne : FB.emb (r x) ≠ 0 := (_root_.map_ne_zero FB.emb).mpr (hr0 x)
    rw [map_inv₀, ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hne),
      (order_inv_laurent hne).1] at hx
    have : -(FB.emb (r x)).order < 0 := by exact_mod_cast hx
    omega
  have hf0 := hpos f hfz
  have hg0 := hpos g hgz
  rcases infinite_shape_cases FB r hr0 I₀ hI hgram N hN hmin hcurve with hs | h4
  · exact hStar' hs ⟨f, g, hfg, hfgc, hf0, hg0⟩
  · refine hFourAdj f g hfg hfgc hf0 hg0 fun x hxf hxg => ?_
    have := mask_four (m := fun e => decide ((FB.emb (r e)).order = N)) hfg
      (decide_eq_false (by omega)) (decide_eq_false (by omega)) h4 x hxf hxg
    exact of_decide_eq_true this

end Main

end DimTwoTangent
end Saari.EqualMass
