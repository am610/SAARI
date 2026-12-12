import Saari.EqualMassDimTwo.TangentAttached
import Saari.EqualMassDimTwo.TangentPath
import Saari.EqualMassDimTwo.TangentPoint
import Saari.EqualMassDimTwo.TangentInfiniteStarPos

/-!
# Equal-Mass (`no_dim_two`): attached nontrue triangle, open cases (`0 sorry`)

`saari_equal_mass.tex` Section 4.16 (`sec:d2-tangent-attached`) at the level of leading coefficients in a
flow box `P : FlowCoeff C F`. This module excludes the terminal cases that
`Saari.EqualMassDimTwo.TangentAttached.lean` left open or put into the placeholder `Other`:

* `AttachedAffineTriangle.false` (Section `sec:d2-tangent-attached`);
* `AttachedEqualGeneric.false` (Section `sec:d2-tangent-attached`), via the field-theoretic lemma
  `four_term_sq_class` (a vanishing sum of four square roots over a subfield: one square class or
  cancellation in two pairs);
* `AttachedIncident.false` (Section `sec:d2-tangent-attached`), `AttachedComplHigh.false` (Section `sec:d2-tangent-attached`), both
  from `one_max_false` (two weaker terms in distinct square classes);
* `AttachedSelfLow.false` (a nonzero self derivative below the potential order);
* (`AttachedComplLog.false`, Section `sec:d2-tangent-attached`, `j = 0`, is in
  `Saari.EqualMassDimTwo.TangentAttachedOrders.lean`);
* `AttachedCriticalStar.false_of_criticalStarExclusion` (Section `sec:d2-tangent-attached`), conditional on the
  named statement `CriticalStarExclusion P` of Section 4.10.

`attached_pattern_excluded_open` (in `Saari.EqualMassDimTwo.TangentAttachedOrders.lean`) is the analogue
of `attached_pattern_excluded` with a concrete disjunction instead of `Other`.

Imports the `Infinite*` chain (for `CriticalStarExclusion`, `star_delta_pos`); that chain cannot
be imported together with `Saari.EqualMassDimTwo.TangentAdjacent` (both declare `adjacent_critical`), so
the few tools needed from the latter are copied here under `_ao` names.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

/-! ## Field theory: vanishing sums of square roots over a subfield -/

section FieldLemmas

variable {L : Type*} [Field L]

/-- One pairing of a four-term cancellation: `ab ∈ K` or `ab = cd`. -/
theorem pair_prod_mem_or_eq (K : Subfield L) (h2 : (2 : L) ≠ 0) {a b c d : L}
    (ha : a ^ 2 ∈ K) (hb : b ^ 2 ∈ K) (hc : c ^ 2 ∈ K) (hd : d ^ 2 ∈ K)
    (hsum : a + b + c + d = 0) : a * b ∈ K ∨ a * b = c * d := by
  have h2K : (2 : L) ∈ K := ofNat_mem K 2
  have h4K : (4 : L) ∈ K := ofNat_mem K 4
  have h8K : (8 : L) ∈ K := ofNat_mem K 8
  have h8 : (8 : L) ≠ 0 := by
    have : (8 : L) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h2
  obtain ⟨s, hs⟩ : ∃ s : L, s = 2 * (a * b) - 2 * (c * d) := ⟨_, rfl⟩
  have hs' : s = c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2 := by
    rw [hs]; linear_combination (a + b - c - d) * hsum
  have hsK : s ∈ K := by
    rw [hs']; exact K.sub_mem (K.sub_mem (K.add_mem hc hd) ha) hb
  have hπ : a * b * c * d ∈ K := by
    have e : a * b * c * d = 8⁻¹ * (4 * (a ^ 2 * b ^ 2) + 4 * (c ^ 2 * d ^ 2) - s ^ 2) := by
      rw [hs]; field_simp; ring
    rw [e]
    exact K.mul_mem (K.inv_mem h8K) (K.sub_mem (K.add_mem (K.mul_mem h4K (K.mul_mem ha hb))
      (K.mul_mem h4K (K.mul_mem hc hd))) (K.pow_mem hsK 2))
  have hst : s * (a * b) ∈ K := by
    have e : s * (a * b) = 2 * (a ^ 2 * b ^ 2) - 2 * (a * b * c * d) := by rw [hs]; ring
    rw [e]; exact K.sub_mem (K.mul_mem h2K (K.mul_mem ha hb)) (K.mul_mem h2K hπ)
  by_cases hs0 : s = 0
  · right
    have e : 2 * (a * b - c * d) = 0 := by rw [← hs0, hs]; ring
    have := (mul_eq_zero.mp e).resolve_left h2
    linear_combination this
  · left
    have e : a * b = s⁻¹ * (s * (a * b)) := by field_simp
    rw [e]; exact K.mul_mem (K.inv_mem hsK) hst

private lemma two_eq_pairs (h2 : (2 : L) ≠ 0) {a b c d : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hsum : a + b + c + d = 0) (h1 : a * b = c * d) (h2' : a * c = b * d) :
    (a + d = 0 ∧ b + c = 0) ∨ (a + b = 0 ∧ c + d = 0) := by
  have e : b * c * ((a - d) * (a + d)) = 0 := by
    linear_combination a * c * h1 + c * d * h2'
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero hb hc)) with h | h
  · right
    have had : a = d := by linear_combination h
    have hbc : b = c := by
      have : a * (b - c) = 0 := by rw [← had] at h1; linear_combination h1
      have := (mul_eq_zero.mp this).resolve_left ha
      linear_combination this
    have e2 : 2 * (a + b) = 0 := by rw [← had, ← hbc] at hsum; linear_combination hsum
    have hab := (mul_eq_zero.mp e2).resolve_left h2
    exact ⟨hab, by rw [← had, ← hbc]; linear_combination hab⟩
  · left
    exact ⟨h, by linear_combination hsum - h⟩

/-- **Four-term cancellation of square roots** (Section `sec:d2-tangent-attached`). If `u₁ + u₂ + u₃ + u₄ = 0`,
all `uᵢ ≠ 0` and all `uᵢ² ∈ K`, then either all ratios lie in `K` (one square class) or the terms
cancel in two pairs. -/
theorem four_term_sq_class (K : Subfield L) (h2 : (2 : L) ≠ 0) {u₁ u₂ u₃ u₄ : L}
    (n₁ : u₁ ≠ 0) (n₂ : u₂ ≠ 0) (n₃ : u₃ ≠ 0) (n₄ : u₄ ≠ 0)
    (h₁ : u₁ ^ 2 ∈ K) (h₂ : u₂ ^ 2 ∈ K) (h₃ : u₃ ^ 2 ∈ K) (h₄ : u₄ ^ 2 ∈ K)
    (hsum : u₁ + u₂ + u₃ + u₄ = 0) :
    (u₂ / u₁ ∈ K ∧ u₃ / u₁ ∈ K ∧ u₄ / u₁ ∈ K) ∨ (u₁ + u₂ = 0 ∧ u₃ + u₄ = 0) ∨
      (u₁ + u₃ = 0 ∧ u₂ + u₄ = 0) ∨ (u₁ + u₄ = 0 ∧ u₂ + u₃ = 0) := by
  have ratio : ∀ {x : L}, u₁ * x ∈ K → x / u₁ ∈ K := by
    intro x hx
    have e : x / u₁ = (u₁ * x) * (u₁ ^ 2)⁻¹ := by field_simp
    rw [e]; exact K.mul_mem hx (K.inv_mem h₁)
  have third : ∀ {x y z : L}, u₁ + x + y + z = 0 → x / u₁ ∈ K → y / u₁ ∈ K → z / u₁ ∈ K := by
    intro x y z hs hx hy
    have e : z / u₁ = -1 - x / u₁ - y / u₁ := by
      field_simp; linear_combination hs
    rw [e]; exact K.sub_mem (K.sub_mem (K.neg_mem K.one_mem) hx) hy
  have P1 := pair_prod_mem_or_eq K h2 h₁ h₂ h₃ h₄ hsum
  have P2 := pair_prod_mem_or_eq K h2 h₁ h₃ h₂ h₄ (by linear_combination hsum)
  have P3 := pair_prod_mem_or_eq K h2 h₁ h₄ h₂ h₃ (by linear_combination hsum)
  rcases P1 with a | a
  · rcases P2 with b | b
    · exact Or.inl ⟨ratio a, ratio b, third hsum (ratio a) (ratio b)⟩
    · rcases P3 with c | c
      · exact Or.inl ⟨ratio a, third (by linear_combination hsum) (ratio a) (ratio c), ratio c⟩
      · rcases two_eq_pairs h2 (a := u₁) (b := u₃) (c := u₄) (d := u₂) n₁ n₃ n₄
          (by linear_combination hsum) (by linear_combination b)
          (by linear_combination c) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr (Or.inl ⟨e1, e2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e1, by linear_combination e2⟩))
  · rcases P2 with b | b
    · rcases P3 with c | c
      · exact Or.inl ⟨third (by linear_combination hsum) (ratio b) (ratio c), ratio b, ratio c⟩
      · rcases two_eq_pairs h2 (a := u₁) (b := u₂) (c := u₄) (d := u₃) n₁ n₂ n₄
          (by linear_combination hsum) (by linear_combination a)
          (by linear_combination c) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))
        · exact Or.inr (Or.inl ⟨e1, by linear_combination e2⟩)
    · rcases two_eq_pairs h2 n₁ n₂ n₃ hsum a b with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨e1, e2⟩))
      · exact Or.inr (Or.inl ⟨e1, e2⟩)

/-- **Three square roots with a linear relation** (Section `sec:d2-tangent-attached`). If `a σ₁ + b σ₂ + c σ₃ = 0`
with `a ≠ 0`, coefficients in `K` and `σᵢ² ∈ K`, then `σ₁` shares the square class of `σ₂` or of
`σ₃`. -/
theorem three_term_sq_class (K : Subfield L) (h2 : (2 : L) ≠ 0) {a b c σ₁ σ₂ σ₃ : L}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (ha0 : a ≠ 0) (n₂ : σ₂ ≠ 0) (n₃ : σ₃ ≠ 0)
    (h₁ : σ₁ ^ 2 ∈ K) (h₂ : σ₂ ^ 2 ∈ K) (h₃ : σ₃ ^ 2 ∈ K)
    (hrel : a * σ₁ + b * σ₂ + c * σ₃ = 0) : σ₁ / σ₂ ∈ K ∨ σ₁ / σ₃ ∈ K := by
  have h2K : (2 : L) ∈ K := ofNat_mem K 2
  by_cases hb0 : b = 0
  · right
    have e : σ₁ / σ₃ = -c / a := by
      field_simp; rw [hb0] at hrel; linear_combination hrel
    rw [e]; exact K.div_mem (K.neg_mem hc) ha
  by_cases hc0 : c = 0
  · left
    have e : σ₁ / σ₂ = -b / a := by
      field_simp; rw [hc0] at hrel; linear_combination hrel
    rw [e]; exact K.div_mem (K.neg_mem hb) ha
  left
  have h23 : σ₂ * σ₃ ∈ K := by
    have e : σ₂ * σ₃ = (a ^ 2 * σ₁ ^ 2 - b ^ 2 * σ₂ ^ 2 - c ^ 2 * σ₃ ^ 2) / (2 * b * c) := by
      field_simp
      linear_combination (-(a * σ₁) + b * σ₂ + c * σ₃) * hrel
    rw [e]
    exact K.div_mem (K.sub_mem (K.sub_mem (K.mul_mem (K.pow_mem ha 2) h₁)
      (K.mul_mem (K.pow_mem hb 2) h₂)) (K.mul_mem (K.pow_mem hc 2) h₃))
      (K.mul_mem (K.mul_mem h2K hb) hc)
  have hk : σ₂ * σ₃ / σ₂ ^ 2 * σ₂ = σ₃ := by field_simp
  have e : σ₁ / σ₂ = -(b + c * (σ₂ * σ₃ / σ₂ ^ 2)) / a := by
    rw [div_eq_iff n₂, div_mul_eq_mul_div, eq_div_iff ha0]
    linear_combination hrel + c * hk
  rw [e]
  exact K.div_mem (K.neg_mem (K.add_mem hb (K.mul_mem hc (K.div_mem h23 h₂)))) ha

end FieldLemmas

/-! ## Tools over the flow box -/

section AttachedOpen

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

omit [CharZero C] in
lemma d_mem_adjoin_ao (P : FlowCoeff C F) :
    ∀ x ∈ IntermediateField.adjoin C {P.ξ}, P.d x ∈ IntermediateField.adjoin C {P.ξ} := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    rw [hx, P.d_ξ]; exact one_mem _
  | algebraMap x => rw [P.d.map_algebraMap]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | inv x hx ihx =>
    rw [P.d.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ihx
  | mul x y hx hy ihx ihy =>
    rw [P.d.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

omit [CharZero C] in
lemma aeval_mem_adjoin_ao (P : FlowCoeff C F) (p : C[X]) :
    aeval P.ξ p ∈ IntermediateField.adjoin C {P.ξ} :=
  (IntermediateField.mem_adjoin_simple_iff C _).mpr ⟨p, 1, by simp⟩

private lemma eval_of_aeval_eq (P : FlowCoeff C F) {f g : C[X]}
    (h : aeval P.ξ f = aeval P.ξ g) (x : C) : f.eval x = g.eval x := by
  rw [P.aeval_xi_injective h]

private lemma quad_coeffs {c2 c1 c0 : C} (h : ∀ x : C, c2 * x ^ 2 + c1 * x + c0 = 0) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have e0 : c0 = 0 := by linear_combination h0
  have e2 : 2 * c2 = 0 := by linear_combination h1 + hm - 2 * h0
  have e1 : 2 * c1 = 0 := by linear_combination h1 - hm
  exact ⟨(mul_eq_zero.mp e2).resolve_left two_ne_zero,
    (mul_eq_zero.mp e1).resolve_left two_ne_zero, e0⟩

omit [CharZero C] in
/-- The frame of Section 4.16: `p = a ξ + b`, `q = p₀ - p`, `q - p` as affine polynomials. -/
lemma attached_frame (P : FlowCoeff C F) {p q : F} {p₀ : C} (hp1 : P.d p ≠ 0)
    (hp2 : P.d (P.d p) = 0) (hq : q = algebraMap C F p₀ - p) :
    ∃ a b : C, a ≠ 0 ∧ p = aeval P.ξ (aff a b) ∧ q = aeval P.ξ (aff (-a) (p₀ - b)) ∧
      q - p = aeval P.ξ (aff (-a - a) (p₀ - b - b)) := by
  obtain ⟨a, b, hab⟩ := P.affine_of_dd_eq_zero hp2
  change p = aeval P.ξ (aff a b) at hab
  have ha : a ≠ 0 := by
    rintro rfl
    apply hp1
    rw [hab, aeval_aff]; simp
  have hqa : q = aeval P.ξ (aff (-a) (p₀ - b)) := by
    rw [hq, hab, aeval_aff, aeval_aff]; simp only [map_neg, map_sub]; ring
  refine ⟨a, b, ha, hab, hqa, ?_⟩
  rw [hqa, hab, aeval_aff, aeval_aff, aeval_aff]; simp only [map_neg, map_sub]; ring

/-- Equal square classes over `C(ξ)`: equal parities of root multiplicities. -/
private lemma parity_of_ratio (P : FlowCoeff C F) {b1 b2 : F} {B1 B2 : C[X]}
    (h1 : b1 ^ 2 = aeval P.ξ B1) (h2 : b2 ^ 2 = aeval P.ξ B2) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hr : b1 / b2 ∈ IntermediateField.adjoin C {P.ξ}) (a : C) :
    Even (B1.rootMultiplicity a + B2.rootMultiplicity a) := by
  obtain ⟨N, D, hND⟩ := (IntermediateField.mem_adjoin_simple_iff C _).mp hr
  have hB1 : B1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact hb1 (pow_eq_zero_iff two_ne_zero |>.mp h1)
  have hB2 : B2 ≠ 0 := by
    rintro rfl
    rw [map_zero] at h2
    exact hb2 (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hD0 : aeval P.ξ D ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hND
    exact div_ne_zero hb1 hb2 hND
  have hN0 : aeval P.ξ N ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hND
    exact div_ne_zero hb1 hb2 hND
  have hDn : D ≠ 0 := by rintro rfl; simp at hD0
  have hNn : N ≠ 0 := by rintro rfl; simp at hN0
  have hpoly : B1 * D ^ 2 = B2 * N ^ 2 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]
    rw [div_eq_div_iff hb2 hD0] at hND
    linear_combination (b1 * aeval P.ξ D + aeval P.ξ N * b2) * hND
  have hm := congrArg (rootMultiplicity a) hpoly
  rw [rootMultiplicity_mul (mul_ne_zero hB1 (pow_ne_zero 2 hDn)),
    rootMultiplicity_mul (mul_ne_zero hB2 (pow_ne_zero 2 hNn)),
    DimTwoTan.rootMultiplicity_pow_eq hDn, DimTwoTan.rootMultiplicity_pow_eq hNn] at hm
  rw [Nat.even_iff]; omega

private lemma par_ratio_aff (P : FlowCoeff C F) {b1 b2 : F} {α₁ γ₁ μ₁ ν₁ α₂ γ₂ μ₂ ν₂ : C}
    (h1 : b1 ^ 2 = aeval P.ξ (aff α₁ γ₁ * aff μ₁ ν₁))
    (h2 : b2 ^ 2 = aeval P.ξ (aff α₂ γ₂ * aff μ₂ ν₂)) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hr : b1 / b2 ∈ IntermediateField.adjoin C {P.ξ}) (a : C) :
    oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₂ γ₂ μ₂ ν₂ a := by
  have hB1 : aff α₁ γ₁ * aff μ₁ ν₁ ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact hb1 (pow_eq_zero_iff two_ne_zero |>.mp h1)
  have hB2 : aff α₂ γ₂ * aff μ₂ ν₂ ≠ 0 := by
    intro h
    rw [h, map_zero] at h2
    exact hb2 (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have ev := parity_of_ratio P h1 h2 hb1 hb2 hr a
  rw [rootMultiplicity_mul hB1, rootMultiplicity_mul hB2,
    rootMultiplicity_aff (left_ne_zero_of_mul hB1), rootMultiplicity_aff (right_ne_zero_of_mul hB1),
    rootMultiplicity_aff (left_ne_zero_of_mul hB2),
    rootMultiplicity_aff (right_ne_zero_of_mul hB2)] at ev
  exact odd_iff_of_even ev

omit [CharZero C] in
/-- **Rigidity of the triangle squares** (Section `sec:d2-tangent-attached`). If the three squares `pA`, `qB`,
`(q-p)(B-A)` have root multiplicities of equal parity everywhere, then `A = α p`, `B = α q`. -/
private lemma triangle_rigid (h2 : (2 : C) ≠ 0) {a b p₀ a1 a0 b1 b0 : C} (ha : a ≠ 0)
    (hp₀ : p₀ ≠ 0)
    (h12 : ∀ x, oddAt a b a1 a0 x ↔ oddAt (-a) (p₀ - b) b1 b0 x)
    (h13 : ∀ x, oddAt a b a1 a0 x ↔ oddAt (-a - a) (p₀ - b - b) (b1 - a1) (b0 - a0) x) :
    ∃ α : C, a1 = α * a ∧ a0 = α * b ∧ b1 = α * (-a) ∧ b0 = α * (p₀ - b) := by
  -- the three roots
  obtain ⟨xp, hxp⟩ : ∃ x : C, a * x + b = 0 := ⟨-b / a, by field_simp; ring⟩
  obtain ⟨xq, hxq⟩ : ∃ x : C, -a * x + (p₀ - b) = 0 := ⟨(p₀ - b) / a, by field_simp; ring⟩
  obtain ⟨xr, hxr⟩ : ∃ x : C, (-a - a) * x + (p₀ - b - b) = 0 :=
    ⟨(p₀ - b - b) / (2 * a), by field_simp; ring⟩
  have qp : -a * xp + (p₀ - b) ≠ 0 := by
    intro h; apply hp₀; linear_combination h + hxp
  have rp : (-a - a) * xp + (p₀ - b - b) ≠ 0 := by
    intro h; apply hp₀; linear_combination h + 2 * hxp
  have pq : a * xq + b ≠ 0 := by
    intro h; apply hp₀; linear_combination h + hxq
  have rq : (-a - a) * xq + (p₀ - b - b) ≠ 0 := by
    intro h; apply hp₀; linear_combination -h + 2 * hxq
  have pr : a * xr + b ≠ 0 := by
    intro h; apply hp₀; linear_combination 2 * h + hxr
  have qr : -a * xr + (p₀ - b) ≠ 0 := by
    intro h; apply hp₀; linear_combination 2 * h - hxr
  have hAp : a1 * xp + a0 = 0 := by
    by_contra hA
    have o1 : oddAt a b a1 a0 xp := Or.inl ⟨hxp, hA⟩
    have o2 := (h12 xp).mp o1
    have o3 := (h13 xp).mp o1
    unfold oddAt at o2 o3
    have e2 : b1 * xp + b0 = 0 := by tauto
    have e3 : (b1 - a1) * xp + (b0 - a0) = 0 := by tauto
    apply hA; linear_combination e2 - e3
  have hBq : b1 * xq + b0 = 0 := by
    by_contra hB
    have o2 : oddAt (-a) (p₀ - b) b1 b0 xq := Or.inl ⟨hxq, hB⟩
    have o1 := (h12 xq).mpr o2
    have o3 := (h13 xq).mp o1
    unfold oddAt at o1 o3
    have e1 : a1 * xq + a0 = 0 := by tauto
    have e3 : (b1 - a1) * xq + (b0 - a0) = 0 := by tauto
    apply hB; linear_combination e1 + e3
  have hDr : (b1 - a1) * xr + (b0 - a0) = 0 := by
    by_contra hD
    have o3 : oddAt (-a - a) (p₀ - b - b) (b1 - a1) (b0 - a0) xr := Or.inl ⟨hxr, hD⟩
    have o1 := (h13 xr).mpr o3
    have o2 := (h12 xr).mp o1
    unfold oddAt at o1 o2
    have e1 : a1 * xr + a0 = 0 := by tauto
    have e2 : b1 * xr + b0 = 0 := by tauto
    apply hD; linear_combination e2 - e1
  have hb : b = -(a * xp) := by linear_combination hxp
  have hxq' : a * xq = p₀ + a * xp := by rw [hb] at hxq; linear_combination -hxq
  have hxr' : 2 * (a * xr) = p₀ + 2 * (a * xp) := by rw [hb] at hxr; linear_combination -hxr
  have ha0 : a * a0 = a1 * b := by rw [hb]; linear_combination a * hAp
  have hb0 : a * b0 = -b1 * (p₀ - b) := by rw [hb]; linear_combination a * hBq - b1 * hxq'
  have hsum : p₀ * (b1 + a1) = 0 := by
    linear_combination -2 * a * hDr + (b1 - a1) * hxr' + 2 * hb0 - 2 * ha0
      + (2 * b1 - 2 * a1) * hxp
  have hb1 : b1 = -a1 := by
    have := (mul_eq_zero.mp hsum).resolve_left hp₀
    linear_combination this
  refine ⟨a1 / a, by field_simp, ?_, ?_, ?_⟩
  · field_simp; linear_combination ha0
  · rw [hb1]; field_simp
  · field_simp; rw [hb1] at hb0; linear_combination hb0

omit [CharZero C] in
private lemma sq_eq_of_inv_add {x y : F} (h : x⁻¹ + y⁻¹ = 0) : x ^ 2 = y ^ 2 := by
  have e : x⁻¹ = (-y)⁻¹ := by rw [inv_neg]; linear_combination h
  rw [inv_injective e]; ring

/-! ## Section `sec:d2-tangent-attached` -/

/-- **Section `sec:d2-tangent-attached`** (smaller attached order, `δ > 0`, `δ + s > 3t`): excluded by the
square-class argument of the star, `star_delta_pos`. -/
theorem AttachedAffineTriangle.false {P : FlowCoeff C F} (H : AttachedAffineTriangle P) :
    False := by
  obtain ⟨p, q, A, B, β₁₂, β₁₃, β₂₃, p₀, hp₀, hp1, hp2, hq, hA, hB, h12, h13, h23, n12, n13,
    n23, hsum⟩ := H
  have hq2 : P.d (P.d q) = 0 := by
    rw [hq, map_sub, map_sub, P.d_algebraMap, hp2, map_zero, sub_zero]
  have hneg : ∀ x : F, P.d (P.d x) = 0 → P.d (P.d (-x)) = 0 := by
    intro x hx; rw [map_neg, map_neg, hx, neg_zero]
  have hsub : ∀ x y : F, P.d (P.d x) = 0 → P.d (P.d y) = 0 → P.d (P.d (x - y)) = 0 := by
    intro x y hx hy; rw [map_sub, map_sub, hx, hy, sub_zero]
  obtain ⟨h1, -⟩ := star_delta_pos P (p₀ := p) (p₁ := -q) (p₂ := q - p) (m₀ := A) (m₁ := -B)
    (m₂ := B - A) hp2 (hneg q hq2) (hsub q p hq2 hp2) hA (hneg B hB) (hsub B A hB hA)
    n12 n13 n23 h12 (by rw [h13]; ring) h23 (by ring) (by ring) hsum
  have hp0 : p ≠ 0 := by rintro rfl; exact hp1 (map_zero _)
  obtain ⟨e, he⟩ := P.const _ h1
  have e1 : (1 - algebraMap C F e) * p = algebraMap C F p₀ := by
    have : -q = algebraMap C F e * p := by rw [he]; field_simp
    rw [hq] at this; linear_combination this
  have e2 := congrArg P.d e1
  rw [P.d.leibniz, smul_eq_mul, smul_eq_mul, map_sub, P.d.map_one_eq_zero, P.d_algebraMap,
    P.d_algebraMap, sub_zero, mul_zero, add_zero] at e2
  have e3 := (mul_eq_zero.mp e2).resolve_right hp1
  rw [e3, zero_mul] at e1
  exact hp₀ ((_root_.map_eq_zero _).mp e1.symm)

/-- **Section `sec:d2-tangent-attached`** (all four orders equal, `δ > 2s`). The four-term reciprocal
cancellation of the divided squares `pA`, `qB`, `(q-p)(B-A)`, `wZ` is impossible. -/
theorem AttachedEqualGeneric.false {P : FlowCoeff C F} (H : AttachedEqualGeneric P) : False := by
  obtain ⟨p, q, A, B, Z, β₁₂, β₁₃, β₂₃, β₁₄, p₀, w, hp₀, hw, hp1, hp2, hq, hA, hB, hZ, h12, h13,
    h23, h14, n12, n13, n23, n14, hsum⟩ := H
  have := FlowCoeff.charZero P
  obtain ⟨a, b, ha, hpa, hqa, hra⟩ := attached_frame P hp1 hp2 hq
  obtain ⟨a1, a0, hAa⟩ := P.affine_of_dd_eq_zero hA
  change A = aeval P.ξ (aff a1 a0) at hAa
  obtain ⟨b1, b0, hBa⟩ := P.affine_of_dd_eq_zero hB
  change B = aeval P.ξ (aff b1 b0) at hBa
  obtain ⟨z1, z0, hZa⟩ := P.affine_of_dd_eq_zero hZ
  change Z = aeval P.ξ (aff z1 z0) at hZa
  have hBA : B - A = aeval P.ξ (aff (b1 - a1) (b0 - a0)) := by
    rw [hBa, hAa, aeval_aff, aeval_aff, aeval_aff]; simp only [map_sub]; ring
  have q12 : β₁₂ ^ 2 = aeval P.ξ (aff a b * aff a1 a0) := by
    rw [map_mul, ← hpa, ← hAa]; exact h12
  have q13 : β₁₃ ^ 2 = aeval P.ξ (aff (-a) (p₀ - b) * aff b1 b0) := by
    rw [map_mul, ← hqa, ← hBa]; exact h13
  have q23 : β₂₃ ^ 2 = aeval P.ξ (aff (-a - a) (p₀ - b - b) * aff (b1 - a1) (b0 - a0)) := by
    rw [map_mul, ← hra, ← hBA]; exact h23
  have q14 : β₁₄ ^ 2 = aeval P.ξ (aff 0 w * aff z1 z0) := by
    rw [map_mul, ← hZa, aeval_aff, map_zero, zero_mul, zero_add]; exact h14
  have hA0 : ¬(a1 = 0 ∧ a0 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply pow_ne_zero 2 n12
    rw [h12, hAa, aff_zero_zero, map_zero, mul_zero]
  have hB0 : ¬(b1 = 0 ∧ b0 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply pow_ne_zero 2 n13
    rw [h13, hBa, aff_zero_zero, map_zero, mul_zero]
  have cancel : ∀ {y : C}, a * y = 0 → y = 0 := fun h => (mul_eq_zero.mp h).resolve_left ha
  have cancel0 : ∀ {y : C}, p₀ * y = 0 → y = 0 := fun h => (mul_eq_zero.mp h).resolve_left hp₀
  obtain ⟨K₀, hK₀⟩ : ∃ K : IntermediateField C F, K = IntermediateField.adjoin C {P.ξ} := ⟨_, rfl⟩
  have hmem : ∀ {β : F} {R : C[X]}, β ^ 2 = aeval P.ξ R → β⁻¹ ^ 2 ∈ K₀.toSubfield := by
    intro β R h
    rw [inv_pow, h]
    exact K₀.inv_mem (by rw [hK₀]; exact aeval_mem_adjoin_ao P R)
  rcases four_term_sq_class K₀.toSubfield two_ne_zero (inv_ne_zero n12) (inv_ne_zero n13)
    (inv_ne_zero n23) (inv_ne_zero n14) (hmem q12) (hmem q13) (hmem q23) (hmem q14) hsum with
    ⟨r2, r3, r4⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- one square class
    have conv : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → y⁻¹ / x⁻¹ ∈ K₀.toSubfield →
        x / y ∈ IntermediateField.adjoin C {P.ξ} := by
      intro x y hx hy h
      have e : x / y = y⁻¹ / x⁻¹ := by field_simp
      rw [e, ← hK₀]; exact h
    have par2 := fun x => par_ratio_aff P q12 q13 n12 n13 (conv n12 n13 r2) x
    have par3 := fun x => par_ratio_aff P q12 q23 n12 n23 (conv n12 n23 r3) x
    have par4 := fun x => par_ratio_aff P q12 q14 n12 n14 (conv n12 n14 r4) x
    obtain ⟨α, f1, f0, g1, g0⟩ := triangle_rigid two_ne_zero ha hp₀ par2 par3
    have hα : α ≠ 0 := by
      rintro rfl
      exact hA0 ⟨by rw [f1, zero_mul], by rw [f0, zero_mul]⟩
    have hz1 : z1 = 0 := by
      by_contra hz
      have hx : z1 * (-z0 / z1) + z0 = 0 := by field_simp; ring
      have o4 : oddAt 0 w z1 z0 (-z0 / z1) := Or.inr ⟨by rw [zero_mul, zero_add]; exact hw, hx⟩
      rcases (par4 _).mpr o4 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · apply k2; rw [f1, f0]; linear_combination α * k1
      · apply k1
        have : α * (a * (-z0 / z1) + b) = 0 := by rw [f1, f0] at k2; linear_combination k2
        exact (mul_eq_zero.mp this).resolve_left hα
    have hαF : algebraMap C F α ≠ 0 := (_root_.map_ne_zero _).mpr hα
    have hp0 : p ≠ 0 := by rintro rfl; exact pow_ne_zero 2 n12 (by rw [h12, zero_mul])
    have hq0 : q ≠ 0 := by rintro rfl; exact pow_ne_zero 2 n13 (by rw [h13, zero_mul])
    have hr0 : q - p ≠ 0 := by
      intro h; exact pow_ne_zero 2 n23 (by rw [h23, h, zero_mul])
    have hAp : A = algebraMap C F α * p := by
      rw [hAa, hpa, aeval_aff, aeval_aff, f1, f0, map_mul, map_mul]; ring
    have hBq : B = algebraMap C F α * q := by
      rw [hBa, hqa, aeval_aff, aeval_aff, g1, g0, map_mul, map_mul]; ring
    have hg1 : (β₁₂ / p) ^ 2 = algebraMap C F α := by
      rw [div_pow, h12, hAp]; field_simp
    have hg2 : (β₁₃ / q) ^ 2 = algebraMap C F α := by
      rw [div_pow, h13, hBq]; field_simp
    have hg3 : (β₂₃ / (q - p)) ^ 2 = algebraMap C F α := by
      rw [div_pow, h23, hBq, hAp, div_eq_iff (pow_ne_zero 2 hr0)]; ring
    have hg4 : β₁₄ ^ 2 = algebraMap C F (w * z0) := by
      rw [h14, hZa, hz1, aeval_aff, map_zero, zero_mul, zero_add, map_mul]
    obtain ⟨e1, he1⟩ := P.const_of_sq hg1
    obtain ⟨e2, he2⟩ := P.const_of_sq hg2
    obtain ⟨e3, he3⟩ := P.const_of_sq hg3
    obtain ⟨e4, he4⟩ := P.const_of_sq hg4
    have hβ1 : β₁₂ = algebraMap C F e1 * p := by rw [← he1]; field_simp
    have hβ2 : β₁₃ = algebraMap C F e2 * q := by rw [← he2]; field_simp
    have hβ3 : β₂₃ = algebraMap C F e3 * (q - p) := by rw [← he3]; field_simp
    have i1 : β₁₂ * β₁₂⁻¹ = 1 := mul_inv_cancel₀ n12
    have i2 : β₁₃ * β₁₃⁻¹ = 1 := mul_inv_cancel₀ n13
    have i3 : β₂₃ * β₂₃⁻¹ = 1 := mul_inv_cancel₀ n23
    have i4 : β₁₄ * β₁₄⁻¹ = 1 := mul_inv_cancel₀ n14
    have key : β₁₃ * β₂₃ * β₁₄ + β₁₂ * β₂₃ * β₁₄ + β₁₂ * β₁₃ * β₁₄ + β₁₂ * β₁₃ * β₂₃ = 0 := by
      linear_combination (β₁₂ * β₁₃ * β₂₃ * β₁₄) * hsum - β₁₃ * β₂₃ * β₁₄ * i1
        - β₁₂ * β₂₃ * β₁₄ * i2 - β₁₂ * β₁₃ * β₁₄ * i3 - β₁₂ * β₁₃ * β₂₃ * i4
    rw [hβ1, hβ2, hβ3, he4] at key
    have hQ : Polynomial.C (e2 * e3 * e4) * (aff (-a) (p₀ - b) * aff (-a - a) (p₀ - b - b))
        + Polynomial.C (e1 * e3 * e4) * (aff a b * aff (-a - a) (p₀ - b - b))
        + Polynomial.C (e1 * e2 * e4) * (aff a b * aff (-a) (p₀ - b))
        + Polynomial.C (e1 * e2 * e3) * (aff a b * aff (-a) (p₀ - b) * aff (-a - a) (p₀ - b - b))
        = 0 := by
      apply P.aeval_xi_injective
      simp only [map_add, map_mul, aeval_C, map_zero, ← hpa, ← hqa, ← hra]
      linear_combination key
    obtain ⟨x, hx⟩ : ∃ x : C, a * x + b = 0 := ⟨-b / a, by field_simp; ring⟩
    have hb : b = -(a * x) := by linear_combination hx
    have hev := congrArg (eval x) hQ
    simp only [eval_add, eval_mul, eval_C, eval_aff, eval_zero] at hev
    rw [hb] at hev
    have h0 : e2 * e3 * e4 * p₀ ^ 2 = 0 := by linear_combination hev
    have hne : ∀ {e : C} {β : F}, β ≠ 0 → β = algebraMap C F e → e ≠ 0 := by
      rintro e β hβ h rfl
      exact hβ (by rw [h, map_zero])
    have hne' : ∀ {e : C} {β y : F}, β ≠ 0 → β = algebraMap C F e * y → e ≠ 0 := by
      rintro e β y hβ h rfl
      exact hβ (by rw [h, map_zero, zero_mul])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hne' n13 hβ2) (hne' n23 hβ3)) (hne n14 he4))
      (pow_ne_zero 2 hp₀) h0
  · -- `12 | 13` and `23 | 14`: `pA = qB`, `(q-p)(B-A) = wZ`
    have E1 := fun x => eval_of_aeval_eq P (q12.symm.trans ((sq_eq_of_inv_add e1).trans q13)) x
    have E2 := fun x => eval_of_aeval_eq P (q23.symm.trans ((sq_eq_of_inv_add e2).trans q14)) x
    simp only [eval_mul, eval_aff] at E1 E2
    obtain ⟨c2, -, -⟩ := quad_coeffs (c2 := (-a - a) * (b1 - a1))
      (c1 := (-a - a) * (b0 - a0) + (p₀ - b - b) * (b1 - a1) - w * z1)
      (c0 := (p₀ - b - b) * (b0 - a0) - w * z0) (fun x => by linear_combination E2 x)
    obtain ⟨d2, d1, d0⟩ := quad_coeffs (c2 := a * a1 + a * b1)
      (c1 := a * a0 + b * a1 + a * b0 - (p₀ - b) * b1)
      (c0 := b * a0 - (p₀ - b) * b0) (fun x => by linear_combination E1 x)
    have hb1 : b1 - a1 = 0 := cancel (by linear_combination (-1 / 2 : C) * c2)
    have ha1 : a1 = 0 := cancel (by linear_combination (1 / 2 : C) * d2 - a / 2 * hb1)
    have hb1' : b1 = 0 := by linear_combination hb1 + ha1
    have hs : a0 + b0 = 0 := cancel (by linear_combination d1 - b * ha1 + (p₀ - b) * hb1')
    have ha0 : a0 = 0 := cancel0 (by linear_combination d0 + (p₀ - b) * hs)
    exact hA0 ⟨ha1, ha0⟩
  · -- `12 | 23` and `13 | 14`: `pA = (q-p)(B-A)`, `qB = wZ`
    have E1 := fun x => eval_of_aeval_eq P (q12.symm.trans ((sq_eq_of_inv_add e1).trans q23)) x
    have E2 := fun x => eval_of_aeval_eq P (q13.symm.trans ((sq_eq_of_inv_add e2).trans q14)) x
    simp only [eval_mul, eval_aff] at E1 E2
    obtain ⟨c2, -, -⟩ := quad_coeffs (c2 := -a * b1)
      (c1 := -a * b0 + (p₀ - b) * b1 - w * z1)
      (c0 := (p₀ - b) * b0 - w * z0) (fun x => by linear_combination E2 x)
    obtain ⟨d2, d1, d0⟩ := quad_coeffs (c2 := a * a1 - (-a - a) * (b1 - a1))
      (c1 := a * a0 + b * a1 - (-a - a) * (b0 - a0) - (p₀ - b - b) * (b1 - a1))
      (c0 := b * a0 - (p₀ - b - b) * (b0 - a0)) (fun x => by linear_combination E1 x)
    have hb1 : b1 = 0 := cancel (by linear_combination -c2)
    have ha1 : a1 = 0 := cancel (by linear_combination -d2 + 2 * a * hb1)
    have hs : 2 * b0 - a0 = 0 :=
      cancel (by linear_combination d1 - b * ha1 + (p₀ - b - b) * hb1 - (p₀ - b - b) * ha1)
    have hb0 : b0 = 0 := cancel0 (by linear_combination d0 + (p₀ - b) * hs)
    exact hB0 ⟨hb1, hb0⟩
  · -- `12 | 14` and `13 | 23`: `pA = wZ`, `qB = (q-p)(B-A)`
    have E1 := fun x => eval_of_aeval_eq P (q12.symm.trans ((sq_eq_of_inv_add e1).trans q14)) x
    have E2 := fun x => eval_of_aeval_eq P (q13.symm.trans ((sq_eq_of_inv_add e2).trans q23)) x
    simp only [eval_mul, eval_aff] at E1 E2
    obtain ⟨c2, -, -⟩ := quad_coeffs (c2 := a * a1)
      (c1 := a * a0 + b * a1 - w * z1)
      (c0 := b * a0 - w * z0) (fun x => by linear_combination E1 x)
    obtain ⟨d2, d1, d0⟩ := quad_coeffs (c2 := -a * b1 - (-a - a) * (b1 - a1))
      (c1 := -a * b0 + (p₀ - b) * b1 - (-a - a) * (b0 - a0) - (p₀ - b - b) * (b1 - a1))
      (c0 := (p₀ - b) * b0 - (p₀ - b - b) * (b0 - a0)) (fun x => by linear_combination E2 x)
    have ha1 : a1 = 0 := cancel c2
    have hb1 : b1 = 0 := cancel (by linear_combination d2 + 2 * a * ha1)
    have hs : b0 - 2 * a0 = 0 :=
      cancel (by linear_combination d1 - (p₀ - b) * hb1 + (p₀ - b - b) * hb1
        - (p₀ - b - b) * ha1)
    have ha0 : a0 = 0 := cancel0 (by linear_combination d0 - b * hs)
    exact hA0 ⟨ha1, ha0⟩

/-! ## Exactly one maximal triangle edge (Section `sec:d2-tangent-attached`) -/

private lemma sqrt_class_d_ao (D : Derivation C F F) (K : IntermediateField C F)
    (hcl : ∀ x ∈ K, D x ∈ K) {σ : F} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 ∈ K) {g : F} (hg : g ∈ K) :
    ∃ g' ∈ K, D (g * σ) = g' * σ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have h2 : (2 : F) ∈ K := by rw [← map_ofNat (algebraMap C F) 2]; exact K.algebraMap_mem _
  refine ⟨D g + g * (D (σ ^ 2) / (2 * σ ^ 2)),
    K.add_mem (hcl g hg) (K.mul_mem hg (K.div_mem (hcl _ hσ) (K.mul_mem h2 hσ))), ?_⟩
  have h1 : D (σ ^ 2) = 2 * σ * D σ := by
    rw [pow_two, D.leibniz]; simp only [smul_eq_mul]; ring
  rw [D.leibniz, h1]; simp only [smul_eq_mul]; field_simp; ring

private lemma sqrt_class_d3_ao (D : Derivation C F F) (K : IntermediateField C F)
    (hcl : ∀ x ∈ K, D x ∈ K) {σ : F} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 ∈ K) {g : F} (hg : g ∈ K) :
    ∃ g' ∈ K, D (D (D (g * σ))) = g' * σ := by
  obtain ⟨g1, hg1, e1⟩ := sqrt_class_d_ao D K hcl hσ0 hσ hg
  obtain ⟨g2, hg2, e2⟩ := sqrt_class_d_ao D K hcl hσ0 hσ hg1
  obtain ⟨g3, hg3, e3⟩ := sqrt_class_d_ao D K hcl hσ0 hσ hg2
  exact ⟨g3, hg3, by rw [e1, e2, e3]⟩

/-- An element of `C(ξ)` whose square is a polynomial with a root of odd multiplicity. -/
theorem not_sq_of_odd_root_ao (P : FlowCoeff C F) {R : C[X]} {r : C}
    (hodd : Odd (R.rootMultiplicity r)) (hR0 : R ≠ 0) {w : F}
    (hw : w ∈ IntermediateField.adjoin C {P.ξ}) (h : w ^ 2 = aeval P.ξ R) : False := by
  obtain ⟨Pn, Qn, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff C w).mp hw
  have hRF : aeval P.ξ R ≠ 0 := fun h0 => hR0 (P.aeval_xi_injective (by rw [h0, map_zero]))
  have hQ0 : aeval P.ξ Qn ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hPQ
    rw [hPQ] at h
    exact hRF (by rw [← h]; ring)
  have hQn : Qn ≠ 0 := by rintro rfl; simp at hQ0
  have hpoly : R * Qn ^ 2 = Pn ^ 2 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_pow, map_pow, ← h, hPQ]; field_simp
  exact DimTwoTan.not_mul_eq_sq_of_odd_even_rootMultiplicity hR0 (pow_ne_zero 2 hQn) (a := r) hodd
    (by rw [DimTwoTan.rootMultiplicity_pow_eq hQn]; exact even_two_mul _) ⟨Pn, hpoly⟩

omit [CharZero C] in
lemma attached_roots (h2 : (2 : C) ≠ 0) {a p₀ : C} (b : C) (ha : a ≠ 0) (hp₀ : p₀ ≠ 0) :
    ∃ xp xq xr : C, a * xp + b = 0 ∧ -a * xq + (p₀ - b) = 0 ∧
      (-a - a) * xr + (p₀ - b - b) = 0 ∧
      -a * xp + (p₀ - b) ≠ 0 ∧ (-a - a) * xp + (p₀ - b - b) ≠ 0 ∧
      a * xq + b ≠ 0 ∧ (-a - a) * xq + (p₀ - b - b) ≠ 0 ∧
      a * xr + b ≠ 0 ∧ -a * xr + (p₀ - b) ≠ 0 := by
  obtain ⟨xp, hxp⟩ : ∃ x : C, a * x + b = 0 := ⟨-b / a, by field_simp; ring⟩
  obtain ⟨xq, hxq⟩ : ∃ x : C, -a * x + (p₀ - b) = 0 := ⟨(p₀ - b) / a, by field_simp; ring⟩
  obtain ⟨xr, hxr⟩ : ∃ x : C, (-a - a) * x + (p₀ - b - b) = 0 :=
    ⟨(p₀ - b - b) / (2 * a), by field_simp; ring⟩
  refine ⟨xp, xq, xr, hxp, hxq, hxr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply hp₀; linear_combination h + hxp
  · intro h; apply hp₀; linear_combination h + 2 * hxp
  · intro h; apply hp₀; linear_combination h + hxq
  · intro h; apply hp₀; linear_combination -h + 2 * hxq
  · intro h; apply hp₀; linear_combination 2 * h + hxr
  · intro h; apply hp₀; linear_combination 2 * h - hxr

/-- `G = k^{1/2} B^{3/2}/√(M C)` with `B = c L` has no vanishing third derivative when the affine
factor `M` has a root where `L` does not vanish (evaluation at that root). -/
private lemma third_zero_false (P : FlowCoeff C F) {Lf M Cc G : F} {c k : C} {l m : C[X]} {x : C}
    (hL : Lf = aeval P.ξ l) (hM : M = aeval P.ξ m) (hmx : m.eval x = 0) (hlx : l.eval x ≠ 0)
    (hc : c ≠ 0) (hk : k ≠ 0) (hC : P.d (P.d Cc) = 0)
    (hG : G ^ 2 * (M * Cc) = algebraMap C F k * (algebraMap C F c * Lf) ^ 3)
    (h3 : P.d (P.d (P.d G)) = 0) : False := by
  obtain ⟨c1, c0, hCq⟩ := P.affine_of_dd_eq_zero hC
  obtain ⟨Gq, -, hGq⟩ := P.quad_of_ddd_eq_zero h3
  have hpoly : Gq ^ 2 * (m * (Polynomial.C c1 * X + Polynomial.C c0)) =
      Polynomial.C k * (Polynomial.C c * l) ^ 3 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_pow, map_mul, map_mul, map_pow, map_mul, aeval_C, aeval_C, ← hGq, ← hM,
      ← hCq, ← hL]
    exact hG
  have h := congrArg (eval x) hpoly
  simp only [eval_mul, eval_pow, eval_C, hmx, zero_mul, mul_zero] at h
  exact mul_ne_zero hk (pow_ne_zero 3 (mul_ne_zero hc hlx)) h.symm

/-- **Core of Section `sec:d2-tangent-attached`.** `B = c L` is the maximal divided square, the two
weaker divided squares are `M₁ C`, `M₂ C` with `C` affine, and `L, M₁, M₂` are affine with
pairwise distinct roots. The third derivative of
`B^{3/2}/√(M₁ C) + B^{3/2}/√(M₂ C)` (arbitrary nonzero constant weights `k₁, k₂` on the squares)
cannot be a constant multiple (possibly zero) of `B' B^{-3/2}`. -/
private theorem one_max_false (P : FlowCoeff C F) {Lf M₁ M₂ Cc B β G₁ G₂ : F} {c k₁ k₂ lam : C}
    {αL γL α₁ γ₁ α₂ γ₂ x₁ x₂ : C}
    (hL : Lf = aeval P.ξ (aff αL γL)) (hM₁ : M₁ = aeval P.ξ (aff α₁ γ₁))
    (hM₂ : M₂ = aeval P.ξ (aff α₂ γ₂))
    (h11 : α₁ * x₁ + γ₁ = 0) (h21 : α₂ * x₁ + γ₂ ≠ 0) (hL1 : αL * x₁ + γL ≠ 0)
    (h22 : α₂ * x₂ + γ₂ = 0) (hL2 : αL * x₂ + γL ≠ 0)
    (hc : c ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hB : B = algebraMap C F c * Lf) (hβ : β ^ 2 = B) (hC : P.d (P.d Cc) = 0)
    (hG₁ : G₁ ^ 2 * (M₁ * Cc) = algebraMap C F k₁ * B ^ 3)
    (hG₂ : G₂ ^ 2 * (M₂ * Cc) = algebraMap C F k₂ * B ^ 3)
    (h3 : P.d (P.d (P.d (G₁ + G₂))) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B) : False := by
  have := FlowCoeff.charZero P
  obtain ⟨K₀, hK₀⟩ : ∃ K : IntermediateField C F, K = IntermediateField.adjoin C {P.ξ} := ⟨_, rfl⟩
  have hcl : ∀ x ∈ K₀, P.d x ∈ K₀ := by rw [hK₀]; exact d_mem_adjoin_ao P
  have hcF : algebraMap C F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hk₁F : algebraMap C F k₁ ≠ 0 := (_root_.map_ne_zero _).mpr hk₁
  have hk₂F : algebraMap C F k₂ ≠ 0 := (_root_.map_ne_zero _).mpr hk₂
  have hLne : Lf ≠ 0 := by
    intro h
    have h0 : aff αL γL = 0 := P.aeval_xi_injective (by rw [← hL, h, map_zero])
    have := congrArg (eval x₁) h0
    rw [eval_aff, eval_zero] at this
    exact hL1 this
  have hB0 : B ≠ 0 := by rw [hB]; exact mul_ne_zero hcF hLne
  have hβ0 : β ≠ 0 := by rintro rfl; exact hB0 (by rw [← hβ]; ring)
  have hR₁ : M₁ * Cc ≠ 0 := by
    intro h; rw [h, mul_zero] at hG₁
    exact mul_ne_zero hk₁F (pow_ne_zero 3 hB0) hG₁.symm
  have hR₂ : M₂ * Cc ≠ 0 := by
    intro h; rw [h, mul_zero] at hG₂
    exact mul_ne_zero hk₂F (pow_ne_zero 3 hB0) hG₂.symm
  have hG₁0 : G₁ ≠ 0 := by
    rintro rfl
    apply mul_ne_zero hk₁F (pow_ne_zero 3 hB0); rw [← hG₁]; ring
  have hG₂0 : G₂ ≠ 0 := by
    rintro rfl
    apply mul_ne_zero hk₂F (pow_ne_zero 3 hB0); rw [← hG₂]; ring
  have hLm : Lf ∈ K₀ := by rw [hL, hK₀]; exact aeval_mem_adjoin_ao P _
  have hM₁m : M₁ ∈ K₀ := by rw [hM₁, hK₀]; exact aeval_mem_adjoin_ao P _
  have hM₂m : M₂ ∈ K₀ := by rw [hM₂, hK₀]; exact aeval_mem_adjoin_ao P _
  have hCm : Cc ∈ K₀ := by
    obtain ⟨c1, c0, hCq⟩ := P.affine_of_dd_eq_zero hC
    rw [hCq, hK₀]; exact aeval_mem_adjoin_ao P _
  have hBm : B ∈ K₀ := by rw [hB]; exact K₀.mul_mem (K₀.algebraMap_mem _) hLm
  have hG₁sq : G₁ ^ 2 ∈ K₀ := by
    have e : G₁ ^ 2 = algebraMap C F k₁ * B ^ 3 / (M₁ * Cc) := by rw [eq_div_iff hR₁]; exact hG₁
    rw [e]
    exact K₀.div_mem (K₀.mul_mem (K₀.algebraMap_mem _) (pow_mem hBm 3)) (K₀.mul_mem hM₁m hCm)
  have hG₂sq : G₂ ^ 2 ∈ K₀ := by
    have e : G₂ ^ 2 = algebraMap C F k₂ * B ^ 3 / (M₂ * Cc) := by rw [eq_div_iff hR₂]; exact hG₂
    rw [e]
    exact K₀.div_mem (K₀.mul_mem (K₀.algebraMap_mem _) (pow_mem hBm 3)) (K₀.mul_mem hM₂m hCm)
  have hβsq : β ^ 2 ∈ K₀ := by rw [hβ]; exact hBm
  obtain ⟨g₁, hg₁, e₁⟩ := sqrt_class_d3_ao P.d K₀ hcl hG₁0 hG₁sq K₀.one_mem
  obtain ⟨g₂, hg₂, e₂⟩ := sqrt_class_d3_ao P.d K₀ hcl hG₂0 hG₂sq K₀.one_mem
  rw [one_mul] at e₁ e₂
  have affne : ∀ {M : F} {α γ : C}, M = aeval P.ξ (aff α γ) → M ≠ 0 → aff α γ ≠ 0 := by
    intro M α γ h hM h0
    exact hM (by rw [h, h0, map_zero])
  -- the two weaker terms have distinct square classes
  have hdist : G₁ / G₂ ∉ K₀ := by
    intro hr
    have hCc : Cc ≠ 0 := right_ne_zero_of_mul hR₁
    have hx : G₁ ^ 2 * M₁ * algebraMap C F k₂ = G₂ ^ 2 * M₂ * algebraMap C F k₁ := by
      have h0 : Cc * (G₁ ^ 2 * M₁ * algebraMap C F k₂ - G₂ ^ 2 * M₂ * algebraMap C F k₁) = 0 := by
        linear_combination algebraMap C F k₂ * hG₁ - algebraMap C F k₁ * hG₂
      have := (mul_eq_zero.mp h0).resolve_left hCc
      linear_combination this
    have e : (G₁ / G₂ * (algebraMap C F k₂ * M₁)) ^ 2 =
        aeval P.ξ (Polynomial.C (k₁ * k₂) * (aff α₁ γ₁ * aff α₂ γ₂)) := by
      simp only [map_mul, aeval_C, ← hM₁, ← hM₂]
      rw [mul_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hG₂0)]
      linear_combination algebraMap C F k₂ * M₁ * hx
    have hw : G₁ / G₂ * (algebraMap C F k₂ * M₁) ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [← hK₀]; exact K₀.mul_mem hr (K₀.mul_mem (K₀.algebraMap_mem _) hM₁m)
    have ha1 := affne hM₁ (left_ne_zero_of_mul hR₁)
    have ha2 := affne hM₂ (left_ne_zero_of_mul hR₂)
    have hR0 : Polynomial.C (k₁ * k₂) * (aff α₁ γ₁ * aff α₂ γ₂) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hk₁ hk₂)) (mul_ne_zero ha1 ha2)
    refine not_sq_of_odd_root_ao P (r := x₁) ?_ hR0 hw e
    rw [rootMultiplicity_mul hR0, rootMultiplicity_C, rootMultiplicity_mul (mul_ne_zero ha1 ha2),
      rootMultiplicity_aff ha1, rootMultiplicity_aff ha2, vord_eq_one h11, vord_eq_zero h21]
    exact odd_one
  have hh : -(algebraMap C F lam * P.d B / B ^ 2) ∈ K₀ :=
    K₀.neg_mem (K₀.div_mem (K₀.mul_mem (K₀.algebraMap_mem _) (hcl _ hBm)) (pow_mem hBm 2))
  have hrel : g₁ * G₁ + g₂ * G₂ + -(algebraMap C F lam * P.d B / B ^ 2) * β = 0 := by
    simp only [map_add] at h3
    rw [e₁, e₂] at h3
    have hinv : β⁻¹ ^ 3 = β / B ^ 2 := by rw [← hβ]; field_simp
    rw [hinv] at h3
    linear_combination h3
  by_cases hg₁0 : g₁ = 0
  · exact third_zero_false P hL hM₁ (x := x₁) (by rw [eval_aff]; exact h11)
      (by rw [eval_aff]; exact hL1) hc hk₁ hC (by rw [← hB]; exact hG₁)
      (by rw [e₁, hg₁0, zero_mul])
  by_cases hg₂0 : g₂ = 0
  · exact third_zero_false P hL hM₂ (x := x₂) (by rw [eval_aff]; exact h22)
      (by rw [eval_aff]; exact hL2) hc hk₂ hC (by rw [← hB]; exact hG₂)
      (by rw [e₂, hg₂0, zero_mul])
  have t1 := three_term_sq_class K₀.toSubfield two_ne_zero hg₁ hg₂ hh hg₁0 hG₂0 hβ0 hG₁sq hG₂sq
    hβsq hrel
  have t2 := three_term_sq_class K₀.toSubfield two_ne_zero hg₂ hg₁ hh hg₂0 hG₁0 hβ0 hG₂sq hG₁sq
    hβsq (by linear_combination hrel)
  rcases t1 with t1 | t1
  · exact hdist t1
  rcases t2 with t2 | t2
  · apply hdist
    have e : G₁ / G₂ = (G₂ / G₁)⁻¹ := by rw [inv_div]
    rw [e]; exact K₀.inv_mem t2
  · apply hdist
    have e : G₁ / G₂ = (G₁ / β) / (G₂ / β) := by field_simp
    rw [e]; exact K₀.div_mem t1 t2

/-- A nonzero self derivative below the potential order (Section `sec:d2-tangent-attached`:
`j < ℓ`, resp. `δ < ℓ`): `λ B' B^{-3/2} = 0` with `λ ≠ 0`. -/
def AttachedSelfLow (P : FlowCoeff C F) : Prop :=
  ∃ (B β : F) (lam : C), lam ≠ 0 ∧ β ≠ 0 ∧ P.d B ≠ 0 ∧
    algebraMap C F lam * β⁻¹ ^ 3 * P.d B = 0

omit [CharZero C] in
theorem AttachedSelfLow.false {P : FlowCoeff C F} (H : AttachedSelfLow P) : False := by
  obtain ⟨B, β, lam, h1, h2, h3, h4⟩ := H
  exact path_ends_low P h1 h2 h3 h4

/-- **Section `sec:d2-tangent-attached`** (`14` and the incident triangle edge `12` maximal, `j ≥ ℓ`).
`p` nonconstant affine, `q = p₀ - p`; `B = c p` the common maximal divided square, `β² = B`; `Cc`
the common affine leading coefficient of the smaller divided minus differences of `13, 23`, with
squares `q Cc`, `(q-p) Cc`; `Gᵢ` are the two terms `B^{3/2}/√(q Cc)`, `B^{3/2}/√((q-p) Cc)` of the
order-`ℓ` coefficient of the maximal product difference, each up to an arbitrary nonzero constant
factor (`Gᵢ² Rᵢ = kᵢ B³`); its third derivative is `λ B' B^{-3/2}` (`λ ≠ 0` if `j = ℓ`, `λ = 0` if
`j > ℓ`; `λ` is unrestricted here). -/
def AttachedIncident (P : FlowCoeff C F) : Prop :=
  ∃ (p q B β Cc G₁ G₂ : F) (p₀ c k₁ k₂ lam : C), p₀ ≠ 0 ∧ c ≠ 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
    P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧ q = algebraMap C F p₀ - p ∧
    B = algebraMap C F c * p ∧ β ^ 2 = B ∧ P.d (P.d Cc) = 0 ∧
    G₁ ^ 2 * (q * Cc) = algebraMap C F k₁ * B ^ 3 ∧
    G₂ ^ 2 * ((q - p) * Cc) = algebraMap C F k₂ * B ^ 3 ∧
    P.d (P.d (P.d (G₁ + G₂))) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B

theorem AttachedIncident.false {P : FlowCoeff C F} (H : AttachedIncident P) : False := by
  obtain ⟨p, q, B, β, Cc, G₁, G₂, p₀, c, k₁, k₂, lam, hp₀, hc, hk₁, hk₂, hp1, hp2, hq, hB, hβ,
    hC, hG₁, hG₂, h3⟩ := H
  obtain ⟨a, b, ha, hpa, hqa, hra⟩ := attached_frame P hp1 hp2 hq
  obtain ⟨xp, xq, xr, hxp, hxq, hxr, qp, rp, pq, rq, pr, qr⟩ := attached_roots two_ne_zero b ha hp₀
  exact one_max_false P hpa hqa hra hxq rq pq hxr pr hc hk₁ hk₂ hB hβ hC hG₁ hG₂ h3

/-- **Section `sec:d2-tangent-attached`** (`14` and the complementary triangle edge `23` maximal, `j > 0`,
`δ ≥ ℓ`). As `AttachedIncident`, with `B = c (q - p)` and smaller divided squares `p Cc`, `q Cc`
(`Cc` affine); the order-`ℓ` coefficient `2 B^{3/2} Cc^{-1/2} (±p^{-1/2} ± q^{-1/2})` of the
maximal product difference is `G₁ + G₂` up to nonzero constant factors, and its third derivative
is `λ B' B^{-3/2}` (`λ ≠ 0` if `δ = ℓ`, `λ = 0` if `δ > ℓ`). -/
def AttachedComplHigh (P : FlowCoeff C F) : Prop :=
  ∃ (p q B β Cc G₁ G₂ : F) (p₀ c k₁ k₂ lam : C), p₀ ≠ 0 ∧ c ≠ 0 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 ∧
    P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧ q = algebraMap C F p₀ - p ∧
    B = algebraMap C F c * (q - p) ∧ β ^ 2 = B ∧ P.d (P.d Cc) = 0 ∧
    G₁ ^ 2 * (p * Cc) = algebraMap C F k₁ * B ^ 3 ∧
    G₂ ^ 2 * (q * Cc) = algebraMap C F k₂ * B ^ 3 ∧
    P.d (P.d (P.d (G₁ + G₂))) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B

theorem AttachedComplHigh.false {P : FlowCoeff C F} (H : AttachedComplHigh P) : False := by
  obtain ⟨p, q, B, β, Cc, G₁, G₂, p₀, c, k₁, k₂, lam, hp₀, hc, hk₁, hk₂, hp1, hp2, hq, hB, hβ,
    hC, hG₁, hG₂, h3⟩ := H
  obtain ⟨a, b, ha, hpa, hqa, hra⟩ := attached_frame P hp1 hp2 hq
  obtain ⟨xp, xq, xr, hxp, hxq, hxr, qp, rp, pq, rq, pr, qr⟩ := attached_roots two_ne_zero b ha hp₀
  exact one_max_false P hra hpa hqa hxp qp rp hxq rq hc hk₁ hk₂ hB hβ hC hG₁ hG₂ h3

/-! ## The critical star sub-case (Section `sec:d2-tangent-attached`) -/

/-- **Section `sec:d2-tangent-attached`** (smaller attached order, `δ = 0`, `s > 3t`). The leading divided triangle
`(Pc, Mc)` (centered columns: large plus, divided small minus) is a zero-potential, zero-kinetic
Newtonian triple with force constant `g ≠ 0`, exactly the data of `CriticalStarExclusion`
(Section 4.10), and the large plus ratio varies (`p/q` nonconstant). -/
def AttachedCriticalStar (P : FlowCoeff C F) : Prop :=
  ∃ (Pc Mc : Fin 3 → F) (b01 b02 b12 : F) (g : C), g ≠ 0 ∧
    b01 ≠ 0 ∧ b02 ≠ 0 ∧ b12 ≠ 0 ∧
    b01 ^ 2 = (Pc 0 - Pc 1) * (Mc 0 - Mc 1) ∧
    b02 ^ 2 = (Pc 0 - Pc 2) * (Mc 0 - Mc 2) ∧
    b12 ^ 2 = (Pc 1 - Pc 2) * (Mc 1 - Mc 2) ∧
    Pc 0 + Pc 1 + Pc 2 = 0 ∧ Mc 0 + Mc 1 + Mc 2 = 0 ∧
    (∀ W : Fin 3 → F, (W = Pc ∨ W = Mc) →
      P.d (P.d (W 0)) = -algebraMap C F g * ((W 0 - W 1) * b01⁻¹ ^ 3 + (W 0 - W 2) * b02⁻¹ ^ 3) ∧
      P.d (P.d (W 1)) = -algebraMap C F g * ((W 1 - W 0) * b01⁻¹ ^ 3 + (W 1 - W 2) * b12⁻¹ ^ 3) ∧
      P.d (P.d (W 2)) = -algebraMap C F g * ((W 2 - W 0) * b02⁻¹ ^ 3 + (W 2 - W 1) * b12⁻¹ ^ 3)) ∧
    P.d (Pc 0) * P.d (Mc 0) + P.d (Pc 1) * P.d (Mc 1) + P.d (Pc 2) * P.d (Mc 2) = 0 ∧
    b01⁻¹ + b02⁻¹ + b12⁻¹ = 0 ∧
    P.d ((Pc 0 - Pc 2) / (Pc 0 - Pc 1)) ≠ 0

/-- The critical star sub-case is excluded by the statement of Section 4.10
(`CriticalStarExclusion`, a named `Prop` of `Saari.EqualMassDimTwo.TangentInfiniteStar`). -/
theorem AttachedCriticalStar.false_of_criticalStarExclusion {P : FlowCoeff C F}
    (hE : CriticalStarExclusion P) (H : AttachedCriticalStar P) : False := by
  obtain ⟨Pc, Mc, b01, b02, b12, g, hg, hb01, hb02, hb12, h01, h02, h12, hPc, hMc, hN, hkin, hpot,
    hvar⟩ := H
  exact hvar (star_critical_plus_ratio_const P hE Pc Mc b01 b02 b12 g hg hb01 hb02 hb12 h01 h02
    h12 hPc hMc hN hkin hpot)

end AttachedOpen

end DimTwoTangent
end Saari.EqualMass
