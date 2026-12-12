import Saari.EqualMassDimTwo.TangentDisjoint
import Saari.EqualMassDimTwo.TangentCombined
import Saari.EqualMassDimTwo.TanAlgebra

/-!
# Equal-Mass (`no_dim_two`): an isolated nontrue triangle is not tangential (`0 sorry`)

`saari_equal_mass.tex` Section 4.12 (`sec:d2-tangent-finite-triangle`), at the level of the leading flow-box
coefficients (same style as `Saari.EqualMassDimTwo.TangentDisjoint`, Section 4.3).

Notation of the TeX: the centered triple columns are `P, z^{2s} M`, the outer separation is
`W = (w, w)`, `δ = 2m - 3s`, the divided interior signed lengths are `b_ij` with
`b_ij² = (P_i - P_j)(M_i - M_j)`, and the exterior squares are `w (w + P_i)`.

* `triangle_force_kernel` (`δ < 0`, Sections `sec:d2-tangent-finite-triangle`, `sec:d2-tangent-star`): the leading Newtonian matrix
  with weights `b_ij⁻³` cannot annihilate both centered columns.
* `triangle_delta_pos` (`δ > 0`, Section `sec:d2-tangent-finite-triangle`): columns `h p`, `k q` with affine `h, k`, `h`
  varying; the order-`s` interior coefficient `U - U_ext` cannot be holomorphic at the points with
  `h k ≠ 0`.
* `critical_triangle_constants` (`δ = 0`, Section `sec:d2-tangent-finite-triangle`): `p ⬝ q = 0`, cube-root phases, `p` a
  centered null column with distinct nonzero entries, common nonzero eigenvalue `Λ`.
* `crit_core`, `exists_regular_target` (`δ = 0`, Section `sec:d2-tangent-finite-triangle`): constants `ω`, `C`, the conic
  `v² = 4 C u² - 8 Λ u + ω²`, the closed form `h = c₀ (ω (v + ω) - 4 Λ u)` and the selection of a
  regular point (`u ≠ 0`, `h' ≠ 0`) where `h` attains one of two given nonzero targets. The TeX
  residue computation on the normalized conic is replaced by this closed form.
* `triangle_delta_zero`, `triangle_critical` (`δ = 0`): the critical case.
* `TriangleLeading`, `TriangleLeading.false`, `hA_of_triangleLeading`: the three cases combined, in
  the exact shape of hypothesis `hA` of `no_complementary_pole`.

Hypotheses are the leading-coefficient identities and the continuation statements (`hreg`) of
Section 4.2; they are NOT derived from the series expansion here.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

/-! ## `δ < 0`: the force kernel -/

section Kernel

variable {K : Type*} [Field K] [CharZero K]

/-- **Force kernel of a triangle** (Section 4.12 `δ < 0`). With
`d₁ = P₁ - P₂`, `d₂ = P₁ - P₃` (and `e₁, e₂` for the other column), nonzero signed lengths
`b_ij² = (P_i - P_j)(M_i - M_j)` and weights `b_ij⁻³`, the forces on the first two bodies cannot
vanish in both columns. -/
theorem triangle_force_kernel {d1 d2 e1 e2 b12 b13 b23 : K}
    (h12 : b12 ^ 2 = d1 * e1) (h13 : b13 ^ 2 = d2 * e2) (h23 : b23 ^ 2 = (d2 - d1) * (e2 - e1))
    (n12 : b12 ≠ 0) (n13 : b13 ≠ 0) (n23 : b23 ≠ 0)
    (fP1 : d1 * (b12 ^ 3)⁻¹ + d2 * (b13 ^ 3)⁻¹ = 0)
    (fP2 : -d1 * (b12 ^ 3)⁻¹ + (d2 - d1) * (b23 ^ 3)⁻¹ = 0)
    (fM1 : e1 * (b12 ^ 3)⁻¹ + e2 * (b13 ^ 3)⁻¹ = 0) : False := by
  have hd1 : d1 ≠ 0 := by rintro rfl; rw [zero_mul] at h12; exact n12 (pow_eq_zero_iff two_ne_zero |>.mp h12)
  have he1 : e1 ≠ 0 := by rintro rfl; rw [mul_zero] at h12; exact n12 (pow_eq_zero_iff two_ne_zero |>.mp h12)
  have hd2 : d2 ≠ 0 := by rintro rfl; rw [zero_mul] at h13; exact n13 (pow_eq_zero_iff two_ne_zero |>.mp h13)
  have hd21 : d2 - d1 ≠ 0 := by
    intro h; rw [h, zero_mul] at h23; exact n23 (pow_eq_zero_iff two_ne_zero |>.mp h23)
  have c1 : d1 * b13 ^ 3 + d2 * b12 ^ 3 = 0 := by
    field_simp at fP1; linear_combination fP1
  have c2 : -d1 * b23 ^ 3 + (d2 - d1) * b12 ^ 3 = 0 := by
    field_simp at fP2; linear_combination fP2
  have c3 : e1 * b13 ^ 3 + e2 * b12 ^ 3 = 0 := by
    field_simp at fM1; linear_combination fM1
  have hb3 : b12 ^ 3 ≠ 0 := pow_ne_zero 3 n12
  -- the two columns are proportional
  have hprop : d1 * e2 = d2 * e1 := by
    apply mul_left_cancel₀ hb3
    linear_combination d1 * c3 - e1 * c1
  set u := d2 / d1 with hu
  have hd2u : d2 = u * d1 := by rw [hu]; field_simp
  have he2u : e2 = u * e1 := by
    apply mul_left_cancel₀ hd1
    rw [hprop, hd2u]; ring
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at hd2u; exact hd2 hd2u
  have hu1 : u - 1 ≠ 0 := by
    intro h; apply hd21; rw [hd2u]; linear_combination d1 * h
  have s13 : b13 ^ 2 = u ^ 2 * b12 ^ 2 := by rw [h13, h12, hd2u, he2u]; ring
  have s23 : b23 ^ 2 = (u - 1) ^ 2 * b12 ^ 2 := by rw [h23, h12, hd2u, he2u]; ring
  have t13 : b13 ^ 3 = -u * b12 ^ 3 := by
    apply mul_left_cancel₀ hd1
    rw [hd2u] at c1; linear_combination c1
  have t23 : b23 ^ 3 = (u - 1) * b12 ^ 3 := by
    apply mul_left_cancel₀ hd1
    rw [hd2u] at c2; linear_combination -c2
  have hb6 : b12 ^ 6 ≠ 0 := pow_ne_zero 6 n12
  have q1 : u ^ 4 = 1 := by
    have : b12 ^ 6 * u ^ 2 * (u ^ 4 - 1) = 0 := by
      have e1' : (b13 ^ 2) ^ 3 = (b13 ^ 3) ^ 2 := by ring
      rw [s13, t13] at e1'
      linear_combination e1'
    have h := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb6 (pow_ne_zero 2 hu0))
    linear_combination h
  have q2 : (u - 1) ^ 4 = 1 := by
    have : b12 ^ 6 * (u - 1) ^ 2 * ((u - 1) ^ 4 - 1) = 0 := by
      have e1' : (b23 ^ 2) ^ 3 = (b23 ^ 3) ^ 2 := by ring
      rw [s23, t23] at e1'
      linear_combination e1'
    have h := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hb6 (pow_ne_zero 2 hu1))
    linear_combination h
  refine DimTwoTan.star_collinear_exclusion u ?_ ?_
  · have : (u ^ 2 - 1) * (u ^ 2 + 1) = 0 := by linear_combination q1
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  · have : ((u - 1) ^ 2 - 1) * ((u - 1) ^ 2 + 1) = 0 := by linear_combination q2
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)

/-- The centered Newtonian matrix of a triple with weights `g₀₁, g₀₂, g₁₂`, applied to the column
`(x₀, x₁, x₂)`. -/
def triN (g01 g02 g12 x0 x1 x2 : K) : K × K × K :=
  ((x0 - x1) * g01 + (x0 - x2) * g02, (x1 - x0) * g01 + (x1 - x2) * g12,
    (x2 - x0) * g02 + (x2 - x1) * g12)

/-- **Constants of the critical triangle** (Section 4.12 `δ = 0`, Section `sec:d2-tangent-finite-triangle`). Constant
centered columns `p, q`, nonzero signed lengths `c_ij² = (p_i - p_j)(q_i - q_j)` with zero
reciprocal sum (zero signed potential), both columns eigenvectors of the Newtonian matrix with
weights `c_ij⁻³`. Then the eigenvalues agree and are nonzero, and `p` has nonzero, pairwise
distinct entries (a centered null column). -/
theorem critical_triangle_constants {p0 p1 p2 q0 q1 q2 c01 c02 c12 lp lq : K}
    (hp : p0 + p1 + p2 = 0) (hq : q0 + q1 + q2 = 0)
    (h01 : c01 ^ 2 = (p0 - p1) * (q0 - q1)) (h02 : c02 ^ 2 = (p0 - p2) * (q0 - q2))
    (h12 : c12 ^ 2 = (p1 - p2) * (q1 - q2))
    (n01 : c01 ≠ 0) (n02 : c02 ≠ 0) (n12 : c12 ≠ 0)
    (hrec : c01⁻¹ + c02⁻¹ + c12⁻¹ = 0)
    (eP : triN (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ p0 p1 p2 = (lp * p0, lp * p1, lp * p2))
    (eQ : triN (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ q0 q1 q2 = (lq * q0, lq * q1, lq * q2)) :
    lp = lq ∧ lp ≠ 0 ∧ (p0 ≠ 0 ∧ p1 ≠ 0 ∧ p2 ≠ 0) ∧ (p0 ≠ p1 ∧ p1 ≠ p2 ∧ p0 ≠ p2) := by
  simp only [triN, Prod.mk.injEq] at eP eQ
  obtain ⟨eP0, eP1, eP2⟩ := eP
  obtain ⟨eQ0, eQ1, eQ2⟩ := eQ
  have hd1 : p0 - p1 ≠ 0 := by
    intro h; rw [h, zero_mul] at h01; exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  have he1 : q0 - q1 ≠ 0 := by
    intro h; rw [h, mul_zero] at h01; exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  -- kernel exclusion
  have hker : ¬(lp = 0 ∧ lq = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1, zero_mul] at eP0 eP1
    rw [h2, zero_mul] at eQ0
    refine triangle_force_kernel h01 h02 (b23 := c12) ?_ n01 n02 n12 eP0 ?_ eQ0
    · rw [h12]; ring
    · linear_combination eP1
  -- the pairing `q ⬝ N p = Σ 1 / c_ij`
  have g01 : (c01 ^ 3)⁻¹ * ((p0 - p1) * (q0 - q1)) = c01⁻¹ := by rw [← h01]; field_simp
  have g02 : (c02 ^ 3)⁻¹ * ((p0 - p2) * (q0 - q2)) = c02⁻¹ := by rw [← h02]; field_simp
  have g12 : (c12 ^ 3)⁻¹ * ((p1 - p2) * (q1 - q2)) = c12⁻¹ := by rw [← h12]; field_simp
  have pairP : lp * (p0 * q0 + p1 * q1 + p2 * q2) = 0 := by
    linear_combination -q0 * eP0 - q1 * eP1 - q2 * eP2 + g01 + g02 + g12 + hrec
  have pairQ : lq * (p0 * q0 + p1 * q1 + p2 * q2) = 0 := by
    linear_combination -p0 * eQ0 - p1 * eQ1 - p2 * eQ2 + g01 + g02 + g12 + hrec
  have hpq : p0 * q0 + p1 * q1 + p2 * q2 = 0 := by
    by_contra hne
    exact hker ⟨(mul_eq_zero.mp pairP).resolve_right hne, (mul_eq_zero.mp pairQ).resolve_right hne⟩
  -- cube-root phases
  have hsq : c01 ^ 2 + c02 ^ 2 + c12 ^ 2 = 0 := by
    rw [h01, h02, h12]; linear_combination 3 * hpq - (q0 + q1 + q2) * hp
  obtain ⟨s1, -, -, -⟩ := DimTwoTan.cube_phases n01 n02 n12 hsq hrec
  -- Heron: the columns are proportional
  have hprop : (p0 - p1) * (q0 - q2) = (p0 - p2) * (q0 - q1) := by
    have hH : ((p0 - p1) * (q0 - q2) - (p0 - p2) * (q0 - q1)) ^ 2 = 0 := by
      have e : ((p0 - p1) * (q0 - q2) - (p0 - p2) * (q0 - q1)) ^ 2 =
          (c01 ^ 2 + c02 ^ 2 - c12 ^ 2) ^ 2 - 4 * c01 ^ 2 * c02 ^ 2 := by
        rw [h01, h02, h12]; ring
      rw [e]
      linear_combination (c01 + c02 - c12) * (c01 - c02 + c12) * (c01 - c02 - c12) * s1
    have := pow_eq_zero_iff two_ne_zero |>.mp hH
    linear_combination this
  set l := (q0 - q1) / (p0 - p1) with hl
  have hl0 : l ≠ 0 := div_ne_zero he1 hd1
  have e1 : q0 - q1 = l * (p0 - p1) := by rw [hl]; field_simp
  have e2 : q0 - q2 = l * (p0 - p2) := by
    apply mul_left_cancel₀ hd1
    rw [hprop, e1]; ring
  have hq0 : q0 = l * p0 := by linear_combination (1 / 3 : K) * (e1 + e2 + hq - l * hp)
  have hq1 : q1 = l * p1 := by linear_combination hq0 - e1
  have hq2 : q2 = l * p2 := by linear_combination hq0 - e2
  have hnull : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 = 0 := by
    have : l * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) = 0 := by rw [hq0, hq1, hq2] at hpq; linear_combination hpq
    exact (mul_eq_zero.mp this).resolve_left hl0
  have hnz : ¬(p0 = 0 ∧ p1 = 0 ∧ p2 = 0) := by
    rintro ⟨h0, h1, -⟩; apply hd1; rw [h0, h1]; ring
  obtain ⟨hne, hdist⟩ := DimTwoTan.centered_null_column hp hnull hnz
  have hlpq : lp = lq := by
    have : l * p0 * (lp - lq) = 0 := by
      rw [hq0, hq1, hq2] at eQ0
      linear_combination eQ0 - l * eP0
    have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero hl0 hne.1)
    linear_combination this
  refine ⟨hlpq, ?_, hne, hdist⟩
  intro h
  exact hker ⟨h, hlpq ▸ h⟩

end Kernel


/-! ## Poles of the exterior potential at a place -/

section Pole

variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- an integral element minus a pole is not integral. -/
lemma not_integral_sub_pole (v : Valuation F Γ) {U x y : F} (hU : v U ≤ 1) (hx : 1 < v x)
    (hy : v y ≤ 1) : ¬ v (U - (x + y)) ≤ 1 := by
  have e : U - (x + y) = -x + (U - y) := by ring
  have h1 : v (U - y) ≤ 1 := (v.map_sub _ _).trans (max_le hU hy)
  have h2 : v (-x + (U - y)) = v (-x) :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact lt_of_le_of_lt h1 hx)
  rw [e, h2, Valuation.map_neg]
  exact not_le.mpr hx

lemma val_lt_one_of_sq_lt (v : Valuation F Γ) {ρ : F} (h : v (ρ ^ 2) < 1) : v ρ < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have : (1 : Γ) ≤ v ρ ^ 2 := by simpa using pow_le_pow_left' hcon 2
  rw [map_pow] at h
  exact absurd this (not_le.mpr h)

lemma one_lt_val_inv (v : Valuation F Γ) {ρ : F} (hρ0 : ρ ≠ 0) (h : v ρ < 1) : 1 < v ρ⁻¹ := by
  rw [map_inv₀]
  exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hρ0))).mpr h

lemma val_inv_le_one_of_sq (v : Valuation F Γ) {ρ : F} (h : v (ρ ^ 2) = 1) : v ρ⁻¹ ≤ 1 := by
  rw [map_inv₀, val_eq_one_of_sq rfl h, inv_one]

/-- **Uncancelled exterior pole**: if exactly one exterior square vanishes at the place, the
exterior potential is not integral there. -/
lemma pole_sum_not_integral (v : Valuation F Γ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ι → F) (i₀ : ι) (hρ0 : ρ i₀ ≠ 0) (h0 : v (ρ i₀ ^ 2) < 1)
    (hrest : ∀ i, i ≠ i₀ → v (ρ i ^ 2) = 1) {U : F} (hU : v U ≤ 1) :
    ¬ v (U - ∑ i, (ρ i)⁻¹) ≤ 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  refine not_integral_sub_pole v hU (one_lt_val_inv v hρ0 (val_lt_one_of_sq_lt v h0)) ?_
  exact Valuation.map_sum_le _ fun i hi =>
    val_inv_le_one_of_sq v (hrest i (Finset.mem_erase.mp hi).1)

end Pole

/-! ## `δ > 0` -/

section Positive

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

omit [CharZero C] in
/-- an injective triple has two distinct indices with nonzero values. -/
lemma exists_two_nonzero {p : Fin 3 → C} (hp : Function.Injective p) :
    ∃ i j : Fin 3, i ≠ j ∧ p i ≠ 0 ∧ p j ≠ 0 := by
  by_cases h0 : p 0 = 0
  · refine ⟨1, 2, by decide, fun h => ?_, fun h => ?_⟩
    · exact absurd (hp (h.trans h0.symm)) (by decide)
    · exact absurd (hp (h.trans h0.symm)) (by decide)
  · by_cases h1 : p 1 = 0
    · refine ⟨0, 2, by decide, h0, fun h => ?_⟩
      exact absurd (hp (h.trans h1.symm)) (by decide)
    · exact ⟨0, 1, by decide, h0, h1⟩

/-- **Section 4.12, `δ > 0`** (Section `sec:d2-tangent-finite-triangle`). The leading columns are `h p`, `k q` with constant
`p, q` and affine `h = a ξ + b` (varying), `k = a' ξ + b' ≠ 0`; the exterior squares are
`w (w + h p_i)`. `hreg` is the continuation statement of Section 4.2: at every finite point with
`h k ≠ 0` (some branch of) the order-`s` coefficient of the interior reciprocal sum, which equals
`U - U_ext`, is holomorphic. Then an exterior square has an uncancelled simple zero. -/
theorem triangle_delta_pos (P : FlowCoeff C F) {w : C} (hw : w ≠ 0) {p : Fin 3 → C}
    (hp_inj : Function.Injective p) {a b a' b' : C} (ha : a ≠ 0) (hk : ¬(a' = 0 ∧ b' = 0))
    (ρ : Fin 3 → F)
    (hρ : ∀ i, ρ i ^ 2 = algebraMap C F w *
      (algebraMap C F w + aeval P.ξ (aff a b) * algebraMap C F (p i)))
    (U : C)
    (hreg : ∀ x₀ : C, (a * x₀ + b) * (a' * x₀ + b') ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (algebraMap C F U - ∑ i, (ρ i)⁻¹) ≤ 1) : False := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_nonzero hp_inj
  set y : Fin 3 → C := fun l => (-w / p l - b) / a with hy
  have hyv : ∀ l, p l ≠ 0 → (a * y l + b) * p l = -w := by
    intro l hl; simp only [hy]; field_simp; ring
  have hyij : y i ≠ y j := by
    intro h
    have h1 := hyv i hi
    have h2 := hyv j hj
    rw [h] at h1
    apply hij; apply hp_inj
    have h3 : (a * y j + b) * (p i - p j) = 0 := by linear_combination h1 - h2
    have h4 : a * y j + b ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; exact hw (by linear_combination h2)
    have := (mul_eq_zero.mp h3).resolve_left h4
    linear_combination this
  obtain ⟨s, hs0, hsk⟩ : ∃ s, p s ≠ 0 ∧ a' * y s + b' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hk (two_roots_aff hyij (hcon i hi) (hcon j hj))
  have hx := hyv s hs0
  set x₀ := y s with hx₀
  clear_value x₀
  have hh0 : a * x₀ + b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hx; exact hw (by linear_combination hx)
  obtain ⟨pt, hpt⟩ := hreg x₀ (mul_ne_zero hh0 hsk)
  have hsq : ρ s ^ 2 = algebraMap C F (w * p s * a) * pt.t := by
    have e : algebraMap C F w + (algebraMap C F a * algebraMap C F x₀ + algebraMap C F b)
        * algebraMap C F (p s) = 0 := by
      have : w + (a * x₀ + b) * p s = 0 := by linear_combination hx
      have := congrArg (algebraMap C F) this
      simpa using this
    rw [hρ, aeval_aff]
    simp only [FlowPoint.t, map_mul]
    linear_combination algebraMap C F w * e
  refine pole_sum_not_integral pt.v ρ s ?_ ?_ ?_ (pt.v_const U) hpt
  · intro h0
    rw [h0] at hsq
    have h1 : algebraMap C F (w * p s * a) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (mul_ne_zero (mul_ne_zero hw hs0) ha)
    exact mul_ne_zero h1 pt.t_ne_zero (by simpa using hsq.symm)
  · rw [hsq, map_mul]
    exact lt_of_le_of_lt (mul_le_mul' (pt.v_const _) le_rfl) (by rw [one_mul]; exact pt.v_t)
  · intro l hl
    have e : ρ l ^ 2 =
        aeval P.ξ (Polynomial.C w * (Polynomial.C w + aff a b * Polynomial.C (p l))) := by
      rw [hρ]; simp
    rw [e]
    apply pt.v_aeval_eq_one
    simp only [eval_mul, eval_add, eval_C, eval_aff]
    refine mul_ne_zero hw ?_
    intro h0
    apply hl; apply hp_inj
    have h3 : (a * x₀ + b) * (p l - p s) = 0 := by linear_combination h0 - hx
    have := (mul_eq_zero.mp h3).resolve_left hh0
    linear_combination this

end Positive


/-! ## `δ = 0`: the conic of the critical system -/

section Critical

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Differential algebra of the critical pair** (Section 4.12, `sec:d2-tangent-finite-triangle`). For
`h'' = Λ E h`, `k'' = Λ E k`, `u² = h k`, `E = u⁻³`: the constants `ω = h k' - h' k` and
`C = h' k' + 2 Λ / u`, the conic `v² = 4 C u² - 8 Λ u + ω²` for `v = (h k)'`, the logarithmic
derivative `2 u² h' = (v - ω) h`, and the fact that `ℓ = ω (v + ω) - 4 Λ u` has the same
logarithmic derivative as `h` (so `h` is a constant multiple of `ℓ`: this closed form replaces
the residue computation of Section `sec:d2-tangent-finite-triangle`). -/
theorem crit_core (d : Derivation C F F) {h k u E Λ v ω Cc : F} (hΛ : d Λ = 0)
    (hu : u ^ 2 = h * k) (hE : E * u ^ 3 = 1)
    (hh : d (d h) = Λ * E * h) (hk : d (d k) = Λ * E * k)
    (hv : v = d h * k + h * d k) (hω : ω = h * d k - d h * k)
    (hC : Cc = d h * d k + 2 * Λ * u⁻¹) :
    d ω = 0 ∧ d Cc = 0 ∧ v ^ 2 = 4 * Cc * u ^ 2 - 8 * Λ * u + ω ^ 2 ∧
    2 * u * d u = v ∧ 2 * u ^ 2 * d h = (v - ω) * h ∧
    d (ω * (v + ω) - 4 * Λ * u) * h = (ω * (v + ω) - 4 * Λ * u) * d h := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hE
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have h2 : d (2 : F) = 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact d.map_algebraMap 2
  have h4 : d (4 : F) = 0 := by
    rw [← map_ofNat (algebraMap C F) 4]; exact d.map_algebraMap 4
  have hω0 : d ω = 0 := by
    rw [hω]; exact DimTwoTan.oscillator_wronskian_eq_zero d hh hk
  have e1 : 2 * u * d u = v := by
    have := congrArg d hu
    rw [pow_two, d.leibniz, d.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul] at this
    rw [hv]; linear_combination this
  have hdv : d v = 2 * (d h * d k) + 2 * Λ * E * u ^ 2 := by
    rw [hv, hu]
    simp only [map_add, d.leibniz, smul_eq_mul, hh, hk]
    ring
  have e2 : u * d v = 2 * Cc * u - 2 * Λ := by
    rw [hdv, hC]; linear_combination 2 * Λ * hE - 4 * Λ * hui
  have hCu : Cc * u = d h * d k * u + 2 * Λ := by
    rw [hC]; linear_combination 2 * Λ * hui
  have e3 := DimTwoTan.conic_identity (h := h) (k := k) (h1 := d h) (k1 := d k) hv hω hu hCu
  have e4 : 2 * u ^ 2 * d h = (v - ω) * h := by rw [hu, hv, hω]; ring
  have hEinv : E = u⁻¹ ^ 3 := by
    have : E * (u * u⁻¹) ^ 3 = u⁻¹ ^ 3 := by rw [mul_pow, ← mul_assoc, hE, one_mul]
    rwa [hui, one_pow, mul_one] at this
  have hdC : d Cc = 0 := by
    have hdC' : d Cc = Λ * E * h * d k + d h * (Λ * E * k) + 2 * Λ * (-(u⁻¹) ^ 2 * d u) := by
      rw [hC]
      simp only [map_add, d.leibniz, d.leibniz_inv, smul_eq_mul, hh, hk, hΛ, h2]
      ring
    rw [hdC', hEinv]
    have hv' : h * d k + d h * k = 2 * u * d u := by rw [e1, hv]; ring
    linear_combination Λ * u⁻¹ ^ 3 * hv' + 2 * Λ * u⁻¹ ^ 2 * d u * hui
  refine ⟨hω0, hdC, e3, e1, e4, ?_⟩
  have hdl : d (ω * (v + ω) - 4 * Λ * u) = ω * d v - 4 * Λ * d u := by
    simp only [map_sub, map_add, d.leibniz, smul_eq_mul, hω0, hΛ, h4]
    ring
  rw [hdl]
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero h2F (pow_ne_zero 2 hu0))
  linear_combination 2 * ω * u * h * e2 - 4 * Λ * u * h * e1
    - (ω * (v + ω) - 4 * Λ * u) * e4 - h * ω * e3

local notation "ι" => algebraMap C F

omit [CharZero C] in
/-- two functions with the same logarithmic derivative are proportional. -/
lemma const_ratio (P : FlowCoeff C F) {f g : F} (hg : g ≠ 0) (h : P.d g * f = g * P.d f) :
    ∃ c : C, f = ι c * g := by
  have h0 : P.d (f * g⁻¹) = 0 := by
    rw [P.d.leibniz, P.d.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hgi : g * g⁻¹ = 1 := mul_inv_cancel₀ hg
    linear_combination (-g⁻¹ ^ 2) * h - (g⁻¹ * P.d f) * hgi
  obtain ⟨c, hc⟩ := P.const _ h0
  refine ⟨c, ?_⟩
  rw [hc]; field_simp

/-- a place of `F` centered at `θ = θ₀`, for any nonconstant `θ` (reparametrized flow box). -/
lemma exists_flowPoint_at (P : FlowCoeff C F) {θ : F} (hθ : P.d θ ≠ 0) (θ₀ : C) :
    ∃ P' : FlowCoeff C F, P'.ξ = θ ∧ Nonempty (FlowPoint P' θ₀) := by
  let P' : FlowCoeff C F :=
    { d := (P.d θ)⁻¹ • P.d
      ξ := θ
      d_ξ := by
        show (P.d θ)⁻¹ • P.d θ = 1
        rw [smul_eq_mul, inv_mul_cancel₀ hθ]
      const := fun x hx => P.const x (by
        have : (P.d θ)⁻¹ * P.d x = 0 := hx
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hθ)) }
  exact ⟨P', rfl, P'.exists_flowPoint θ₀⟩

/-- the quadratic polynomial `α X² + β X + γ`. -/
noncomputable def quad (α β γ : C) : C[X] :=
  Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ

omit [CharZero C] in
@[simp] lemma eval_quad (α β γ x : C) : (quad α β γ).eval x = α * x ^ 2 + β * x + γ := by
  simp [quad]

omit [CharZero C] in
lemma aeval_quad (ξ : F) (α β γ : C) :
    aeval ξ (quad α β γ) = ι α * ξ ^ 2 + ι β * ξ + ι γ := by simp [quad]

section Val

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (val : Valuation F Γ)

omit [Field C] [CharZero C] [Algebra C F] in
lemma val_eq_one_of_mul_eq {x y z : F} (h : x * y = z) (hy : val y = 1) (hz : val z = 1) :
    val x = 1 := by
  have := congrArg val h
  rwa [map_mul, hy, mul_one, hz] at this

omit [Field C] [CharZero C] [Algebra C F] in
lemma val_lt_one_of_mul_eq {x y z : F} (h : x * y = z) (hy : val y = 1) (hz : val z < 1) :
    val x < 1 := by
  have := congrArg val h
  rw [map_mul, hy, mul_one] at this
  rwa [this]

end Val

/-- packaging of a regular target point. -/
private lemma target_finish {P' : FlowCoeff C F} {x₀ : C} (pt : FlowPoint P' x₀)
    {h u vv ω dh : F} {c : C} (hc : c ≠ 0)
    (e4 : 2 * u ^ 2 * dh = (vv - ω) * h) (hu1 : pt.v u = 1) (hvω : pt.v (vv - ω) = 1)
    (hhc : pt.v (h - ι c) < 1) :
    ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧
      V.valuation (h - ι c) < 1 ∧ V.valuation u = 1 ∧ V.valuation dh = 1 := by
  refine ⟨pt.V, pt.hC, hhc, hu1, ?_⟩
  have hh1 : pt.v h = 1 := by
    calc pt.v h = pt.v (ι c + (h - ι c)) := by congr 1; ring
      _ = pt.v (ι c) :=
          Valuation.map_add_eq_of_lt_left _ (by rw [pt.v_const_eq_one hc]; exact hhc)
      _ = 1 := pt.v_const_eq_one hc
  have := congrArg pt.v e4
  simpa [map_mul, map_pow, hu1, hvω, hh1, pt.v_two] using this

variable [IsAlgClosed C]

omit [CharZero C] in
lemma exists_quadratic_root (h2 : (2 : C) ≠ 0) (α β γ : C) (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ x : C, α * x ^ 2 + β * x + γ = 0 := by
  by_cases hα : α = 0
  · have hβ := h.resolve_left (not_not.mpr hα)
    exact ⟨-γ / β, by rw [hα]; field_simp; ring⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * α * γ) (n := 2) (by norm_num)
    exact ⟨(-β + s) / (2 * α), by field_simp; linear_combination hs⟩

end Critical


/-! ## `δ = 0`: a regular point where `h` attains a target value -/

section Target

variable {C F : Type*} [Field C] [CharZero C] [IsAlgClosed C] [Field F] [Algebra C F]

local notation "ι" => algebraMap C F

omit [CharZero C] [IsAlgClosed C] in
private lemma choose_root {f1 f2 : C → C} {xc : C} (h1 : ∃ x, f1 x = 0) (h2 : ∃ x, f2 x = 0)
    (hno : ¬(f1 xc = 0 ∧ f2 xc = 0)) :
    (∃ x, f1 x = 0 ∧ x ≠ xc) ∨ (∃ x, f2 x = 0 ∧ x ≠ xc) := by
  obtain ⟨x1, hx1⟩ := h1
  obtain ⟨x2, hx2⟩ := h2
  by_cases e1 : x1 = xc
  · by_cases e2 : x2 = xc
    · exact absurd ⟨e1 ▸ hx1, e2 ▸ hx2⟩ hno
    · exact Or.inr ⟨x2, hx2, e2⟩
  · exact Or.inl ⟨x1, hx1, e1⟩

/-- **Regular target point of the critical system** (Section 4.12, `sec:d2-tangent-finite-triangle`). For the
critical pair `h'' = Λ u⁻³ h`, `k'' = Λ u⁻³ k`, `u² = h k`, `Λ ≠ 0`, `h` nonconstant, and two
distinct nonzero targets `c₁, c₂`: there is a place of the coefficient field (a point of the
complete conic) at which `h` takes one of the two target values while `u` and `h'` are units
(regular time, nonzero divided lengths, simple zero of the exterior square). -/
theorem exists_regular_target (P : FlowCoeff C F) {h k u E : F} {Λ : C} (hΛ : Λ ≠ 0)
    (hu : u ^ 2 = h * k) (hE : E * u ^ 3 = 1)
    (hh : P.d (P.d h) = ι Λ * E * h) (hk : P.d (P.d k) = ι Λ * E * k)
    (hdh : P.d h ≠ 0) {c1 c2 : C} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (h12 : c1 ≠ c2) :
    ∃ c, (c = c1 ∨ c = c2) ∧ ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧
      V.valuation (h - ι c) < 1 ∧ V.valuation u = 1 ∧ V.valuation (P.d h) = 1 := by
  have inj := (algebraMap C F).injective
  have hL : P.d (ι Λ) = 0 := P.d_algebraMap Λ
  have hLF : ι Λ ≠ 0 := (_root_.map_ne_zero _).mpr hΛ
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hu0 : u ≠ 0 := by rintro rfl; simp at hE
  have hh0 : h ≠ 0 := by rintro rfl; simp at hdh
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hu; exact hu0 (pow_eq_zero_iff two_ne_zero |>.mp hu)
  obtain ⟨hω', hC', -⟩ := crit_core P.d hL hu hE hh hk rfl rfl rfl
  obtain ⟨ω₀, hω₀⟩ := P.const _ hω'
  obtain ⟨C₀, hC₀⟩ := P.const _ hC'
  obtain ⟨v, hv⟩ : ∃ v, v = P.d h * k + h * P.d k := ⟨_, rfl⟩
  obtain ⟨-, -, conic, e1, e4, hlin⟩ := crit_core P.d hL hu hE hh hk hv hω₀ hC₀
  obtain ⟨-, -, -, -, -, hlins⟩ := crit_core (v := v) (ω := -ι ω₀) (Cc := ι C₀) P.d hL
    (show u ^ 2 = k * h by rw [hu]; ring) hE hk hh
    (by rw [hv]; ring) (by rw [hω₀]; ring) (by rw [hC₀]; ring)
  -- constant `u`: exponentials
  by_cases hdu : P.d u = 0
  · have hv0 : v = 0 := by rw [← e1, hdu]; ring
    obtain ⟨u₀, hu₀⟩ := P.const _ hdu
    have hu₀0 : u₀ ≠ 0 := by rintro rfl; rw [map_zero] at hu₀; exact hu0 hu₀.symm
    have hω₀0 : ω₀ ≠ 0 := by
      rintro rfl
      rw [hv0, map_zero, sub_zero, zero_mul] at e4
      rcases mul_eq_zero.mp e4 with h1 | h1
      · exact absurd h1 (mul_ne_zero h2F (pow_ne_zero 2 hu0))
      · exact hdh h1
    obtain ⟨P', hξ, ⟨pt⟩⟩ := exists_flowPoint_at P hdh c1
    refine ⟨c1, Or.inl rfl, target_finish pt hc1 e4 ?_ ?_ ?_⟩
    · rw [← hu₀]; exact pt.v_const_eq_one hu₀0
    · rw [hv0, zero_sub, Valuation.map_neg]; exact pt.v_const_eq_one hω₀0
    · have := pt.ht; rwa [hξ] at this
  by_cases hdeg : 16 * Λ ^ 2 - 4 * C₀ * ω₀ ^ 2 = 0
  · -- degenerate conic: two lines
    have hω₀0 : ω₀ ≠ 0 := by
      rintro rfl
      apply hΛ
      have : (16 : C) * Λ ^ 2 = 0 := by linear_combination hdeg
      simpa using this
    have hdegF : 16 * ι Λ ^ 2 - 4 * ι C₀ * ι ω₀ ^ 2 = 0 := by
      have := congrArg ι hdeg
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
      exact this
    have hfac : (ι ω₀ * v - (4 * ι Λ * u - ι ω₀ ^ 2)) *
        (ι ω₀ * v + (4 * ι Λ * u - ι ω₀ ^ 2)) = 0 := by
      linear_combination ι ω₀ ^ 2 * conic - u ^ 2 * hdegF
    have hl2 : 2 * ι ω₀ ^ 2 - 8 * ι Λ * u ≠ 0 := by
      intro h0
      apply hdu
      have : u = ι (ω₀ ^ 2 / (4 * Λ)) := by
        simp only [map_div₀, map_mul, map_pow, map_ofNat]
        rw [eq_div_iff (mul_ne_zero (by
          rw [← map_ofNat (algebraMap C F) 4]; exact (_root_.map_ne_zero _).mpr (by norm_num : (4 : C) ≠ 0)) hLF)]
        apply mul_left_cancel₀ h2F
        linear_combination -h0
      rw [this]; exact P.d_algebraMap _
    have hunitX : ∀ {P' : FlowCoeff C F} {u₀ : C} (pt : FlowPoint P' u₀), P'.ξ = u → u₀ ≠ 0 →
        pt.v u = 1 := by
      intro P' u₀ pt hξ hu₀0
      have := pt.v_aeval_eq_one (R := X) (by simpa using hu₀0)
      simpa [hξ] using this
    rcases mul_eq_zero.mp hfac with hIII | hII
    · -- the line on which `k` is affine in `u`
      have hlt : (-ι ω₀) * (v + -ι ω₀) - 4 * ι Λ * u = 2 * ι ω₀ ^ 2 - 8 * ι Λ * u := by
        linear_combination -hIII
      rw [hlt] at hlins
      obtain ⟨c₁, hc₁⟩ := const_ratio P hl2 hlins
      have hc₁0 : c₁ ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hc₁; exact hk0 hc₁
      have hrel : h * (ι c₁ * (2 * ι ω₀ ^ 2 - 8 * ι Λ * u)) = u ^ 2 := by rw [← hc₁, hu]
      obtain ⟨xc, hxc⟩ : ∃ xc : C, 2 * Λ * xc = ω₀ ^ 2 := ⟨ω₀ ^ 2 / (2 * Λ), by field_simp⟩
      have hroots : ∀ c : C, ∃ x : C,
          1 * x ^ 2 + (8 * Λ * c * c₁) * x + (-(2 * c * c₁ * ω₀ ^ 2)) = 0 :=
        fun c => exists_quadratic_root two_ne_zero _ _ _ (Or.inl one_ne_zero)
      have hno : ¬((1 * xc ^ 2 + (8 * Λ * c1 * c₁) * xc + (-(2 * c1 * c₁ * ω₀ ^ 2)) = 0) ∧
          (1 * xc ^ 2 + (8 * Λ * c2 * c₁) * xc + (-(2 * c2 * c₁ * ω₀ ^ 2)) = 0)) := by
        rintro ⟨a1, a2⟩
        have : (c1 - c2) * (c₁ * ω₀ ^ 2) = 0 := by
          linear_combination (1 / 2 : C) * (a1 - a2) - 2 * (c1 - c2) * c₁ * hxc
        exact (mul_ne_zero (sub_ne_zero.mpr h12) (mul_ne_zero hc₁0 (pow_ne_zero 2 hω₀0))) this
      have key : ∀ c : C, c ≠ 0 → ∀ u₀ : C,
          1 * u₀ ^ 2 + (8 * Λ * c * c₁) * u₀ + (-(2 * c * c₁ * ω₀ ^ 2)) = 0 → u₀ ≠ xc →
          ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧
            V.valuation (h - ι c) < 1 ∧ V.valuation u = 1 ∧ V.valuation (P.d h) = 1 := by
        intro c hc u₀ hg hne
        have hu₀0 : u₀ ≠ 0 := by
          intro h0
          rw [h0] at hg
          have : c * (c₁ * ω₀ ^ 2) = 0 := by linear_combination (-1 / 2 : C) * hg
          exact (mul_ne_zero hc (mul_ne_zero hc₁0 (pow_ne_zero 2 hω₀0))) this
        have hLu : 2 * ω₀ ^ 2 - 8 * Λ * u₀ ≠ 0 := by
          intro h0
          apply hu₀0
          have : u₀ ^ 2 = 0 := by linear_combination hg + c * c₁ * h0
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        have hcrit : 4 * Λ * u₀ - 2 * ω₀ ^ 2 ≠ 0 := by
          intro h0
          apply hne
          have : (4 * Λ) * (u₀ - xc) = 0 := by linear_combination h0 - 2 * hxc
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num : (4 : C) ≠ 0) hΛ))
        obtain ⟨P', hξ, ⟨pt⟩⟩ := exists_flowPoint_at P hdu u₀
        have hunit : ∀ R : C[X], R.eval u₀ ≠ 0 → pt.v (aeval u R) = 1 := by
          intro R hR; have := pt.v_aeval_eq_one hR; rwa [hξ] at this
        have hsmall : ∀ R : C[X], R.eval u₀ = 0 → pt.v (aeval u R) < 1 := by
          intro R hR; have := pt.v_aeval_lt_one hR; rwa [hξ] at this
        refine target_finish pt hc e4 (hunitX pt hξ hu₀0) ?_ ?_
        · have e : (v - ι ω₀) * ι ω₀ = aeval u (aff (4 * Λ) (-(2 * ω₀ ^ 2))) := by
            rw [aeval_aff]
            simp only [map_mul, map_neg, map_pow, map_ofNat]
            linear_combination hIII
          refine val_eq_one_of_mul_eq _ e (pt.v_const_eq_one hω₀0) (hunit _ ?_)
          rw [eval_aff]; intro h0; exact hcrit (by linear_combination h0)
        · have e : (h - ι c) * (ι c₁ * aeval u (aff (-(8 * Λ)) (2 * ω₀ ^ 2))) =
              aeval u (quad 1 (8 * Λ * c * c₁) (-(2 * c * c₁ * ω₀ ^ 2))) := by
            rw [aeval_aff, aeval_quad]
            simp only [map_mul, map_neg, map_pow, map_ofNat, map_one]
            linear_combination hrel
          refine val_lt_one_of_mul_eq _ e ?_ (hsmall _ (by rw [eval_quad]; exact hg))
          rw [map_mul, pt.v_const_eq_one hc₁0, one_mul]
          refine hunit _ ?_
          rw [eval_aff]; intro h0; exact hLu (by linear_combination h0)
      rcases choose_root (hroots c1) (hroots c2) hno with ⟨x, hx, hne⟩ | ⟨x, hx, hne⟩
      · exact ⟨c1, Or.inl rfl, key c1 hc1 x hx hne⟩
      · exact ⟨c2, Or.inr rfl, key c2 hc2 x hx hne⟩
    · -- the line on which `h` is affine in `u`
      have hl : ι ω₀ * (v + ι ω₀) - 4 * ι Λ * u = 2 * ι ω₀ ^ 2 - 8 * ι Λ * u := by
        linear_combination hII
      rw [hl] at hlin
      obtain ⟨c₀, hc₀⟩ := const_ratio P hl2 hlin
      have hc₀0 : c₀ ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hc₀; exact hh0 hc₀
      have key : ∀ c : C, c ≠ 0 → c ≠ 2 * c₀ * ω₀ ^ 2 →
          ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧
            V.valuation (h - ι c) < 1 ∧ V.valuation u = 1 ∧ V.valuation (P.d h) = 1 := by
        intro c hc hbad
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : C, 8 * Λ * c₀ * u₀ = 2 * c₀ * ω₀ ^ 2 - c :=
          ⟨(2 * c₀ * ω₀ ^ 2 - c) / (8 * Λ * c₀), by field_simp⟩
        have hu₀0 : u₀ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu₀; exact hbad (by linear_combination hu₀)
        obtain ⟨P', hξ, ⟨pt⟩⟩ := exists_flowPoint_at P hdu u₀
        have hunit : ∀ R : C[X], R.eval u₀ ≠ 0 → pt.v (aeval u R) = 1 := by
          intro R hR; have := pt.v_aeval_eq_one hR; rwa [hξ] at this
        have hsmall : ∀ R : C[X], R.eval u₀ = 0 → pt.v (aeval u R) < 1 := by
          intro R hR; have := pt.v_aeval_lt_one hR; rwa [hξ] at this
        refine target_finish pt hc e4 (hunitX pt hξ hu₀0) ?_ ?_
        · have e : (v - ι ω₀) * ι ω₀ = aeval u (aff (-(4 * Λ)) 0) := by
            rw [aeval_aff]
            simp only [map_mul, map_neg, map_ofNat, map_zero]
            linear_combination hII
          refine val_eq_one_of_mul_eq _ e (pt.v_const_eq_one hω₀0) (hunit _ ?_)
          rw [eval_aff, add_zero]
          exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (4 : C) ≠ 0) hΛ)) hu₀0
        · have e : h - ι c = aeval u (aff (-(8 * Λ * c₀)) (2 * c₀ * ω₀ ^ 2 - c)) := by
            rw [hc₀, aeval_aff]
            simp only [map_mul, map_neg, map_pow, map_ofNat, map_sub]
            ring
          rw [e]
          refine hsmall _ ?_
          rw [eval_aff]; linear_combination -hu₀
      by_cases hb : c1 = 2 * c₀ * ω₀ ^ 2
      · exact ⟨c2, Or.inr rfl, key c2 hc2 (fun h => h12 (hb.trans h.symm))⟩
      · exact ⟨c1, Or.inl rfl, key c1 hc1 hb⟩
  · -- nondegenerate conic, parametrized by the lines through `(u, v) = (0, -ω)`
    have hdegF : 16 * ι Λ ^ 2 - 4 * ι C₀ * ι ω₀ ^ 2 ≠ 0 := by
      intro h0; apply hdeg; apply inj
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero]
      exact h0
    have hl0 : ι ω₀ * (v + ι ω₀) - 4 * ι Λ * u ≠ 0 := by
      intro h0
      have : (16 * ι Λ ^ 2 - 4 * ι C₀ * ι ω₀ ^ 2) * u ^ 2 = 0 := by
        linear_combination -(ι ω₀ * v + 4 * ι Λ * u - ι ω₀ ^ 2) * h0 + ι ω₀ ^ 2 * conic
      exact pow_ne_zero 2 hu0 ((mul_eq_zero.mp this).resolve_left hdegF)
    obtain ⟨c₀, hc₀⟩ := const_ratio P hl0 hlin
    have hc₀0 : c₀ ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hc₀; exact hh0 hc₀
    obtain ⟨τ, hτ⟩ : ∃ τ, τ * u = v + ι ω₀ := ⟨(v + ι ω₀) / u, by field_simp⟩
    have R1 : u * (τ ^ 2 - 4 * ι C₀) = 2 * (ι ω₀ * τ - 4 * ι Λ) := by
      apply mul_left_cancel₀ hu0
      linear_combination (τ * u - ι ω₀ + v) * hτ + conic
    have hhτ : h = ι c₀ * (u * (ι ω₀ * τ - 4 * ι Λ)) := by
      rw [hc₀]; linear_combination (-(ι c₀ * ι ω₀)) * hτ
    have R2 : h * (τ ^ 2 - 4 * ι C₀) = 2 * ι c₀ * (ι ω₀ * τ - 4 * ι Λ) ^ 2 := by
      rw [hhτ]; linear_combination ι c₀ * (ι ω₀ * τ - 4 * ι Λ) * R1
    have R3 : (v - ι ω₀) * (τ ^ 2 - 4 * ι C₀) = 8 * (ι C₀ * ι ω₀ - ι Λ * τ) := by
      linear_combination τ * R1 - (τ ^ 2 - 4 * ι C₀) * hτ
    have hdτ : P.d τ ≠ 0 := by
      intro h0
      obtain ⟨τ₀, hτ₀⟩ := P.const _ h0
      by_cases hD : τ₀ ^ 2 - 4 * C₀ = 0
      · have hDF : τ ^ 2 - 4 * ι C₀ = 0 := by
          rw [← hτ₀]; have := congrArg ι hD
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
          exact this
        have hN : ι ω₀ * τ - 4 * ι Λ = 0 := by
          rw [hDF, mul_zero] at R1
          exact (mul_eq_zero.mp R1.symm).resolve_left h2F
        apply hdegF
        linear_combination ι ω₀ ^ 2 * hDF - (ι ω₀ * τ + 4 * ι Λ) * hN
      · apply hdh
        have hDF : τ ^ 2 - 4 * ι C₀ ≠ 0 := by
          rw [← hτ₀]; intro h1; apply hD; apply inj
          simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero]
          exact h1
        have : h = ι (2 * c₀ * (ω₀ * τ₀ - 4 * Λ) ^ 2 / (τ₀ ^ 2 - 4 * C₀)) := by
          simp only [map_div₀, map_mul, map_pow, map_sub, map_ofNat]
          rw [hτ₀, eq_div_iff hDF]; exact R2
        rw [this]; exact P.d_algebraMap _
    have hroots : ∀ c : C, c ≠ 0 → ∃ x : C, (2 * c₀ * ω₀ ^ 2 - c) * x ^ 2 +
        (-(16 * c₀ * ω₀ * Λ)) * x + (32 * c₀ * Λ ^ 2 + 4 * c * C₀) = 0 := by
      intro c hc
      apply exists_quadratic_root two_ne_zero
      by_cases hω : ω₀ = 0
      · left; rw [hω]; simpa using hc
      · right
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₀0) hω) hΛ)
    obtain ⟨xc, hxc⟩ : ∃ xc : C, Λ * xc = C₀ * ω₀ := ⟨C₀ * ω₀ / Λ, by field_simp⟩
    have both : ∀ x : C, ¬(x ^ 2 - 4 * C₀ = 0 ∧ ω₀ * x - 4 * Λ = 0) := fun x ⟨hD, hN⟩ =>
      hdeg (by linear_combination ω₀ ^ 2 * hD - (ω₀ * x + 4 * Λ) * hN)
    have hno : ¬(((2 * c₀ * ω₀ ^ 2 - c1) * xc ^ 2 +
        (-(16 * c₀ * ω₀ * Λ)) * xc + (32 * c₀ * Λ ^ 2 + 4 * c1 * C₀) = 0) ∧
        ((2 * c₀ * ω₀ ^ 2 - c2) * xc ^ 2 +
        (-(16 * c₀ * ω₀ * Λ)) * xc + (32 * c₀ * Λ ^ 2 + 4 * c2 * C₀) = 0)) := by
      rintro ⟨a1, a2⟩
      have hD : xc ^ 2 - 4 * C₀ = 0 := by
        have : (c1 - c2) * (xc ^ 2 - 4 * C₀) = 0 := by linear_combination a2 - a1
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12)
      have hN : ω₀ * xc - 4 * Λ = 0 := by
        have : 2 * c₀ * (ω₀ * xc - 4 * Λ) ^ 2 = 0 := by linear_combination a1 + c1 * hD
        exact pow_eq_zero_iff two_ne_zero |>.mp
          ((mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hc₀0))
      exact both xc ⟨hD, hN⟩
    have key : ∀ c : C, c ≠ 0 → ∀ θ₀ : C, (2 * c₀ * ω₀ ^ 2 - c) * θ₀ ^ 2 +
        (-(16 * c₀ * ω₀ * Λ)) * θ₀ + (32 * c₀ * Λ ^ 2 + 4 * c * C₀) = 0 → θ₀ ≠ xc →
        ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧
          V.valuation (h - ι c) < 1 ∧ V.valuation u = 1 ∧ V.valuation (P.d h) = 1 := by
      intro c hc θ₀ hq0 hne
      have hrel : 2 * c₀ * (ω₀ * θ₀ - 4 * Λ) ^ 2 = c * (θ₀ ^ 2 - 4 * C₀) := by
        linear_combination hq0
      have hD : θ₀ ^ 2 - 4 * C₀ ≠ 0 := by
        intro hD
        refine both θ₀ ⟨hD, ?_⟩
        rw [hD, mul_zero] at hrel
        exact pow_eq_zero_iff two_ne_zero |>.mp
          ((mul_eq_zero.mp hrel).resolve_left (mul_ne_zero two_ne_zero hc₀0))
      have hN : ω₀ * θ₀ - 4 * Λ ≠ 0 := by
        intro hN
        apply hD
        have : c * (θ₀ ^ 2 - 4 * C₀) = 0 := by rw [← hrel, hN]; ring
        exact (mul_eq_zero.mp this).resolve_left hc
      have hK : C₀ * ω₀ - Λ * θ₀ ≠ 0 := by
        intro h0
        apply hne
        have : Λ * (θ₀ - xc) = 0 := by linear_combination -h0 - hxc
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hΛ)
      obtain ⟨P', hξ, ⟨pt⟩⟩ := exists_flowPoint_at P hdτ θ₀
      have hunit : ∀ R : C[X], R.eval θ₀ ≠ 0 → pt.v (aeval τ R) = 1 := by
        intro R hR; have := pt.v_aeval_eq_one hR; rwa [hξ] at this
      have hsmall : ∀ R : C[X], R.eval θ₀ = 0 → pt.v (aeval τ R) < 1 := by
        intro R hR; have := pt.v_aeval_lt_one hR; rwa [hξ] at this
      have hDu : pt.v (aeval τ (quad 1 0 (-(4 * C₀)))) = 1 := by
        refine hunit _ ?_
        rw [eval_quad]; intro h0; exact hD (by linear_combination h0)
      refine target_finish pt hc e4 ?_ ?_ ?_
      · have e : u * aeval τ (quad 1 0 (-(4 * C₀))) = aeval τ (aff (2 * ω₀) (-(8 * Λ))) := by
          rw [aeval_aff, aeval_quad]
          simp only [map_mul, map_neg, map_ofNat, map_one, map_zero]
          linear_combination R1
        refine val_eq_one_of_mul_eq _ e hDu (hunit _ ?_)
        rw [eval_aff]; intro h0; exact hN (by linear_combination (1 / 2 : C) * h0)
      · have e : (v - ι ω₀) * aeval τ (quad 1 0 (-(4 * C₀))) =
            aeval τ (aff (-(8 * Λ)) (8 * C₀ * ω₀)) := by
          rw [aeval_aff, aeval_quad]
          simp only [map_mul, map_neg, map_ofNat, map_one, map_zero]
          linear_combination R3
        refine val_eq_one_of_mul_eq _ e hDu (hunit _ ?_)
        rw [eval_aff]; intro h0; exact hK (by linear_combination (1 / 8 : C) * h0)
      · have e : (h - ι c) * aeval τ (quad 1 0 (-(4 * C₀))) =
            aeval τ (quad (2 * c₀ * ω₀ ^ 2 - c) (-(16 * c₀ * ω₀ * Λ))
              (32 * c₀ * Λ ^ 2 + 4 * c * C₀)) := by
          rw [aeval_quad, aeval_quad]
          simp only [map_mul, map_neg, map_ofNat, map_one, map_zero, map_sub, map_add, map_pow]
          linear_combination R2
        exact val_lt_one_of_mul_eq _ e hDu (hsmall _ (by rw [eval_quad]; exact hq0))
    rcases choose_root (hroots c1 hc1) (hroots c2 hc2) hno with ⟨x, hx, hne⟩ | ⟨x, hx, hne⟩
    · exact ⟨c1, Or.inl rfl, key c1 hc1 x hx hne⟩
    · exact ⟨c2, Or.inr rfl, key c2 hc2 x hx hne⟩

end Target


/-! ## `δ = 0`: exclusion, and the combined statement -/

section Final

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ι" => algebraMap C F

omit [CharZero C] in
lemma val_const_eq_one (V : ValuationSubring F) (hCV : ∀ a : C, ι a ∈ V) {a : C} (ha : a ≠ 0) :
    V.valuation (ι a) = 1 := by
  have hle : ∀ b : C, V.valuation (ι b) ≤ 1 := fun b => (V.valuation_le_one_iff _).mpr (hCV b)
  refine le_antisymm (hle a) ?_
  have h1 : V.valuation (ι a) * V.valuation (ι a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : V.ValueGroup) = V.valuation (ι a) * V.valuation (ι a⁻¹) := h1.symm
    _ ≤ V.valuation (ι a) * 1 := mul_le_mul' le_rfl (hle _)
    _ = V.valuation (ι a) := mul_one _

/-- The Newtonian matrix of a triple as a function of the index. -/
def triF (g01 g02 g12 : C) (x : Fin 3 → C) : Fin 3 → C :=
  ![(triN g01 g02 g12 (x 0) (x 1) (x 2)).1, (triN g01 g02 g12 (x 0) (x 1) (x 2)).2.1,
    (triN g01 g02 g12 (x 0) (x 1) (x 2)).2.2]

omit [CharZero C] in
/-- A column `f x` (constant `x ≠ 0`) solving `(f x)'' = γ E N (f x)` makes `x` an eigenvector. -/
lemma eigen_of_newton (P : FlowCoeff C F) {f E : F} {γ : C} (hγ : γ ≠ 0) (hE0 : E ≠ 0)
    (hf0 : f ≠ 0) {x N : Fin 3 → C} (hx : ∃ i, x i ≠ 0)
    (hN : ∀ i, P.d (P.d f) * ι (x i) = ι γ * E * f * ι (N i)) :
    ∃ l : C, (∀ i, N i = l * x i) ∧ P.d (P.d f) = ι (γ * l) * E * f := by
  have inj := (algebraMap C F).injective
  obtain ⟨i₀, hi₀⟩ := hx
  have hxF : ι (x i₀) ≠ 0 := (_root_.map_ne_zero _).mpr hi₀
  have hne : ι γ * E * f ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hγ) hE0) hf0
  have hcross : ∀ i, N i * x i₀ = N i₀ * x i := by
    intro i
    apply inj
    simp only [map_mul]
    apply mul_left_cancel₀ hne
    linear_combination (-ι (x i₀)) * hN i + ι (x i) * hN i₀
  refine ⟨N i₀ / x i₀, fun i => ?_, ?_⟩
  · field_simp; exact hcross i
  · apply mul_right_cancel₀ hxF
    rw [hN i₀]
    have : ι (N i₀) = ι (N i₀ / x i₀) * ι (x i₀) := by
      rw [← map_mul]; congr 1; field_simp
    rw [this, map_mul]; ring

variable [IsAlgClosed C]

/-- **Section 4.12, `δ = 0`, reduced form** (Section `sec:d2-tangent-finite-triangle`). Critical pair `h, k` with
`h'' = Λ u⁻³ h`, `k'' = Λ u⁻³ k`, `u² = h k`, `Λ ≠ 0`, `h` varying; `p` has nonzero distinct
entries; exterior squares `w (w + h p_i)`. `hreg` is the continuation statement (Section `sec:d2-tangent-finite-triangle`):
if `h` attains a target value `-w/p_i` at a regular point with `u ≠ 0`, `h' ≠ 0`,
then at some point where `h` takes this value the order-`s` coefficient `U - U_ext` of the
interior reciprocal sum is bounded. -/
theorem triangle_delta_zero (P : FlowCoeff C F) {h k u E : F} {Λ w : C} (hΛ : Λ ≠ 0)
    (hw : w ≠ 0) {p : Fin 3 → C} (hp_inj : Function.Injective p) (hp0 : ∀ i, p i ≠ 0)
    (hu : u ^ 2 = h * k) (hE : E * u ^ 3 = 1)
    (hh : P.d (P.d h) = ι Λ * E * h) (hk : P.d (P.d k) = ι Λ * E * k)
    (hdh : P.d h ≠ 0)
    (ρ : Fin 3 → F) (hρ : ∀ i, ρ i ^ 2 = ι w * (ι w + h * ι (p i))) (U : C)
    (hreg : ∀ c : C, (∃ i, c * p i = -w) →
      (∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation u = 1 ∧ V.valuation (P.d h) = 1) →
      ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation (ι U - ∑ i, (ρ i)⁻¹) ≤ 1) : False := by
  obtain ⟨c, hcdef⟩ : ∃ c : Fin 3 → C, ∀ i, c i * p i = -w :=
    ⟨fun i => -w / p i, fun i => by have := hp0 i; field_simp⟩
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h0
    have := hcdef i
    rw [h0, zero_mul] at this
    exact hw (by linear_combination this)
  have hc01 : c 0 ≠ c 1 := by
    intro h
    have h1 := hcdef 0
    have h2 := hcdef 1
    rw [← h] at h2
    have : c 0 * (p 0 - p 1) = 0 := by linear_combination h1 - h2
    have := hp_inj (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hc0 0)))
    exact absurd this (by decide)
  obtain ⟨c', hc', hV⟩ := exists_regular_target P hΛ hu hE hh hk hdh (hc0 0) (hc0 1) hc01
  obtain ⟨s, hs⟩ : ∃ s, c' = c s := by
    rcases hc' with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  rw [hs] at hV
  obtain ⟨V, hCV, hhc, hG⟩ := hreg (c s) ⟨s, hcdef s⟩ hV
  have hconst : ∀ a : C, V.valuation (ι a) ≤ 1 := fun a => (V.valuation_le_one_iff _).mpr (hCV a)
  have hgen : ∀ l, ρ l ^ 2 = ι (w * p l) * (h - ι (c s)) + ι (w * (w + c s * p l)) := by
    intro l; rw [hρ]; simp only [map_mul, map_add]; ring
  have hsmall : ∀ l, V.valuation (ι (w * p l) * (h - ι (c s))) < 1 := by
    intro l
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' (hconst _) le_rfl) (by rw [one_mul]; exact hhc)
  refine pole_sum_not_integral V.valuation ρ s ?_ ?_ ?_ (hconst U) hG
  · intro h0
    have h1 := hgen s
    have h2 : w * (w + c s * p s) = 0 := by rw [hcdef s]; ring
    rw [h0, h2, map_zero, add_zero] at h1
    have h3 : ι (w * p s) ≠ 0 := (_root_.map_ne_zero _).mpr (mul_ne_zero hw (hp0 s))
    have h4 : h - ι (c s) = 0 := (mul_eq_zero.mp (by simpa using h1.symm)).resolve_left h3
    apply hdh
    rw [sub_eq_zero.mp h4]; exact P.d_algebraMap _
  · have h2 : w * (w + c s * p s) = 0 := by rw [hcdef s]; ring
    rw [hgen s, h2, map_zero, add_zero]
    exact hsmall s
  · intro l hl
    rw [hgen l]
    have hne : w * (w + c s * p l) ≠ 0 := by
      refine mul_ne_zero hw ?_
      intro h0
      apply hl; apply hp_inj
      have : c s * (p l - p s) = 0 := by linear_combination h0 - hcdef s
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hc0 s))
    have h1 := val_const_eq_one V hCV hne
    rw [← h1]
    exact Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hsmall l)

/-- **Section 4.12, `δ = 0`** (Section `sec:d2-tangent-finite-triangle`). The leading divided columns are `h p`, `k q`
(constant ratios, Section 4.10) with constant centered `p, q`; the leading signed lengths are
`u c_ij`, `u² = h k`, `c_ij² = (p_i - p_j)(q_i - q_j)`, with zero signed potential
`Σ 1 / c_ij = 0`; both columns solve the divided Newtonian system
`(h p)'' = γ u⁻³ N (h p)`, `(k q)'' = γ u⁻³ N (k q)` (`N` with weights `c_ij⁻³`, `γ ≠ 0` the
normalization constant); `h` varies; exterior squares `w (w + h p_i)`; `hreg` as in
`triangle_delta_zero`. -/
theorem triangle_critical (P : FlowCoeff C F) {h k u E : F} {γ w : C} (hγ : γ ≠ 0)
    (hw : w ≠ 0) {p q : Fin 3 → C} (hp : p 0 + p 1 + p 2 = 0) (hq : q 0 + q 1 + q 2 = 0)
    {c01 c02 c12 : C} (h01 : c01 ^ 2 = (p 0 - p 1) * (q 0 - q 1))
    (h02 : c02 ^ 2 = (p 0 - p 2) * (q 0 - q 2)) (h12 : c12 ^ 2 = (p 1 - p 2) * (q 1 - q 2))
    (n01 : c01 ≠ 0) (n02 : c02 ≠ 0) (n12 : c12 ≠ 0) (hrec : c01⁻¹ + c02⁻¹ + c12⁻¹ = 0)
    (hu : u ^ 2 = h * k) (hE : E * u ^ 3 = 1)
    (hNP : ∀ i, P.d (P.d h) * ι (p i) =
      ι γ * E * h * ι (triF (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ p i))
    (hNM : ∀ i, P.d (P.d k) * ι (q i) =
      ι γ * E * k * ι (triF (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ q i))
    (hdh : P.d h ≠ 0)
    (ρ : Fin 3 → F) (hρ : ∀ i, ρ i ^ 2 = ι w * (ι w + h * ι (p i))) (U : C)
    (hreg : ∀ c : C, (∃ i, c * p i = -w) →
      (∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation u = 1 ∧ V.valuation (P.d h) = 1) →
      ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation (ι U - ∑ i, (ρ i)⁻¹) ≤ 1) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hE
  have hE0 : E ≠ 0 := by rintro rfl; simp at hE
  have hh0 : h ≠ 0 := by rintro rfl; simp at hdh
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [mul_zero] at hu; exact hu0 (pow_eq_zero_iff two_ne_zero |>.mp hu)
  have hpx : ∃ i, p i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon 0, hcon 1, sub_zero, zero_mul] at h01
    exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  have hqx : ∃ i, q i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon 0, hcon 1, sub_zero, mul_zero] at h01
    exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  obtain ⟨lp, hlp, hh⟩ := eigen_of_newton P hγ hE0 hh0 hpx hNP
  obtain ⟨lq, hlq, hk⟩ := eigen_of_newton P hγ hE0 hk0 hqx hNM
  have eP : triN (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ (p 0) (p 1) (p 2) =
      (lp * p 0, lp * p 1, lp * p 2) := by
    have a0 := hlp 0
    have a1 := hlp 1
    have a2 := hlp 2
    simp only [triF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2
    exact Prod.ext a0 (Prod.ext a1 a2)
  have eQ : triN (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ (q 0) (q 1) (q 2) =
      (lq * q 0, lq * q 1, lq * q 2) := by
    have a0 := hlq 0
    have a1 := hlq 1
    have a2 := hlq 2
    simp only [triF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2
    exact Prod.ext a0 (Prod.ext a1 a2)
  obtain ⟨hlpq, hlp0, ⟨z0, z1, z2⟩, ⟨d01, d12, d02⟩⟩ :=
    critical_triangle_constants hp hq h01 h02 h12 n01 n02 n12 hrec eP eQ
  have hp0 : ∀ i, p i ≠ 0 := by
    intro i; fin_cases i
    · exact z0
    · exact z1
    · exact z2
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first | exact d01 hij | exact d12 hij | exact d02 hij | exact d01 hij.symm | exact d12 hij.symm | exact d02 hij.symm)
  rw [← hlpq] at hk
  exact triangle_delta_zero P (mul_ne_zero hγ hlp0) hw hp_inj hp0 hu hE hh hk hdh ρ hρ U hreg

/-- **Leading-coefficient data of an isolated nontrue triangle on a tangential divisor**
(Section 4.12): one of the three cases `δ < 0`, `δ > 0`, `δ = 0`, each with the coefficient
identities and continuation statements the TeX derives in the flow box. -/
def TriangleLeading (P : FlowCoeff C F) : Prop :=
  (∃ d1 d2 e1 e2 b12 b13 b23 : F,
    b12 ^ 2 = d1 * e1 ∧ b13 ^ 2 = d2 * e2 ∧ b23 ^ 2 = (d2 - d1) * (e2 - e1) ∧
    b12 ≠ 0 ∧ b13 ≠ 0 ∧ b23 ≠ 0 ∧
    d1 * (b12 ^ 3)⁻¹ + d2 * (b13 ^ 3)⁻¹ = 0 ∧
    -d1 * (b12 ^ 3)⁻¹ + (d2 - d1) * (b23 ^ 3)⁻¹ = 0 ∧
    e1 * (b12 ^ 3)⁻¹ + e2 * (b13 ^ 3)⁻¹ = 0) ∨
  (∃ (w : C) (p : Fin 3 → C) (a b a' b' : C) (ρ : Fin 3 → F) (U : C),
    w ≠ 0 ∧ Function.Injective p ∧ a ≠ 0 ∧ ¬(a' = 0 ∧ b' = 0) ∧
    (∀ i, ρ i ^ 2 = ι w * (ι w + aeval P.ξ (aff a b) * ι (p i))) ∧
    ∀ x₀ : C, (a * x₀ + b) * (a' * x₀ + b') ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (ι U - ∑ i, (ρ i)⁻¹) ≤ 1) ∨
  (∃ (h k u E : F) (γ w : C) (p q : Fin 3 → C) (c01 c02 c12 : C) (ρ : Fin 3 → F) (U : C),
    γ ≠ 0 ∧ w ≠ 0 ∧ p 0 + p 1 + p 2 = 0 ∧ q 0 + q 1 + q 2 = 0 ∧
    c01 ^ 2 = (p 0 - p 1) * (q 0 - q 1) ∧ c02 ^ 2 = (p 0 - p 2) * (q 0 - q 2) ∧
    c12 ^ 2 = (p 1 - p 2) * (q 1 - q 2) ∧ c01 ≠ 0 ∧ c02 ≠ 0 ∧ c12 ≠ 0 ∧
    c01⁻¹ + c02⁻¹ + c12⁻¹ = 0 ∧ u ^ 2 = h * k ∧ E * u ^ 3 = 1 ∧
    (∀ i, P.d (P.d h) * ι (p i) =
      ι γ * E * h * ι (triF (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ p i)) ∧
    (∀ i, P.d (P.d k) * ι (q i) =
      ι γ * E * k * ι (triF (c01 ^ 3)⁻¹ (c02 ^ 3)⁻¹ (c12 ^ 3)⁻¹ q i)) ∧
    P.d h ≠ 0 ∧ (∀ i, ρ i ^ 2 = ι w * (ι w + h * ι (p i))) ∧
    ∀ c : C, (∃ i, c * p i = -w) →
      (∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation u = 1 ∧ V.valuation (P.d h) = 1) →
      ∃ V : ValuationSubring F, (∀ a : C, ι a ∈ V) ∧ V.valuation (h - ι c) < 1 ∧
        V.valuation (ι U - ∑ i, (ρ i)⁻¹) ≤ 1)

/-- **An isolated nontrue triangle cannot be tangential** (Section 4.12), at the level of the
leading flow-box coefficients. -/
theorem TriangleLeading.false {P : FlowCoeff C F} (H : TriangleLeading P) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  rcases H with H | H | H
  · obtain ⟨d1, d2, e1, e2, b12, b13, b23, h12, h13, h23, n12, n13, n23, f1, f2, f3⟩ := H
    exact triangle_force_kernel h12 h13 h23 n12 n13 n23 f1 f2 f3
  · obtain ⟨w, p, a, b, a', b', ρ, U, hw, hp, ha, hk, hρ, hreg⟩ := H
    exact triangle_delta_pos P hw hp ha hk ρ hρ U hreg
  · obtain ⟨h, k, u, E, γ, w, p, q, c01, c02, c12, ρ, U, hγ, hw, hp, hq, h01, h02, h12, n01, n02,
      n12, hrec, hu, hE, hNP, hNM, hdh, hρ, hreg⟩ := H
    exact triangle_critical P hγ hw hp hq h01 h02 h12 n01 n02 n12 hrec hu hE hNP hNM hdh ρ hρ U
      hreg

/-- **Hypothesis `hA` of `no_complementary_pole`** (exact shape), from the leading data of
Section 4.12: it suffices that the pattern `A` (an isolated nontrue triangle) forces
`TriangleLeading` in the flow box. -/
theorem hA_of_triangleLeading [DecidableEq F] (FC : FlowCoeff C F) (Pc Mc : Fin 4 → F)
    (hlead : PatternA (DimTwoGraphs.eqMask Pc) (DimTwoGraphs.eqMask Mc) → TriangleLeading FC) :
    PatternA (DimTwoGraphs.eqMask Pc) (DimTwoGraphs.eqMask Mc) → False :=
  fun h => (hlead h).false

end Final

end DimTwoTangent
end Saari.EqualMass
