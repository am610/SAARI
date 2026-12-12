import Saari.EqualMassDimTwo.TangentDisjoint
import Saari.EqualMassDimTwo.TangentCombined
import Saari.EqualMassDimTwo.TanPoly

/-!
# Equal-Mass (`no_dim_two`): adjacent binary zeros on a tangential divisor (`0 sorry`)

`saari_equal_mass.tex` Section 4.5 (`sec:d2-tangent-adjacent`), at the level of the leading flow-box coefficients
(same style as `Saari.EqualMassDimTwo.TangentDisjoint`).  Notation of the TeX: the two vanishing edges meet at
body one; `h, k` are the limiting large circular components of `q₂ - q₁`, `q₃ - q₁`; `B = β²` is the
common divided squared length, `B/h`, `B/k` the divided small components; `(x, y)` is body four
relative to body one, so that the four exterior squares and the inertia equation are

`-hk`, `xy`, `(x - h) y`, `x (y - k)`,   `3xy - hy - kx - hk = ι` (`ι = 4` in the TeX).

Proved here (hypotheses = the coefficient identities the TeX derives from Newton's equations):

* `adjacent_critical` (`δ = 2n`, Section `sec:d2-tangent-adjacent`): the critical oscillator
  `(B/h)'' = μ k B^{-3/2}`, `(B/k)'' = -μ h B^{-3/2}` with affine `h, k` is impossible.
* `adjacent_small` (`0 < j = δ - 2n < n`, Section `sec:d2-tangent-adjacent`): affine components,
  `4 T' B^{-3/2} - 3 T B^{-5/2} B' = 0` and polynomial exterior potential: impossible.
* `adjacent_large` (`j ≥ n`, Section `sec:d2-tangent-adjacent`): affine components and
  `(β³ (U - U_ext))''' = λ (4 T' B^{-3/2} - 3 T B^{-5/2} B')`: impossible.
* `AdjacentLeading`, `AdjacentLeading.false`, and `adjacent_excluded`: the exact shape of the
  hypothesis `hAdjacent` of `no_complementary_pole`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

noncomputable section

/-! ## The critical oscillator (`δ = 2n`) -/

omit [CharZero C] in
lemma d_ofNat (D : Derivation C F F) (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : F) = 0 := by
  rw [← map_ofNat (algebraMap C F) n]; exact D.map_algebraMap _

/-- Core of Section 4.5, `δ = 2n` (Section `sec:d2-tangent-adjacent`), with `E` standing for `μ B^{-3/2}`. -/
private theorem critical_core (D : Derivation C F F) {h k p q B E M : F}
    (hh0 : h ≠ 0) (hk0 : k ≠ 0) (hB0 : B ≠ 0) (hE0 : E ≠ 0)
    (hh : D (D h) = 0) (hk : D (D k) = 0) (hhp : h * p = B) (hkq : k * q = B)
    (hp : D (D p) = k * E) (hq : D (D q) = -(h * E))
    (hEB : 2 * (D E * B) = -3 * D B * E)
    (hM : E ^ 2 * B ^ 3 = M) (hDM : D M = 0) (hM0 : M ≠ 0) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have L1 : D B = h * D p + p * D h := by rw [← hhp, D.leibniz]; simp only [smul_eq_mul]
  have L1' : D B = k * D q + q * D k := by rw [← hkq, D.leibniz]; simp only [smul_eq_mul]
  have L2 : D (D B) = h * (k * E) + 2 * D h * D p := by
    rw [← hhp, DimTwoTan.derivation_two_mul, hh, hp]; ring
  have L2' : D (D B) = -(k * (h * E)) + 2 * D k * D q := by
    rw [← hkq, DimTwoTan.derivation_two_mul, hk, hq]; ring
  by_cases hW : D k * h - D h * k = 0
  · -- proportional `h, k`
    have key : 2 * (h ^ 2 * k * (h * k * E)) = 0 := by
      linear_combination (h ^ 2 * k) * (L2' - L2) + 2 * (h * k * D q - k * D h * q) * hW
        + 2 * h * k * D h * (L1 - L1') + 2 * k * (D h) ^ 2 * (hhp - hkq)
    have : h ^ 2 * k * (h * k * E) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hh0) hk0) (mul_ne_zero (mul_ne_zero hh0 hk0) hE0)
    exact this ((mul_eq_zero.mp key).resolve_left two_ne_zero)
  · obtain ⟨W0, hW0⟩ : ∃ W0, W0 = D k * h - D h * k := ⟨_, rfl⟩
    rw [← hW0] at hW
    have hDW : D W0 = 0 := by
      rw [hW0, map_sub, D.leibniz, D.leibniz, hh, hk]; simp only [smul_eq_mul]; ring
    obtain ⟨H, hH⟩ : ∃ H, H = D h / h := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = D k / k := ⟨_, rfl⟩
    have hHh : H * h = D h := by rw [hH]; field_simp
    have hGk : G * k = D k := by rw [hG]; field_simp
    have hS : D (H + G) = -(H ^ 2 + G ^ 2) := by
      have := DimTwoTan.oscillator_sum_log_deriv D (Ah := 0) (Ak := 0) (h := h) (k := k)
        (by rw [hh]; ring) (by rw [hk]; ring) hh0 hk0
      rw [← hH, ← hG] at this
      rw [this]; ring
    have e1 : D (D B) = h * k * E + 2 * H * D B - 2 * H ^ 2 * B := by
      linear_combination L2 - 2 * H * L1 - 2 * H ^ 2 * hhp + (2 * H * p - 2 * D p) * hHh
    have e2 : D (D B) = -(h * k * E) + 2 * G * D B - 2 * G ^ 2 * B := by
      linear_combination L2' - 2 * G * L1' - 2 * G ^ 2 * hkq + (2 * G * q - 2 * D q) * hGk
    have hfirst : D (D B) = (H + G) * D B - (H ^ 2 + G ^ 2) * B := by
      linear_combination (1 / 2 : F) * e1 + (1 / 2 : F) * e2
    obtain ⟨Fv, hFv⟩ : ∃ Fv, Fv = (h * k) ^ 2 * W0⁻¹ := ⟨_, rfl⟩
    have hFW : Fv * W0 = (h * k) ^ 2 := by rw [hFv]; field_simp
    have hDT : D (h * k) = h * k * (H + G) := by
      rw [D.leibniz]; simp only [smul_eq_mul]; linear_combination -h * hGk - k * hHh
    have hWeq : W0 * (D B - (H + G) * B) = (h * k) ^ 2 * E := by
      rw [hW0]
      linear_combination (D B - (H + G) * B) * (k * hHh - h * hGk) + (h * k / 2) * (e1 - e2)
    have hsecond : D B - (H + G) * B = Fv * E := by
      apply mul_left_cancel₀ hW
      rw [hWeq]; linear_combination -E * hFW
    have hF : D Fv = 2 * (H + G) * Fv := by
      have h1 := congrArg D hFW
      rw [D.leibniz, hDW, pow_two, D.leibniz, hDT] at h1
      simp only [smul_eq_mul, mul_zero, zero_add] at h1
      apply mul_left_cancel₀ hW
      linear_combination h1 - 2 * (H + G) * hFW
    have hFv0 : Fv ≠ 0 := by
      rw [hFv]; exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hh0 hk0)) (inv_ne_zero hW)
    obtain ⟨c1, c2⟩ := DimTwoTan.critical_oscillator_balance D hS hfirst hsecond hF hEB
      (mul_ne_zero hFv0 hE0)
    have hT0 : h * k ≠ 0 := mul_ne_zero hh0 hk0
    have c1' : 3 * D B * (h * k) = 4 * B * D (h * k) := by
      linear_combination (h * k) * c1 - 4 * B * hDT
    have c2' : 3 * (h * k) ^ 3 * E = W0 * D (h * k) * B := by
      linear_combination (W0 * (h * k)) * c2 - 3 * (h * k) * E * hFW - W0 * B * hDT
    have e9 : 9 * ((h * k) ^ 6 * M) = W0 ^ 2 * D (h * k) ^ 2 * B ^ 5 := by
      linear_combination (3 * (h * k) ^ 3 * E + W0 * D (h * k) * B) * B ^ 3 * c2'
        - 9 * (h * k) ^ 6 * hM
    obtain ⟨T, hT⟩ : ∃ T, T = h * k := ⟨_, rfl⟩
    rw [← hT] at c1' c2' e9 hT0
    have hDT0 : D T ≠ 0 := by
      intro h0
      rw [h0] at e9
      have : (9 : F) * (T ^ 6 * M) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 6 hT0) hM0)
      apply this; rw [e9]; ring
    have hDDDT : D (D (D T)) = 0 := by
      rw [hT, DimTwoTan.derivation_three_mul, hh, hk]; simp
    have h9 : 9 * (6 * T ^ 5 * D T * M) =
        W0 ^ 2 * (2 * D T * D (D T) * B ^ 5 + 5 * D T ^ 2 * B ^ 4 * D B) := by
      have h1 := congrArg D e9
      simp only [D.leibniz, D.leibniz_pow, hDM, hDW, (d_ofNat D 9 : D (9 : F) = 0), smul_eq_mul, nsmul_eq_mul] at h1
      push_cast at h1
      linear_combination h1
    have star : T * D (D T) + T * D (D T) + T * D (D T) + D T ^ 2 = 0 := by
      have h1 : 2 * (W0 ^ 2 * B ^ 5 * D T) * (T * D (D T) + T * D (D T) + T * D (D T) + D T ^ 2)
          = 0 := by
        linear_combination (-3 * T) * h9 - 5 * W0 ^ 2 * D T ^ 2 * B ^ 4 * c1' + 18 * D T * e9
      have h2 : 2 * (W0 ^ 2 * B ^ 5 * D T) ≠ 0 :=
        mul_ne_zero two_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hW) (pow_ne_zero 5 hB0)) hDT0)
      exact (mul_eq_zero.mp h1).resolve_left h2
    have h5 : 5 * (D T * D (D T)) = 0 := by
      have h1 := congrArg D star
      simp only [map_add, D.leibniz, D.leibniz_pow, hDDDT, smul_eq_mul, nsmul_eq_mul, map_zero] at h1
      push_cast at h1
      linear_combination h1
    have hDDT : D (D T) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left (by norm_num))).resolve_left hDT0
    rw [hDDT] at star
    apply hDT0
    have : D T ^ 2 = 0 := by linear_combination star
    exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- **Section 4.5, `δ = 2n`** (Section `sec:d2-tangent-adjacent`): the critical oscillator. `h, k` are affine in the
fast time and the divided small components satisfy
`(B/h)'' = μ k B^{-3/2}`, `(B/k)'' = -μ h B^{-3/2}` (`B = β²`, `B^{-3/2} = β⁻³`, `μ ≠ 0` a constant;
`μ = 1` in the TeX normalization). Impossible. -/
theorem adjacent_critical (D : Derivation C F F) {h k β : F} (μ : C) (hμ : μ ≠ 0)
    (hh0 : h ≠ 0) (hk0 : k ≠ 0) (hβ0 : β ≠ 0)
    (hh : D (D h) = 0) (hk : D (D k) = 0)
    (hp : D (D (β ^ 2 / h)) = algebraMap C F μ * k * β⁻¹ ^ 3)
    (hq : D (D (β ^ 2 / k)) = -(algebraMap C F μ * h * β⁻¹ ^ 3)) : False := by
  have hm0 : algebraMap C F μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
  have hB0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hE0 : algebraMap C F μ * β⁻¹ ^ 3 ≠ 0 := mul_ne_zero hm0 (pow_ne_zero 3 (inv_ne_zero hβ0))
  have hEβ : algebraMap C F μ * β⁻¹ ^ 3 * β ^ 3 = algebraMap C F μ := by field_simp
  have hEB : 2 * (D (algebraMap C F μ * β⁻¹ ^ 3) * β ^ 2) =
      -3 * D (β ^ 2) * (algebraMap C F μ * β⁻¹ ^ 3) := by
    obtain ⟨E, hE⟩ : ∃ E, E = algebraMap C F μ * β⁻¹ ^ 3 := ⟨_, rfl⟩
    rw [← hE] at hEβ ⊢
    have h1 := congrArg D hEβ
    rw [D.leibniz, D.map_algebraMap] at h1
    simp only [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h1 ⊢
    push_cast at h1 ⊢
    simp only [pow_one] at h1 ⊢
    apply mul_right_cancel₀ hβ0
    linear_combination 2 * h1
  refine critical_core D hh0 hk0 hB0 hE0 hh hk (p := β ^ 2 / h) (q := β ^ 2 / k)
    (by field_simp) (by field_simp) (by rw [hp]; ring) (by rw [hq]; ring) hEB
    (M := algebraMap C F (μ ^ 2)) ?_ (D.map_algebraMap _) ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hμ))
  rw [map_pow]; field_simp

/-! ## Exterior poles for squares that are products of two affine factors -/

section Poles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- vanishing order at `t₀` of the `i`-th square `(α1 X + γ1)(α2 X + γ2)`. -/
def ordAt (α1 γ1 α2 γ2 : ι → C) (t₀ : C) (i : ι) : ℕ :=
  vord (α1 i) (γ1 i) t₀ + vord (α2 i) (γ2 i) t₀

/-- value at `t₀` of the cofactor of the `i`-th square. -/
def cofAt (α1 γ1 α2 γ2 : ι → C) (t₀ : C) (i : ι) : C :=
  (cof (α1 i) (γ1 i) t₀).eval t₀ * (cof (α2 i) (γ2 i) t₀).eval t₀

variable {P : FlowCoeff C F} {t₀ : C} (pt : FlowPoint P t₀)
variable {β : F} {BP : C[X]} (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval t₀ ≠ 0)
variable {ρ : ι → F} (hρ₀ : ∀ i, ρ i ≠ 0) {α1 γ1 α2 γ2 : ι → C}
variable (hρ : ∀ i, ρ i ^ 2 = aeval P.ξ (aff (α1 i) (γ1 i) * aff (α2 i) (γ2 i)))

include hρ₀ hρ in
omit [CharZero C] [Fintype ι] [DecidableEq ι] in
lemma aff_factors_ne_zero (i : ι) : aff (α1 i) (γ1 i) ≠ 0 ∧ aff (α2 i) (γ2 i) ≠ 0 := by
  constructor <;> intro h0 <;>
  · have := hρ i
    rw [h0] at this
    simp only [zero_mul, mul_zero, map_zero] at this
    exact hρ₀ i (pow_eq_zero_iff two_ne_zero |>.mp this)

include hρ in
omit [CharZero C] [Fintype ι] [DecidableEq ι] in
private lemma sq_factor (i : ι) :
    ρ i ^ 2 = aeval P.ξ ((X - Polynomial.C t₀) ^ ordAt α1 γ1 α2 γ2 t₀ i *
      (cof (α1 i) (γ1 i) t₀ * cof (α2 i) (γ2 i) t₀)) := by
  rw [hρ]
  congr 1
  conv_lhs => rw [aff_factor (α1 i) (γ1 i) t₀, aff_factor (α2 i) (γ2 i) t₀]
  simp only [ordAt, pow_add]; ring

include hρ₀ hρ in
omit [CharZero C] [Fintype ι] [DecidableEq ι] in
private lemma cof_ne (i : ι) :
    (cof (α1 i) (γ1 i) t₀ * cof (α2 i) (γ2 i) t₀).eval t₀ ≠ 0 := by
  rw [eval_mul]
  exact mul_ne_zero (cof_eval_ne (aff_factors_ne_zero hρ₀ hρ i).1)
    (cof_eval_ne (aff_factors_ne_zero hρ₀ hρ i).2)

include hβ hB₀ hρ₀ hρ in
/-- a unique square of maximal positive vanishing order at a point with `B ≠ 0` is impossible. -/
theorem pole_unique (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1) (i₀ : ι)
    (he₀ : 0 < ordAt α1 γ1 α2 γ2 t₀ i₀)
    (hdom : ∀ i, i ≠ i₀ → ordAt α1 γ1 α2 γ2 t₀ i < ordAt α1 γ1 α2 γ2 t₀ i₀) : False :=
  pt.ext_pole_unique hβ hB₀ (sq_factor hρ) hρ₀ (cof_ne hρ₀ hρ) hY i₀ he₀ hdom

include hβ hB₀ hρ₀ hρ in
/-- two squares of maximal positive vanishing order with distinct cofactor values are impossible. -/
theorem pole_double (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1) (i₁ i₂ : ι)
    (h12 : i₁ ≠ i₂) (he₁ : 0 < ordAt α1 γ1 α2 γ2 t₀ i₁)
    (he : ordAt α1 γ1 α2 γ2 t₀ i₂ = ordAt α1 γ1 α2 γ2 t₀ i₁)
    (hne : cofAt α1 γ1 α2 γ2 t₀ i₁ ≠ cofAt α1 γ1 α2 γ2 t₀ i₂)
    (hdom : ∀ i, i ≠ i₁ → i ≠ i₂ → ordAt α1 γ1 α2 γ2 t₀ i < ordAt α1 γ1 α2 γ2 t₀ i₁) : False := by
  refine pt.ext_pole_double hβ hB₀ (sq_factor hρ) hρ₀ (cof_ne hρ₀ hρ) hY i₁ i₂ h12 he₁ he ?_ hdom
  rw [eval_mul, eval_mul]; exact hne

include hβ hB₀ in
omit [DecidableEq ι] in
/-- The potential identity with an integral right-hand side makes the sum of the third derivatives
of the exterior terms integral (generalizes `FlowPoint.sum_integral`). -/
theorem sum_integral_of (U : C) {Y : F} (hYv : pt.v Y ≤ 1)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) = Y) :
    pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1 := by
  obtain ⟨hs, -⟩ := pt.beta_sm hβ hB₀
  have hC := pt.v_const
  have e1 : ∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹))) =
      algebraMap C F U * P.d (P.d (P.d (β ^ 3))) - Y := by
    rw [← hthird, mul_sub, Finset.mul_sum]
    simp only [map_sub, map_sum]
    have : P.d (P.d (P.d (β ^ 3 * algebraMap C F U))) =
        algebraMap C F U * P.d (P.d (P.d (β ^ 3))) := by
      rw [mul_comm (β ^ 3)]
      simp only [P.d.leibniz, smul_eq_mul, P.d_algebraMap, mul_zero, add_zero]
    rw [this]; ring
  rw [e1]
  have hb3 : Sm pt.v P.d 3 (β ^ 3) := hs.pow hC 3
  have A : Sm pt.v P.d 0 (algebraMap C F U * P.d (P.d (P.d (β ^ 3)))) := Sm.mul (hC U) hb3.2.2.2
  exact A.sub hYv

end Poles

/-! ## The root constraint (Section `sec:d2-tangent-adjacent`) -/

/-- first-factor coefficients of the four exterior squares `-hk, xy, (x-h)y, x(y-k)`. -/
def adjA (h x : C) : Fin 4 → C := ![-h, x, x - h, x]

/-- second-factor coefficients of the four exterior squares. -/
def adjB (k y : C) : Fin 4 → C := ![k, y, y, y - k]

omit [CharZero C] in
lemma aff_neg (a b : C) : aff (-a) (-b) = -aff a b := by simp only [aff, map_neg]; ring

omit [CharZero C] in
lemma aff_sub (a b c d : C) : aff (a - c) (b - d) = aff a b - aff c d := by
  simp only [aff, map_sub]; ring

omit [CharZero C] in
lemma slope_ne_zero_of_root {α γ x : C} (h : aff α γ ≠ 0) (hx : α * x + γ = 0) : α ≠ 0 := by
  rintro rfl
  apply h
  have : γ = 0 := by simpa using hx
  rw [this]; exact aff_zero_zero

/-- **Root constraint** (Section 4.5, `sec:d2-tangent-adjacent`). At a finite point `t₀` with `B(t₀) ≠ 0`
(hence `h, k ≠ 0` there) at which the third derivative of the exterior potential terms is
integral, none of `x, y, x - h, y - k` vanishes: otherwise some exterior reciprocal has an
uncancelled pole there. -/
theorem adjacent_root_constraint {P : FlowCoeff C F} {t₀ : C} (pt : FlowPoint P t₀)
    {β : F} {BP : C[X]} (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval t₀ ≠ 0)
    {ρ : Fin 4 → F} (hρ₀ : ∀ i, ρ i ≠ 0) {h1 h0 k1 k0 x1 x0 y1 y0 ι : C}
    (hρ : ∀ i, ρ i ^ 2 =
      aeval P.ξ (aff (adjA h1 x1 i) (adjA h0 x0 i) * aff (adjB k1 y1 i) (adjB k0 y0 i)))
    (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1)
    (hι : ι ≠ 0)
    (hI : 3 * (x1 * t₀ + x0) * (y1 * t₀ + y0) - (h1 * t₀ + h0) * (y1 * t₀ + y0)
      - (k1 * t₀ + k0) * (x1 * t₀ + x0) - (h1 * t₀ + h0) * (k1 * t₀ + k0) = ι)
    (hH : h1 * t₀ + h0 ≠ 0) (hK : k1 * t₀ + k0 ≠ 0) :
    x1 * t₀ + x0 ≠ 0 ∧ y1 * t₀ + y0 ≠ 0 ∧ (x1 - h1) * t₀ + (x0 - h0) ≠ 0 ∧
      (y1 - k1) * t₀ + (y0 - k0) ≠ 0 := by
  obtain ⟨e, he⟩ : ∃ e, e = ordAt (adjA h1 x1) (adjA h0 x0) (adjB k1 y1) (adjB k0 y0) t₀ :=
    ⟨_, rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf, cf = cofAt (adjA h1 x1) (adjA h0 x0) (adjB k1 y1) (adjB k0 y0) t₀ :=
    ⟨_, rfl⟩
  have o0 : e 0 = vord (-h1) (-h0) t₀ + vord k1 k0 t₀ := by rw [he]; rfl
  have o1 : e 1 = vord x1 x0 t₀ + vord y1 y0 t₀ := by rw [he]; rfl
  have o2 : e 2 = vord (x1 - h1) (x0 - h0) t₀ + vord y1 y0 t₀ := by rw [he]; rfl
  have o3 : e 3 = vord x1 x0 t₀ + vord (y1 - k1) (y0 - k0) t₀ := by rw [he]; rfl
  have q1 : cf 1 = (cof x1 x0 t₀).eval t₀ * (cof y1 y0 t₀).eval t₀ := by rw [hcf]; rfl
  have q2 : cf 2 = (cof (x1 - h1) (x0 - h0) t₀).eval t₀ * (cof y1 y0 t₀).eval t₀ := by
    rw [hcf]; rfl
  have q3 : cf 3 = (cof x1 x0 t₀).eval t₀ * (cof (y1 - k1) (y0 - k0) t₀).eval t₀ := by
    rw [hcf]; rfl
  have hH' : -h1 * t₀ + -h0 ≠ 0 := fun h => hH (by linear_combination -h)
  have v0 : e 0 = 0 := by rw [o0, vord_eq_zero hH', vord_eq_zero hK]
  have hfac := aff_factors_ne_zero hρ₀ hρ
  have fx : aff x1 x0 ≠ 0 := (hfac 1).1
  have fy : aff y1 y0 ≠ 0 := (hfac 1).2
  have U1 : ∀ i₀, 0 < e i₀ → (∀ i, i ≠ i₀ → e i < e i₀) → False := by
    rw [he]; exact fun i₀ a b => pole_unique pt hβ hB₀ hρ₀ hρ hY i₀ a b
  have U2 : ∀ i₁ i₂, i₁ ≠ i₂ → 0 < e i₁ → e i₂ = e i₁ → cf i₁ ≠ cf i₂ →
      (∀ i, i ≠ i₁ → i ≠ i₂ → e i < e i₁) → False := by
    rw [he, hcf]; exact fun i₁ i₂ a b c d f => pole_double pt hβ hB₀ hρ₀ hρ hY i₁ i₂ a b c d f
  have mk : ∀ a b c d : ℕ, e 0 = a → e 1 = b → e 2 = c → e 3 = d → e = ![a, b, c, d] := by
    intro a b c d h0 h1 h2 h3
    funext i; fin_cases i
    exacts [h0, h1, h2, h3]
  by_contra hcon
  by_cases hX : x1 * t₀ + x0 = 0
  · have hXH : (x1 - h1) * t₀ + (x0 - h0) ≠ 0 := fun h => hH (by linear_combination hX - h)
    by_cases hYz : y1 * t₀ + y0 = 0
    · have hYK : (y1 - k1) * t₀ + (y0 - k0) ≠ 0 := fun h => hK (by linear_combination hYz - h)
      have E := mk 0 2 1 1 v0 (by rw [o1, vord_eq_one hX, vord_eq_one hYz])
        (by rw [o2, vord_eq_zero hXH, vord_eq_one hYz])
        (by rw [o3, vord_eq_one hX, vord_eq_zero hYK])
      exact U1 1 (by rw [E]; decide) (by rw [E]; decide)
    · by_cases hYK : (y1 - k1) * t₀ + (y0 - k0) = 0
      · have E := mk 0 1 0 2 v0 (by rw [o1, vord_eq_one hX, vord_eq_zero hYz])
          (by rw [o2, vord_eq_zero hXH, vord_eq_zero hYz])
          (by rw [o3, vord_eq_one hX, vord_eq_one hYK])
        exact U1 3 (by rw [E]; decide) (by rw [E]; decide)
      · have E := mk 0 1 0 1 v0 (by rw [o1, vord_eq_one hX, vord_eq_zero hYz])
          (by rw [o2, vord_eq_zero hXH, vord_eq_zero hYz])
          (by rw [o3, vord_eq_one hX, vord_eq_zero hYK])
        refine U2 1 3 (by decide) (by rw [E]; decide) (by rw [E]; rfl) ?_ (by rw [E]; decide)
        rw [q1, q3, cof_eval_of_eq hX, cof_eval_of_ne hYz, cof_eval_of_ne hYK]
        intro h
        apply hK
        apply mul_left_cancel₀ (slope_ne_zero_of_root fx hX)
        linear_combination h
  · by_cases hXH : (x1 - h1) * t₀ + (x0 - h0) = 0
    · by_cases hYz : y1 * t₀ + y0 = 0
      · have hYK : (y1 - k1) * t₀ + (y0 - k0) ≠ 0 := fun h => hK (by linear_combination hYz - h)
        have E := mk 0 1 2 0 v0 (by rw [o1, vord_eq_zero hX, vord_eq_one hYz])
          (by rw [o2, vord_eq_one hXH, vord_eq_one hYz])
          (by rw [o3, vord_eq_zero hX, vord_eq_zero hYK])
        exact U1 2 (by rw [E]; decide) (by rw [E]; decide)
      · by_cases hYK : (y1 - k1) * t₀ + (y0 - k0) = 0
        · exact hι (by
            linear_combination -hI + 2 * (h1 * t₀ + h0) * hYK
              + (3 * (y1 * t₀ + y0) - (k1 * t₀ + k0)) * hXH)
        · have E := mk 0 0 1 0 v0 (by rw [o1, vord_eq_zero hX, vord_eq_zero hYz])
            (by rw [o2, vord_eq_one hXH, vord_eq_zero hYz])
            (by rw [o3, vord_eq_zero hX, vord_eq_zero hYK])
          exact U1 2 (by rw [E]; decide) (by rw [E]; decide)
    · by_cases hYz : y1 * t₀ + y0 = 0
      · have hYK : (y1 - k1) * t₀ + (y0 - k0) ≠ 0 := fun h => hK (by linear_combination hYz - h)
        have E := mk 0 1 1 0 v0 (by rw [o1, vord_eq_zero hX, vord_eq_one hYz])
          (by rw [o2, vord_eq_zero hXH, vord_eq_one hYz])
          (by rw [o3, vord_eq_zero hX, vord_eq_zero hYK])
        refine U2 1 2 (by decide) (by rw [E]; decide) (by rw [E]; rfl) ?_ (by rw [E]; decide)
        rw [q1, q2, cof_eval_of_ne hX, cof_eval_of_eq hYz, cof_eval_of_ne hXH]
        intro h
        apply hH
        apply mul_left_cancel₀ (slope_ne_zero_of_root fy hYz)
        linear_combination h
      · by_cases hYK : (y1 - k1) * t₀ + (y0 - k0) = 0
        · have E := mk 0 0 0 1 v0 (by rw [o1, vord_eq_zero hX, vord_eq_zero hYz])
            (by rw [o2, vord_eq_zero hXH, vord_eq_zero hYz])
            (by rw [o3, vord_eq_zero hX, vord_eq_one hYK])
          exact U1 3 (by rw [E]; decide) (by rw [E]; decide)
        · exact hcon ⟨hX, hYz, hXH, hYK⟩

/-! ## From the flow-box identities to coefficients -/

omit [CharZero C] in
lemma FlowCoeff.exists_aff (P : FlowCoeff C F) {f : F} (h : P.d (P.d f) = 0) :
    ∃ a b : C, f = aeval P.ξ (aff a b) := P.affine_of_dd_eq_zero h

omit [CharZero C] in
lemma FlowCoeff.d_aeval_aff (P : FlowCoeff C F) (a b : C) :
    P.d (aeval P.ξ (aff a b)) = algebraMap C F a := by
  rw [P.d_aeval]; simp [aff]

/-- Coefficient form of the affine data of Section 4.5. -/
private theorem adjacent_coeffs (P : FlowCoeff C F) {h k x y : F}
    (hh : P.d (P.d h) = 0) (hk : P.d (P.d k) = 0) (hx : P.d (P.d x) = 0) (hy : P.d (P.d y) = 0)
    (ι : C) (hI : 3 * x * y - h * y - k * x - h * k = algebraMap C F ι)
    (ρ : Fin 4 → F)
    (hρ : ρ 0 ^ 2 = -(h * k) ∧ ρ 1 ^ 2 = x * y ∧ ρ 2 ^ 2 = (x - h) * y ∧ ρ 3 ^ 2 = x * (y - k)) :
    ∃ h1 h0 k1 k0 x1 x0 y1 y0 : C, h = aeval P.ξ (aff h1 h0) ∧ k = aeval P.ξ (aff k1 k0) ∧
      x = aeval P.ξ (aff x1 x0) ∧ y = aeval P.ξ (aff y1 y0) ∧
      (∀ t : C, 3 * (x1 * t + x0) * (y1 * t + y0) - (h1 * t + h0) * (y1 * t + y0)
        - (k1 * t + k0) * (x1 * t + x0) - (h1 * t + h0) * (k1 * t + k0) = ι) ∧
      ∀ i, ρ i ^ 2 =
        aeval P.ξ (aff (adjA h1 x1 i) (adjA h0 x0 i) * aff (adjB k1 y1 i) (adjB k0 y0 i)) := by
  obtain ⟨h1, h0, eh⟩ := P.exists_aff hh
  obtain ⟨k1, k0, ek⟩ := P.exists_aff hk
  obtain ⟨x1, x0, ex⟩ := P.exists_aff hx
  obtain ⟨y1, y0, ey⟩ := P.exists_aff hy
  refine ⟨h1, h0, k1, k0, x1, x0, y1, y0, eh, ek, ex, ey, ?_, ?_⟩
  · have hIp : 3 * aff x1 x0 * aff y1 y0 - aff h1 h0 * aff y1 y0 - aff k1 k0 * aff x1 x0
        - aff h1 h0 * aff k1 k0 = Polynomial.C ι := by
      apply P.aeval_xi_injective
      simp only [map_sub, map_mul, aeval_C, map_ofNat]
      rw [← eh, ← ek, ← ex, ← ey]; exact hI
    intro t
    have := congrArg (eval t) hIp
    simpa using this
  · intro i
    fin_cases i
    · show ρ 0 ^ 2 = aeval P.ξ (aff (-h1) (-h0) * aff k1 k0)
      rw [hρ.1, eh, ek, aff_neg]; simp
    · show ρ 1 ^ 2 = aeval P.ξ (aff x1 x0 * aff y1 y0)
      rw [hρ.2.1, ex, ey, map_mul]
    · show ρ 2 ^ 2 = aeval P.ξ (aff (x1 - h1) (x0 - h0) * aff y1 y0)
      rw [hρ.2.2.1, ex, eh, ey, aff_sub]; simp
    · show ρ 3 ^ 2 = aeval P.ξ (aff x1 x0 * aff (y1 - k1) (y0 - k0))
      rw [hρ.2.2.2, ex, ey, ek, aff_sub]; simp

/-! ## `0 < δ - 2n < n` -/

/-- **Section 4.5, `0 < j = δ - 2n < n`** (Section `sec:d2-tangent-adjacent`). All four limiting components `h, k`,
`B/h`, `B/k` and the position `(x, y)` of body four are affine in the fast time; the order-`j`
coefficient identity is `4 T' B^{-3/2} - 3 T B^{-5/2} B' = 0` (`T = hk`); and once `h, k, β` are
constant the exterior potential is polynomial in `ξ` (`hpoly`, Section `sec:d2-tangent-adjacent`). Impossible:
`h, k` are forced to be constant and body four then produces an exterior pole. -/
theorem adjacent_small (P : FlowCoeff C F) {h k β x y : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hk : P.d (P.d k) = 0)
    (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hlead : 4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2) = 0)
    (hx : P.d (P.d x) = 0) (hy : P.d (P.d y) = 0)
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0 ∧ P.d x = 0 ∧ P.d y = 0))
    (ι : C) (hι : ι ≠ 0) (hI : 3 * x * y - h * y - k * x - h * k = algebraMap C F ι)
    (ρ : Fin 4 → F) (hρ₀ : ∀ i, ρ i ≠ 0)
    (hρ : ρ 0 ^ 2 = -(h * k) ∧ ρ 1 ^ 2 = x * y ∧ ρ 2 ^ 2 = (x - h) * y ∧ ρ 3 ^ 2 = x * (y - k))
    (U : C)
    (hpoly : P.d h = 0 → P.d k = 0 → P.d β = 0 →
      ∃ p : C[X], algebraMap C F U - ∑ i, (ρ i)⁻¹ = aeval P.ξ p) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hT0 : h * k ≠ 0 := mul_ne_zero hh0 hk0
  have hB0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  -- `h, k` are constant
  have hD3B : P.d (P.d (P.d (β ^ 2))) = 0 := by
    have e : β ^ 2 = h * (β ^ 2 / h) := by field_simp
    rw [e, DimTwoTan.derivation_three_mul, hh, hp]; simp
  have hD3T : P.d (P.d (P.d (h * k))) = 0 := by
    rw [DimTwoTan.derivation_three_mul, hh, hk]; simp
  obtain ⟨T, hT⟩ : ∃ T, T = h * k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = β ^ 2 := ⟨_, rfl⟩
  rw [← hT, ← hB] at hlead
  rw [← hT] at hD3T hT0
  rw [← hB] at hD3B hB0
  have e0 : 4 * P.d T * B = 3 * T * P.d B := by
    have : (4 * P.d T * β⁻¹ ^ 3 - 3 * T * β⁻¹ ^ 5 * P.d B) * β ^ 5 =
        4 * P.d T * B - 3 * T * P.d B := by rw [hB]; field_simp
    rw [hlead, zero_mul] at this
    linear_combination -this
  have d4 : P.d (4 : F) = 0 := d_ofNat P.d 4
  have d3 : P.d (3 : F) = 0 := d_ofNat P.d 3
  have d5 : P.d (5 : F) = 0 := d_ofNat P.d 5
  have d2 : P.d (2 : F) = 0 := d_ofNat P.d 2
  have s1 : 4 * (P.d (P.d T) * B + P.d T * P.d B) = 3 * (P.d T * P.d B + T * P.d (P.d B)) := by
    have h1 := congrArg P.d e0
    simp only [P.d.leibniz, smul_eq_mul, d4, d3, mul_zero, add_zero] at h1
    linear_combination h1
  have s2 : 5 * (P.d (P.d T) * P.d B) = 2 * (P.d T * P.d (P.d B)) := by
    have h1 := congrArg P.d s1
    simp only [P.d.leibniz, map_add, smul_eq_mul, d4, d3, mul_zero, add_zero, hD3T, hD3B] at h1
    linear_combination h1
  have s3 : 3 * (P.d (P.d T) * P.d (P.d B)) = 0 := by
    have h1 := congrArg P.d s2
    simp only [P.d.leibniz, smul_eq_mul, d5, d2, mul_zero, add_zero, hD3T, hD3B] at h1
    linear_combination h1
  have hDT : P.d T = 0 := by
    have c0 : P.d B = 0 → P.d T = 0 := by
      intro hb
      rw [hb, mul_zero] at e0
      have : P.d T * B = 0 := by linear_combination (1 / 4 : F) * e0
      exact (mul_eq_zero.mp this).resolve_right hB0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp s3).resolve_left (by norm_num)) with t2 | b2
    · rw [t2, zero_mul, mul_zero] at s2
      have h1 : P.d T * P.d (P.d B) = 0 := by linear_combination (-1 / 2 : F) * s2
      rcases mul_eq_zero.mp h1 with h | b2
      · exact h
      · rw [t2, b2] at s1
        have h2 : P.d T * P.d B = 0 := by linear_combination s1
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact c0 h
    · rw [b2, mul_zero] at s2
      have h1 : P.d (P.d T) * P.d B = 0 := by linear_combination (1 / 5 : F) * s2
      rcases mul_eq_zero.mp h1 with t2 | h
      · rw [t2, b2] at s1
        have h2 : P.d T * P.d B = 0 := by linear_combination s1
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact c0 h
      · exact c0 h
  have hDB : P.d B = 0 := by
    rw [hDT] at e0
    have : T * P.d B = 0 := by linear_combination (-1 / 3 : F) * e0
    exact (mul_eq_zero.mp this).resolve_left hT0
  have hT1 : h * P.d k + k * P.d h = 0 := by
    rw [hT, P.d.leibniz] at hDT; simpa only [smul_eq_mul] using hDT
  have hT2 : 2 * (P.d h * P.d k) = 0 := by
    have h1 := congrArg P.d hT1
    simp only [P.d.leibniz, map_add, smul_eq_mul, hh, hk, mul_zero, zero_add, 
      map_zero] at h1
    linear_combination h1
  have hdh : P.d h = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hT2).resolve_left two_ne_zero) with h | h
    · exact h
    · rw [h, mul_zero, zero_add] at hT1
      exact (mul_eq_zero.mp hT1).resolve_left hk0
  have hdk : P.d k = 0 := by
    rw [hdh, mul_zero, add_zero] at hT1
    exact (mul_eq_zero.mp hT1).resolve_left hh0
  have hdβ : P.d β = 0 := by
    rw [hB, pow_two, P.d.leibniz] at hDB
    simp only [smul_eq_mul] at hDB
    have : 2 * (β * P.d β) = 0 := by linear_combination hDB
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_left hβ0
  obtain ⟨p, hpp⟩ := hpoly hdh hdk hdβ
  obtain ⟨h1, h0, k1, k0, x1, x0, y1, y0, eh, ek, ex, ey, hIe, hρ'⟩ :=
    adjacent_coeffs P hh hk hx hy ι hI ρ hρ
  have hh1 : h1 = 0 := by
    rw [eh, P.d_aeval_aff] at hdh; exact (_root_.map_eq_zero _).mp hdh
  have hk1 : k1 = 0 := by
    rw [ek, P.d_aeval_aff] at hdk; exact (_root_.map_eq_zero _).mp hdk
  have hh0' : h0 ≠ 0 := by
    rintro rfl
    apply hh0; rw [eh, hh1, aff_zero_zero, map_zero]
  have hk0' : k0 ≠ 0 := by
    rintro rfl
    apply hk0; rw [ek, hk1, aff_zero_zero, map_zero]
  have hβ1 : (1 : F) ^ 2 = aeval P.ξ (1 : C[X]) := by simp
  have hthird : P.d (P.d (P.d ((1 : F) ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) =
      aeval P.ξ (derivative (derivative (derivative p))) := by
    rw [hpp, one_pow, one_mul, P.d_aeval, P.d_aeval, P.d_aeval]
  have RC : ∀ t₀ : C, x1 * t₀ + x0 ≠ 0 ∧ y1 * t₀ + y0 ≠ 0 ∧
      (x1 - h1) * t₀ + (x0 - h0) ≠ 0 ∧ (y1 - k1) * t₀ + (y0 - k0) ≠ 0 := by
    intro t₀
    obtain ⟨pt⟩ := P.exists_flowPoint t₀
    have hB₀ : (1 : C[X]).eval t₀ ≠ 0 := by simp
    have hY := sum_integral_of pt hβ1 hB₀ U (pt.v_aeval_le _) hthird
    refine adjacent_root_constraint pt hβ1 hB₀ hρ₀ hρ' hY hι (hIe t₀) ?_ ?_
    · rw [hh1, zero_mul, zero_add]; exact hh0'
    · rw [hk1, zero_mul, zero_add]; exact hk0'
  have hxy : ¬(x1 = 0 ∧ y1 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hvar
    refine ⟨hdh, hdk, ?_, ?_⟩
    · rw [ex, P.d_aeval_aff, map_zero]
    · rw [ey, P.d_aeval_aff, map_zero]
  by_cases hx1 : x1 = 0
  · have hy1 : y1 ≠ 0 := fun h => hxy ⟨hx1, h⟩
    refine (RC ((k0 - y0) / y1)).2.2.2 ?_
    rw [hk1]; field_simp; ring
  · refine (RC ((h0 - x0) / x1)).2.2.1 ?_
    rw [hh1]; field_simp; ring

/-! ## The shape forced by the root constraint (Section `sec:d2-tangent-adjacent`) -/

omit [CharZero C] in
private lemma aff_root_cases {f1 f0 r s : C} (hroot : ∀ t, t ≠ r → t ≠ s → f1 * t + f0 ≠ 0)
    (hs : f1 * s + f0 ≠ 0) : f1 = 0 ∨ f0 = -f1 * r := by
  by_cases h1 : f1 = 0
  · exact Or.inl h1
  · right
    have hz : f1 * (-f0 / f1) + f0 = 0 := by field_simp; ring
    have hne : -f0 / f1 ≠ s := fun h => hs (by rw [← h]; exact hz)
    by_contra hcon
    refine hroot (-f0 / f1) (fun h => hcon ?_) hne hz
    rw [h] at hz; linear_combination hz

/-- Scalar core of Section `sec:d2-tangent-adjacent`: with `h` nonconstant, the root constraint and the inertia
equation leave only `h = a (t - r₀)`, `k = b (t - r₁)`, `x = a (t - r₁)`, `y = b (t - r₀)`,
`B ∝ (t - r₀)(t - r₁)`. -/
private theorem adjacent_shape {h1 h0 k1 k0 p1 p0 q1 q0 x1 x0 y1 y0 ι : C} (hι : ι ≠ 0)
    (hB : ∀ t, (h1 * t + h0) * (p1 * t + p0) = (k1 * t + k0) * (q1 * t + q0))
    (hI : ∀ t, 3 * (x1 * t + x0) * (y1 * t + y0) - (h1 * t + h0) * (y1 * t + y0)
        - (k1 * t + k0) * (x1 * t + x0) - (h1 * t + h0) * (k1 * t + k0) = ι)
    (RC : ∀ t, (h1 * t + h0) * (p1 * t + p0) ≠ 0 → x1 * t + x0 ≠ 0 ∧ y1 * t + y0 ≠ 0 ∧
        (x1 - h1) * t + (x0 - h0) ≠ 0 ∧ (y1 - k1) * t + (y0 - k0) ≠ 0)
    (hp : ¬(p1 = 0 ∧ p0 = 0)) (hq : ¬(q1 = 0 ∧ q0 = 0)) (hk : ¬(k1 = 0 ∧ k0 = 0))
    (hh : h1 ≠ 0) :
    ∃ r0 r1 : C, r0 ≠ r1 ∧ h0 = -h1 * r0 ∧ k1 ≠ 0 ∧ k0 = -k1 * r1 ∧ x1 = h1 ∧ x0 = -h1 * r1 ∧
      y1 = k1 ∧ y0 = -k1 * r0 ∧ p1 ≠ 0 ∧ p0 = -p1 * r1 ∧ h1 * k1 * (r1 - r0) ^ 2 = -ι := by
  obtain ⟨r0, hr0⟩ : ∃ r0, h1 * r0 + h0 = 0 := ⟨-h0 / h1, by field_simp; ring⟩
  have hX0 : x1 * r0 + x0 ≠ 0 := by
    intro hz
    apply hι
    linear_combination -(hI r0) + (3 * (y1 * r0 + y0) - (k1 * r0 + k0)) * hz
      - ((y1 * r0 + y0) + (k1 * r0 + k0)) * hr0
  have hXH0 : (x1 - h1) * r0 + (x0 - h0) ≠ 0 := fun h => hX0 (by linear_combination h + hr0)
  obtain ⟨r1, hr01, hr1⟩ : ∃ r1, r0 ≠ r1 ∧
      (x1 * r1 + x0 = 0 ∨ (x1 - h1) * r1 + (x0 - h0) = 0) := by
    by_cases hx1 : x1 = 0
    · have hz : (x1 - h1) * ((x0 - h0) / h1) + (x0 - h0) = 0 := by rw [hx1]; field_simp; ring
      exact ⟨(x0 - h0) / h1, fun h => hXH0 (by rw [h]; exact hz), Or.inr hz⟩
    · have hz : x1 * (-x0 / x1) + x0 = 0 := by field_simp; ring
      exact ⟨-x0 / x1, fun h => hX0 (by rw [h]; exact hz), Or.inl hz⟩
  have h0e : h0 = -h1 * r0 := by linear_combination hr0
  have hHr1 : h1 * r1 + h0 ≠ 0 := by
    rw [h0e]
    intro h
    have : h1 * (r1 - r0) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hh h
    · exact hr01 (by linear_combination -h)
  have hP1 : p1 * r1 + p0 = 0 := by
    by_contra hne
    obtain ⟨a, -, c, -⟩ := RC r1 (mul_ne_zero hHr1 hne)
    rcases hr1 with h | h
    · exact a h
    · exact c h
  have hp1 : p1 ≠ 0 := by
    rintro rfl
    exact hp ⟨rfl, by simpa using hP1⟩
  have p0e : p0 = -p1 * r1 := by linear_combination hP1
  have RC' : ∀ t, t ≠ r0 → t ≠ r1 → x1 * t + x0 ≠ 0 ∧ y1 * t + y0 ≠ 0 ∧
      (x1 - h1) * t + (x0 - h0) ≠ 0 ∧ (y1 - k1) * t + (y0 - k0) ≠ 0 := by
    intro t ht0 ht1
    apply RC
    rw [h0e, p0e]
    have e : (h1 * t + -h1 * r0) * (p1 * t + -p1 * r1) = h1 * p1 * ((t - r0) * (t - r1)) := by ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hh hp1) (mul_ne_zero (sub_ne_zero.mpr ht0) (sub_ne_zero.mpr ht1))
  -- the two possibilities for `x`
  have hxcase : (x1 = 0 ∧ x0 = h1 * (r1 - r0)) ∨ (x1 = h1 ∧ x0 = -h1 * r1) := by
    have A := aff_root_cases (r := r1) (s := r0) (fun t a b => (RC' t b a).1) hX0
    have B := aff_root_cases (r := r1) (s := r0) (fun t a b => (RC' t b a).2.2.1) hXH0
    rcases A with a | a <;> rcases B with b | b
    · exact absurd (by linear_combination a - b) hh
    · exact Or.inl ⟨a, by rw [a] at b; linear_combination b + h0e⟩
    · exact Or.inr ⟨by linear_combination b, by rw [a]; linear_combination (-r1) * b⟩
    · exfalso
      have : h1 * (r1 - r0) = 0 := by linear_combination a - b - h0e
      rcases mul_eq_zero.mp this with h | h
      · exact hh h
      · exact hr01 (by linear_combination -h)
  -- `k` is not constant
  have hk1 : k1 ≠ 0 := by
    rintro rfl
    have hk0 : k0 ≠ 0 := fun h => hk ⟨rfl, h⟩
    have e0 := hB r0
    have e1 := hB r1
    rw [hr0, zero_mul, zero_mul, zero_add] at e0
    rw [hP1, mul_zero, zero_mul, zero_add] at e1
    exact hq (two_roots_aff hr01 ((mul_eq_zero.mp e0.symm).resolve_left hk0)
      ((mul_eq_zero.mp e1.symm).resolve_left hk0))
  have hkroot : k1 * r0 + k0 = 0 ∨ k1 * r1 + k0 = 0 := by
    have hz : k1 * (-k0 / k1) + k0 = 0 := by field_simp; ring
    have e := hB (-k0 / k1)
    rw [hz, zero_mul, h0e, p0e] at e
    have e' : h1 * p1 * ((-k0 / k1 - r0) * (-k0 / k1 - r1)) = 0 := by linear_combination e
    rcases mul_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (mul_ne_zero hh hp1)) with h | h
    · left; rw [← sub_eq_zero.mp h]; exact hz
    · right; rw [← sub_eq_zero.mp h]; exact hz
  have E0 := hI r0
  have E1 := hI r1
  have E2 := hI (2 * r1 - r0)
  rcases hkroot with hK | hK
  · -- `k` vanishes at the root of `h`: impossible
    exfalso
    have k0e : k0 = -k1 * r0 := by linear_combination hK
    have hY0 : y1 * r0 + y0 ≠ 0 := by
      intro hz
      apply hι
      linear_combination -E0 + 3 * (x1 * r0 + x0) * hz
        - ((y1 * r0 + y0) + (k1 * r0 + k0)) * hr0 - (x1 * r0 + x0) * hK
    have hYK0 : (y1 - k1) * r0 + (y0 - k0) ≠ 0 := fun h => hY0 (by linear_combination h + hK)
    have hycase : (y1 = 0 ∧ y0 = k1 * (r1 - r0)) ∨ (y1 = k1 ∧ y0 = -k1 * r1) := by
      have A := aff_root_cases (r := r1) (s := r0) (fun t a b => (RC' t b a).2.1) hY0
      have B := aff_root_cases (r := r1) (s := r0) (fun t a b => (RC' t b a).2.2.2) hYK0
      rcases A with a | a <;> rcases B with b | b
      · exact absurd (by linear_combination a - b) hk1
      · exact Or.inl ⟨a, by rw [a] at b; linear_combination b + k0e⟩
      · exact Or.inr ⟨by linear_combination b, by rw [a]; linear_combination (-r1) * b⟩
      · exfalso
        have : k1 * (r1 - r0) = 0 := by linear_combination a - b - k0e
        rcases mul_eq_zero.mp this with h | h
        · exact hk1 h
        · exact hr01 (by linear_combination -h)
    subst h0e k0e
    rcases hxcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hycase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hι (by linear_combination -E1)
    · exact hι (by linear_combination 2 * E0 - 3 * E1)
    · exact hι (by linear_combination 2 * E0 - 3 * E1)
    · exact hι (by linear_combination (-1 / 4 : C) * E0 - (3 / 4 : C) * E1)
  · have k0e : k0 = -k1 * r1 := by linear_combination hK
    have hY1 : y1 * r1 + y0 ≠ 0 := by
      intro hz
      apply hι
      linear_combination -E1 + (3 * (x1 * r1 + x0) - (h1 * r1 + h0)) * hz
        - ((x1 * r1 + x0) + (h1 * r1 + h0)) * hK
    have hYK1 : (y1 - k1) * r1 + (y0 - k0) ≠ 0 := fun h => hY1 (by linear_combination h + hK)
    have hycase : (y1 = 0 ∧ y0 = k1 * (r0 - r1)) ∨ (y1 = k1 ∧ y0 = -k1 * r0) := by
      have A := aff_root_cases (r := r0) (s := r1) (fun t a b => (RC' t a b).2.1) hY1
      have B := aff_root_cases (r := r0) (s := r1) (fun t a b => (RC' t a b).2.2.2) hYK1
      rcases A with a | a <;> rcases B with b | b
      · exact absurd (by linear_combination a - b) hk1
      · exact Or.inl ⟨a, by rw [a] at b; linear_combination b + k0e⟩
      · exact Or.inr ⟨by linear_combination b, by rw [a]; linear_combination (-r0) * b⟩
      · exfalso
        have : k1 * (r0 - r1) = 0 := by linear_combination a - b - k0e
        rcases mul_eq_zero.mp this with h | h
        · exact hk1 h
        · exact hr01 (by linear_combination h)
    subst h0e k0e
    rcases hxcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hycase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (by linear_combination -2 * E1 + E2) hι
    · exact absurd (by linear_combination (-1 / 2 : C) * E0 - (1 / 2 : C) * E2) hι
    · exact absurd (by linear_combination (-4 / 5 : C) * E1 - (1 / 5 : C) * E2) hι
    · exact ⟨r0, r1, hr01, rfl, hk1, rfl, rfl, rfl, rfl, rfl, hp1, p0e, by linear_combination -E0⟩

/-! ## Square classes over `C(ξ)` (Section `sec:d2-tangent-adjacent`) -/

omit [CharZero C] in
lemma adjoin_xi_d_mem (P : FlowCoeff C F) :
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
lemma aeval_mem_adjoin_xi (P : FlowCoeff C F) (p : C[X]) :
    aeval P.ξ p ∈ IntermediateField.adjoin C {P.ξ} :=
  (IntermediateField.mem_adjoin_simple_iff C _).mpr ⟨p, 1, by simp⟩

/-- `c (ξ - r₀)(ξ - r₁)` with `r₀ ≠ r₁`, `c ≠ 0` is not a square in `C(ξ)`. -/
theorem not_sq_two_roots (P : FlowCoeff C F) {r0 r1 κ : C} (hr : r0 ≠ r1) (hκ : κ ≠ 0) {w : F}
    (hw : w ∈ IntermediateField.adjoin C {P.ξ})
    (h : w ^ 2 = algebraMap C F κ * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1)) :
    False := by
  classical
  obtain ⟨Pn, Qn, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff C w).mp hw
  set R : C[X] := (X - Polynomial.C r0) * (Polynomial.C κ * (X - Polynomial.C r1)) with hRdef
  have hR : aeval P.ξ R = algebraMap C F κ * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1) := by
    simp only [hRdef, map_mul, map_sub, aeval_X, aeval_C]; ring
  have hR2 : Polynomial.C κ * (X - Polynomial.C r1) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hκ) (X_sub_C_ne_zero r1)
  have hR0 : R ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r0) hR2
  have hRF : aeval P.ξ R ≠ 0 := fun h0 => hR0 (P.aeval_xi_injective (by rw [h0, map_zero]))
  have hQ0 : aeval P.ξ Qn ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hPQ
    rw [hPQ, ← hR] at h
    exact hRF (by rw [← h]; ring)
  have hQn : Qn ≠ 0 := by rintro rfl; simp at hQ0
  have hpoly : R * Qn ^ 2 = Pn ^ 2 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_pow, map_pow, hR, ← h, hPQ]; field_simp
  refine DimTwoTan.not_mul_eq_sq_of_odd_even_rootMultiplicity hR0 (pow_ne_zero 2 hQn) (a := r0)
    ?_ ?_ ⟨Pn, hpoly⟩
  · have hnr : ¬(Polynomial.C κ * (X - Polynomial.C r1)).IsRoot r0 := by
      simp only [IsRoot.def, eval_mul, eval_C, eval_sub, eval_X]
      exact mul_ne_zero hκ (sub_ne_zero.mpr hr)
    rw [hRdef, rootMultiplicity_mul hR0, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero hnr]
    exact odd_one
  · rw [DimTwoTan.rootMultiplicity_pow_eq hQn]; exact even_two_mul _

/-- derivatives stay in the class `K σ` of a square root `σ` of an element of `K`. -/
lemma sqrt_class_d (D : Derivation C F F) (K : IntermediateField C F)
    (hcl : ∀ x ∈ K, D x ∈ K) {σ : F} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 ∈ K) {g : F} (hg : g ∈ K) :
    ∃ g' ∈ K, D (g * σ) = g' * σ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have h2 : (2 : F) ∈ K := by rw [← map_ofNat (algebraMap C F) 2]; exact K.algebraMap_mem _
  refine ⟨D g + g * (D (σ ^ 2) / (2 * σ ^ 2)),
    K.add_mem (hcl g hg) (K.mul_mem hg (K.div_mem (hcl _ hσ) (K.mul_mem h2 hσ))), ?_⟩
  have h1 : D (σ ^ 2) = 2 * σ * D σ := by
    rw [pow_two, D.leibniz]; simp only [smul_eq_mul]; ring
  rw [D.leibniz, h1]; simp only [smul_eq_mul]; field_simp; ring

lemma sqrt_class_d3 (D : Derivation C F F) (K : IntermediateField C F)
    (hcl : ∀ x ∈ K, D x ∈ K) {σ : F} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 ∈ K) {g : F} (hg : g ∈ K) :
    ∃ g' ∈ K, D (D (D (g * σ))) = g' * σ := by
  obtain ⟨g1, hg1, e1⟩ := sqrt_class_d D K hcl hσ0 hσ hg
  obtain ⟨g2, hg2, e2⟩ := sqrt_class_d D K hcl hσ0 hσ hg1
  obtain ⟨g3, hg3, e3⟩ := sqrt_class_d D K hcl hσ0 hσ hg2
  exact ⟨g3, hg3, by rw [e1, e2, e3]⟩

/-- `(u v s)''' = 3 (6v - u) / (8 v²) · s` for `u' = v' = 1`, `s² = c v` (`s ∼ v^{1/2}`). -/
private lemma third_sqrt (D : Derivation C F F) {u v s cc : F} (hu : D u = 1) (hv : D v = 1)
    (hv0 : v ≠ 0) (hs0 : s ≠ 0) (hcc : D cc = 0) (hs : s ^ 2 = cc * v) :
    D (D (D (u * v * s))) = 3 * (6 * v - u) / (8 * v ^ 2) * s := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have h1 : 2 * s * D s = cc := by
    have h := congrArg D hs
    rw [pow_two, D.leibniz, D.leibniz, hcc, hv] at h
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h
    linear_combination h
  have hds : D s = s / (2 * v) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hv0)]
    apply mul_left_cancel₀ hs0
    linear_combination v * h1 - hs
  have step : ∀ g : F, D (g * s) = (D g + g / (2 * v)) * s := by
    intro g; rw [D.leibniz, hds]; simp only [smul_eq_mul]; ring
  have d32 : D (3 / 2 : F) = 0 := by
    have : (3 / 2 : F) = algebraMap C F (3 / 2) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have d34 : D (3 / 4 : F) = 0 := by
    have : (3 / 4 : F) = algebraMap C F (3 / 4) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have d3 : D (3 : F) = 0 := d_ofNat D 3
  have E1 : D (u * v * s) = (3 / 2 * u + v) * s := by
    rw [step, D.leibniz, hu, hv]; simp only [smul_eq_mul]; field_simp; ring
  have E2 : D ((3 / 2 * u + v) * s) = (3 + 3 / 4 * (u * v⁻¹)) * s := by
    rw [step, map_add, D.leibniz, hu, hv, d32]; simp only [smul_eq_mul]; field_simp; ring
  have E3 : D ((3 + 3 / 4 * (u * v⁻¹)) * s) = 3 * (6 * v - u) / (8 * v ^ 2) * s := by
    rw [step, map_add, D.leibniz, D.leibniz, D.leibniz_inv, hu, hv, d3, d34]
    simp only [smul_eq_mul]; field_simp; ring
  rw [E1, E2, E3]

omit [CharZero C] in
lemma d3_const_mul (D : Derivation C F F) {c x : F} (hc : D c = 0) :
    D (D (D (c * x))) = c * D (D (D x)) := by
  simp only [D.leibniz, smul_eq_mul, hc, mul_zero, add_zero]

/-- The surviving shape of Section 4.5 (`sec:d2-tangent-adjacent`): `B ∝ (ξ - r₀)(ξ - r₁)`, exterior squares
proportional to `(ξ-r₀)(ξ-r₁)` (twice), `ξ - r₀`, `ξ - r₁`, and a third-derivative identity whose
right-hand side lies in `C(ξ) β`. The two half-integer classes `√(ξ-r₀)`, `√(ξ-r₁)` cannot
cancel. -/
private theorem survivor_false (P : FlowCoeff C F) {r0 r1 : C} (hr : r0 ≠ r1) {β : F}
    {cB e0 e1 e2 e3 : C} (hcB : cB ≠ 0) (he0 : e0 ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (he3 : e3 ≠ 0)
    (hβ : β ^ 2 = algebraMap C F cB * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1))
    (ρ : Fin 4 → F)
    (h0 : ρ 0 ^ 2 = algebraMap C F e0 * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1))
    (h1 : ρ 1 ^ 2 = algebraMap C F e1 * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1))
    (h2 : ρ 2 ^ 2 = algebraMap C F e2 * (P.ξ - algebraMap C F r0))
    (h3 : ρ 3 ^ 2 = algebraMap C F e3 * (P.ξ - algebraMap C F r1))
    (U : C) {g : F} (hg : g ∈ IntermediateField.adjoin C {P.ξ})
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) = g * β) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hw2 : (ρ 2 * ρ 3) ^ 2 =
      algebraMap C F (e2 * e3) * (P.ξ - algebraMap C F r0) * (P.ξ - algebraMap C F r1) := by
    rw [mul_pow, h2, h3, map_mul]; ring
  refine not_sq_two_roots P hr (mul_ne_zero he2 he3) ?_ hw2
  obtain ⟨K, hK⟩ : ∃ K, K = IntermediateField.adjoin C {P.ξ} := ⟨_, rfl⟩
  rw [← hK] at hg ⊢
  have hcl : ∀ x ∈ K, P.d x ∈ K := by rw [hK]; exact adjoin_xi_d_mem P
  have hξK : P.ξ ∈ K := by rw [hK]; exact IntermediateField.mem_adjoin_simple_self C P.ξ
  have hcK : ∀ c : C, algebraMap C F c ∈ K := K.algebraMap_mem
  have hnK : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : F) ∈ K := by
    intro n _; rw [← map_ofNat (algebraMap C F) n]; exact hcK _
  obtain ⟨u, hu⟩ : ∃ u, u = P.ξ - algebraMap C F r0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = P.ξ - algebraMap C F r1 := ⟨_, rfl⟩
  rw [← hu, ← hv] at hβ h0 h1
  rw [← hu] at h2
  rw [← hv] at h3
  have huK : u ∈ K := by rw [hu]; exact K.sub_mem hξK (hcK _)
  have hvK : v ∈ K := by rw [hv]; exact K.sub_mem hξK (hcK _)
  have hdu : P.d u = 1 := by rw [hu, map_sub, P.d_ξ, P.d_algebraMap, sub_zero]
  have hdv : P.d v = 1 := by rw [hv, map_sub, P.d_ξ, P.d_algebraMap, sub_zero]
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hdu; exact zero_ne_one hdu
  have hv0 : v ≠ 0 := by intro h; rw [h, map_zero] at hdv; exact zero_ne_one hdv
  have hc : ∀ {c : C}, c ≠ 0 → algebraMap C F c ≠ 0 := fun h => (_root_.map_ne_zero _).mpr h
  have hβ0 : β ≠ 0 := by
    intro h; rw [h] at hβ
    exact mul_ne_zero (mul_ne_zero (hc hcB) hu0) hv0 (by rw [← hβ]; ring)
  have hρ0 : ρ 0 ≠ 0 := by
    intro h; rw [h] at h0
    exact mul_ne_zero (mul_ne_zero (hc he0) hu0) hv0 (by rw [← h0]; ring)
  have hρ1 : ρ 1 ≠ 0 := by
    intro h; rw [h] at h1
    exact mul_ne_zero (mul_ne_zero (hc he1) hu0) hv0 (by rw [← h1]; ring)
  have hρ2 : ρ 2 ≠ 0 := by
    intro h; rw [h] at h2
    exact mul_ne_zero (hc he2) hu0 (by rw [← h2]; ring)
  have hρ3 : ρ 3 ≠ 0 := by
    intro h; rw [h] at h3
    exact mul_ne_zero (hc he3) hv0 (by rw [← h3]; ring)
  -- constants `β/ρ₀`, `β/ρ₁`
  have dconst : ∀ (z : F) (c : C), z ≠ 0 → z ^ 2 = algebraMap C F c → P.d z = 0 := by
    intro z c hz hzc
    have h := congrArg P.d hzc
    rw [pow_two, P.d.leibniz, P.d_algebraMap] at h
    simp only [smul_eq_mul] at h
    have : 2 * (z * P.d z) = 0 := by linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_left hz
  have hγ0 : P.d (β * (ρ 0)⁻¹) = 0 := by
    refine dconst _ (cB / e0) (mul_ne_zero hβ0 (inv_ne_zero hρ0)) ?_
    rw [mul_pow, inv_pow, hβ, h0, map_div₀]
    have := hc he0; field_simp
  have hγ1 : P.d (β * (ρ 1)⁻¹) = 0 := by
    refine dconst _ (cB / e1) (mul_ne_zero hβ0 (inv_ne_zero hρ1)) ?_
    rw [mul_pow, inv_pow, hβ, h1, map_div₀]
    have := hc he1; field_simp
  have hd3uv : P.d (P.d (P.d (u * v))) = 0 := by
    rw [DimTwoTan.derivation_three_mul, hdu, hdv]; simp
  -- the two half-integer classes
  have hs2 : (β * (ρ 2)⁻¹) ^ 2 = algebraMap C F (cB / e2) * v := by
    rw [mul_pow, inv_pow, hβ, h2, map_div₀]
    have := hc he2; field_simp
  have hs3 : (β * (ρ 3)⁻¹) ^ 2 = algebraMap C F (cB / e3) * u := by
    rw [mul_pow, inv_pow, hβ, h3, map_div₀]
    have := hc he3; field_simp
  have T2 := third_sqrt P.d hdu hdv hv0 (mul_ne_zero hβ0 (inv_ne_zero hρ2)) (P.d_algebraMap _) hs2
  have T3 := third_sqrt P.d hdv hdu hu0 (mul_ne_zero hβ0 (inv_ne_zero hρ3)) (P.d_algebraMap _) hs3
  -- the class of `β`
  have hBK : β ^ 2 ∈ K := by rw [hβ]; exact K.mul_mem (K.mul_mem (hcK _) huK) hvK
  obtain ⟨g3, hg3, eg3⟩ := sqrt_class_d3 P.d K hcl hβ0 hBK hBK
  have hsplit : β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹) =
      algebraMap C F U * (β ^ 2 * β)
        - (algebraMap C F cB * (β * (ρ 0)⁻¹)) * (u * v)
        - (algebraMap C F cB * (β * (ρ 1)⁻¹)) * (u * v)
        - algebraMap C F cB * (u * v * (β * (ρ 2)⁻¹))
        - algebraMap C F cB * (v * u * (β * (ρ 3)⁻¹)) := by
    rw [Fin.sum_univ_four]
    linear_combination (-(β * (ρ 0)⁻¹) - β * (ρ 1)⁻¹ - β * (ρ 2)⁻¹ - β * (ρ 3)⁻¹) * hβ
  have hcc0 : P.d (algebraMap C F cB * (β * (ρ 0)⁻¹)) = 0 := by
    rw [P.d.leibniz, hγ0, P.d_algebraMap]; simp
  have hcc1 : P.d (algebraMap C F cB * (β * (ρ 1)⁻¹)) = 0 := by
    rw [P.d.leibniz, hγ1, P.d_algebraMap]; simp
  have key : (algebraMap C F U * g3 - g) * β =
      algebraMap C F cB * (3 * (6 * v - u) / (8 * v ^ 2)) * (β * (ρ 2)⁻¹)
        + algebraMap C F cB * (3 * (6 * u - v) / (8 * u ^ 2)) * (β * (ρ 3)⁻¹) := by
    rw [hsplit] at hthird
    simp only [map_sub] at hthird
    rw [d3_const_mul P.d (P.d_algebraMap U), d3_const_mul P.d hcc0, d3_const_mul P.d hcc1,
      d3_const_mul P.d (P.d_algebraMap cB), d3_const_mul P.d (P.d_algebraMap cB), eg3, hd3uv,
      T2, T3] at hthird
    linear_combination hthird
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = algebraMap C F cB * (3 * (6 * v - u) / (8 * v ^ 2)) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = algebraMap C F cB * (3 * (6 * u - v) / (8 * u ^ 2)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = algebraMap C F U * g3 - g := ⟨_, rfl⟩
  rw [← ha2, ← ha3, ← hf] at key
  have hfK : f ∈ K := by rw [hf]; exact K.sub_mem (K.mul_mem (hcK _) hg3) hg
  have h3K : (3 : F) ∈ K := hnK 3
  have h6K : (6 : F) ∈ K := hnK 6
  have h8K : (8 : F) ∈ K := hnK 8
  have ha2K : a2 ∈ K := by
    rw [ha2]
    exact K.mul_mem (hcK _) (K.div_mem (K.mul_mem h3K (K.sub_mem (K.mul_mem h6K hvK) huK))
      (K.mul_mem h8K (pow_mem hvK 2)))
  have ha3K : a3 ∈ K := by
    rw [ha3]
    exact K.mul_mem (hcK _) (K.div_mem (K.mul_mem h3K (K.sub_mem (K.mul_mem h6K huK) hvK))
      (K.mul_mem h8K (pow_mem huK 2)))
  have d6 : P.d (6 : F) = 0 := d_ofNat P.d 6
  have hne2 : 6 * v - u ≠ 0 := by
    intro h
    have h' := congrArg P.d h
    rw [map_sub, P.d.leibniz, hdv, hdu, d6, map_zero] at h'
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h'
    norm_num at h'
  have hne3 : 6 * u - v ≠ 0 := by
    intro h
    have h' := congrArg P.d h
    rw [map_sub, P.d.leibniz, hdv, hdu, d6, map_zero] at h'
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h'
    norm_num at h'
  have ha20 : a2 ≠ 0 := by
    rw [ha2]
    exact mul_ne_zero (hc hcB) (div_ne_zero (mul_ne_zero (by norm_num) hne2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv0)))
  have ha30 : a3 ≠ 0 := by
    rw [ha3]
    exact mul_ne_zero (hc hcB) (div_ne_zero (mul_ne_zero (by norm_num) hne3)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)))
  have key2 : f * (ρ 2 * ρ 3) = a2 * ρ 3 + a3 * ρ 2 := by
    apply mul_left_cancel₀ hβ0
    have e : β * (a2 * ρ 3 + a3 * ρ 2) =
        (a2 * (β * (ρ 2)⁻¹) + a3 * (β * (ρ 3)⁻¹)) * (ρ 2 * ρ 3) := by field_simp
    rw [e, ← key]; ring
  have key3 : 2 * a2 * a3 * (ρ 2 * ρ 3) =
      f ^ 2 * (algebraMap C F e2 * u * (algebraMap C F e3 * v)) - a2 ^ 2 * (algebraMap C F e3 * v)
        - a3 ^ 2 * (algebraMap C F e2 * u) := by
    rw [← h2, ← h3]
    linear_combination (-(f * (ρ 2 * ρ 3)) - (a2 * ρ 3 + a3 * ρ 2)) * key2
  have h2K : (2 : F) ∈ K := hnK 2
  have hmem : 2 * a2 * a3 * (ρ 2 * ρ 3) ∈ K := by
    rw [key3]
    exact K.sub_mem (K.sub_mem (K.mul_mem (pow_mem hfK 2)
      (K.mul_mem (K.mul_mem (hcK _) huK) (K.mul_mem (hcK _) hvK)))
      (K.mul_mem (pow_mem ha2K 2) (K.mul_mem (hcK _) hvK)))
      (K.mul_mem (pow_mem ha3K 2) (K.mul_mem (hcK _) huK))
  have hne : 2 * a2 * a3 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha20) ha30
  have : ρ 2 * ρ 3 = (2 * a2 * a3 * (ρ 2 * ρ 3)) / (2 * a2 * a3) := by field_simp
  rw [this]
  exact K.div_mem hmem (K.mul_mem (K.mul_mem h2K ha2K) ha3K)

/-! ## `δ - 2n ≥ n` -/

/-- **Section 4.5, `j = δ - 2n ≥ n`** (Section `sec:d2-tangent-adjacent`). All four limiting components `h, k`,
`B/h`, `B/k` and the position `(x, y)` of body four are affine in the fast time, not all of
`h, k, x, y` are constant (the limiting exterior distances vary), the inertia equation is
`3xy - hy - kx - hk = ι ≠ 0`, the exterior squares are `-hk, xy, (x-h)y, x(y-k)`, and the potential
equation gives `(β³ (U - U_ext))''' = λ (4 T' B^{-3/2} - 3 T B^{-5/2} B')` (`T = hk`; `λ ≠ 0` for
`j = n`, `λ = 0` for `j > n`). Impossible. -/
theorem adjacent_large (P : FlowCoeff C F) {h k β x y : F} (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hk : P.d (P.d k) = 0)
    (hp : P.d (P.d (β ^ 2 / h)) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hx : P.d (P.d x) = 0) (hy : P.d (P.d y) = 0)
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0 ∧ P.d x = 0 ∧ P.d y = 0))
    (ι : C) (hι : ι ≠ 0) (hI : 3 * x * y - h * y - k * x - h * k = algebraMap C F ι)
    (ρ : Fin 4 → F) (hρ₀ : ∀ i, ρ i ≠ 0)
    (hρ : ρ 0 ^ 2 = -(h * k) ∧ ρ 1 ^ 2 = x * y ∧ ρ 2 ^ 2 = (x - h) * y ∧ ρ 3 ^ 2 = x * (y - k))
    (U lam : C)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) =
      algebraMap C F lam * (4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2))) :
    False := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    have := hρ.1
    rw [zero_mul, neg_zero] at this
    exact hρ₀ 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := hρ.1
    rw [mul_zero, neg_zero] at this
    exact hρ₀ 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
  obtain ⟨h1, h0, k1, k0, x1, x0, y1, y0, eh, ek, ex, ey, hIe, hρ'⟩ :=
    adjacent_coeffs P hh hk hx hy ι hI ρ hρ
  obtain ⟨p1, p0, ep⟩ := P.exists_aff hp
  obtain ⟨q1, q0, eq⟩ := P.exists_aff hq
  have hβP : β ^ 2 = aeval P.ξ (aff h1 h0 * aff p1 p0) := by
    rw [map_mul, ← eh, ← ep]; field_simp
  have hβQ : β ^ 2 = aeval P.ξ (aff k1 k0 * aff q1 q0) := by
    rw [map_mul, ← ek, ← eq]; field_simp
  have hB : ∀ t, (h1 * t + h0) * (p1 * t + p0) = (k1 * t + k0) * (q1 * t + q0) := by
    have hpoly : aff h1 h0 * aff p1 p0 = aff k1 k0 * aff q1 q0 :=
      P.aeval_xi_injective (hβP.symm.trans hβQ)
    intro t
    have := congrArg (eval t) hpoly
    simpa using this
  have hnz : ∀ a b c d : C, β ^ 2 = aeval P.ξ (aff a b * aff c d) →
      ¬(a = 0 ∧ b = 0) ∧ ¬(c = 0 ∧ d = 0) := by
    intro a b c d e
    constructor <;> rintro ⟨rfl, rfl⟩ <;>
    · rw [aff_zero_zero] at e
      simp only [zero_mul, mul_zero, map_zero] at e
      exact hβ0 (pow_eq_zero_iff two_ne_zero |>.mp e)
  obtain ⟨hh', hp'⟩ := hnz _ _ _ _ hβP
  obtain ⟨hk', hq'⟩ := hnz _ _ _ _ hβQ
  have hT : h * k = aeval P.ξ (aff h1 h0 * aff k1 k0) := by rw [map_mul, ← eh, ← ek]
  have RC : ∀ t, (h1 * t + h0) * (p1 * t + p0) ≠ 0 → x1 * t + x0 ≠ 0 ∧ y1 * t + y0 ≠ 0 ∧
      (x1 - h1) * t + (x0 - h0) ≠ 0 ∧ (y1 - k1) * t + (y0 - k0) ≠ 0 := by
    intro t ht
    obtain ⟨pt⟩ := P.exists_flowPoint t
    have hB₀ : (aff h1 h0 * aff p1 p0).eval t ≠ 0 := by
      rw [eval_mul, eval_aff, eval_aff]; exact ht
    obtain ⟨-, hβ1⟩ := pt.beta_sm hβP hB₀
    have a1 : pt.v (P.d (h * k)) ≤ 1 := by rw [hT, P.d_aeval]; exact pt.v_aeval_le _
    have a2 : pt.v (h * k) ≤ 1 := by rw [hT]; exact pt.v_aeval_le _
    have a3 : pt.v (P.d (β ^ 2)) ≤ 1 := by rw [hβP, P.d_aeval]; exact pt.v_aeval_le _
    have a4 : pt.v β⁻¹ ≤ 1 := by rw [map_inv₀, hβ1, inv_one]
    have n4 : pt.v (4 : F) ≤ 1 := by rw [← map_ofNat (algebraMap C F) 4]; exact pt.v_const _
    have n3 : pt.v (3 : F) ≤ 1 := by rw [← map_ofNat (algebraMap C F) 3]; exact pt.v_const _
    have hYv : pt.v (algebraMap C F lam *
        (4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2))) ≤ 1 :=
      Sm.mul (v := pt.v) (d := P.d) (n := 0) (pt.v_const lam)
        (Sm.sub (Sm.mul (Sm.mul n4 a1) (Sm.pow (n := 0) a4 pt.v_const 3))
          (Sm.mul (Sm.mul (Sm.mul n3 a2) (Sm.pow (n := 0) a4 pt.v_const 5)) a3))
    have hY := sum_integral_of pt hβP hB₀ U hYv hthird
    exact adjacent_root_constraint pt hβP hB₀ hρ₀ hρ' hY hι (hIe t) (left_ne_zero_of_mul ht)
      (left_ne_zero_of_mul (by rw [← hB t]; exact ht))
  by_cases hh1 : h1 = 0
  · by_cases hk1 : k1 = 0
    · -- `h, k` constant (Section `sec:d2-tangent-adjacent`)
      subst hh1 hk1
      have hh0' : h0 ≠ 0 := fun h => hh' ⟨rfl, h⟩
      have hk0' : k0 ≠ 0 := fun h => hk' ⟨rfl, h⟩
      have hxy : ¬(x1 = 0 ∧ y1 = 0) := by
        rintro ⟨rfl, rfl⟩
        apply hvar
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [eh, P.d_aeval_aff, map_zero]
        · rw [ek, P.d_aeval_aff, map_zero]
        · rw [ex, P.d_aeval_aff, map_zero]
        · rw [ey, P.d_aeval_aff, map_zero]
      have hroot : ∀ t, ((x1 * t + x0 = 0 ∨ (x1 - 0) * t + (x0 - h0) = 0) ∨
          (y1 * t + y0 = 0 ∨ (y1 - 0) * t + (y0 - k0) = 0)) → p1 * t + p0 = 0 := by
        intro t ht
        by_contra hne
        obtain ⟨a, b, c, d⟩ := RC t (mul_ne_zero (by simpa using hh0') hne)
        rcases ht with (h | h) | (h | h)
        exacts [a h, c h, b h, d h]
      by_cases hx1 : x1 = 0
      · have hy1 : y1 ≠ 0 := fun h => hxy ⟨hx1, h⟩
        have ta : y1 * (-y0 / y1) + y0 = 0 := by field_simp; ring
        have tb : (y1 - 0) * ((k0 - y0) / y1) + (y0 - k0) = 0 := by field_simp; ring
        refine hp' (two_roots_aff (x := -y0 / y1) (y := (k0 - y0) / y1) ?_
          (hroot _ (Or.inr (Or.inl ta))) (hroot _ (Or.inr (Or.inr tb))))
        intro h
        have h' : k0 / y1 = 0 := by
          have : k0 / y1 = (k0 - y0) / y1 - -y0 / y1 := by ring
          rw [this, ← h]; ring
        rcases div_eq_zero_iff.mp h' with h | h
        · exact hk0' h
        · exact hy1 h
      · have ta : x1 * (-x0 / x1) + x0 = 0 := by field_simp; ring
        have tb : (x1 - 0) * ((h0 - x0) / x1) + (x0 - h0) = 0 := by field_simp; ring
        refine hp' (two_roots_aff (x := -x0 / x1) (y := (h0 - x0) / x1) ?_
          (hroot _ (Or.inl (Or.inl ta))) (hroot _ (Or.inl (Or.inr tb))))
        intro h
        have h' : h0 / x1 = 0 := by
          have : h0 / x1 = (h0 - x0) / x1 - -x0 / x1 := by ring
          rw [this, ← h]; ring
        rcases div_eq_zero_iff.mp h' with h | h
        · exact hh0' h
        · exact hx1 h
    · -- `k` varies: the symmetric shape forces `h` to vary as well
      obtain ⟨r0, r1, -, -, hne, -⟩ := adjacent_shape (h1 := k1) (h0 := k0) (k1 := h1) (k0 := h0)
        (p1 := q1) (p0 := q0) (q1 := p1) (q0 := p0) (x1 := y1) (x0 := y0) (y1 := x1) (y0 := x0)
        hι (fun t => (hB t).symm) (fun t => by linear_combination hIe t)
        (fun t ht =>
          have ht' : (h1 * t + h0) * (p1 * t + p0) ≠ 0 := by rw [hB t]; exact ht
          ⟨(RC t ht').2.1, (RC t ht').1, (RC t ht').2.2.2, (RC t ht').2.2.1⟩)
        hq' hp' hh' hk1
      exact hne hh1
  · obtain ⟨r0, r1, hr01, h0e, hk1, k0e, x1e, x0e, y1e, y0e, hp1, p0e, -⟩ :=
      adjacent_shape hι hB hIe RC hp' hq' hk' hh1
    have x1e' := x1e.symm
    have y1e' := y1e.symm
    subst x1e' y1e'
    subst h0e k0e x0e y0e p0e
    have hu : ∀ a r : C, aeval P.ξ (aff a (-a * r)) =
        algebraMap C F a * (P.ξ - algebraMap C F r) := by
      intro a r; rw [aeval_aff, map_mul, map_neg]; ring
    have hTK : h * k ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [hT]; exact aeval_mem_adjoin_xi P _
    have hdTK : P.d (h * k) ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [hT, P.d_aeval]; exact aeval_mem_adjoin_xi P _
    have hBK : β ^ 2 ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [hβP]; exact aeval_mem_adjoin_xi P _
    have hdBK : P.d (β ^ 2) ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [hβP, P.d_aeval]; exact aeval_mem_adjoin_xi P _
    have h4K : (4 : F) ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [← map_ofNat (algebraMap C F) 4]; exact IntermediateField.algebraMap_mem _ _
    have h3K : (3 : F) ∈ IntermediateField.adjoin C {P.ξ} := by
      rw [← map_ofNat (algebraMap C F) 3]; exact IntermediateField.algebraMap_mem _ _
    rw [hu] at eh ek ex ey ep
    have hβ' : β ^ 2 = algebraMap C F (h1 * p1) * (P.ξ - algebraMap C F r0)
        * (P.ξ - algebraMap C F r1) := by
      have e : β ^ 2 = h * (β ^ 2 / h) := by field_simp
      rw [e, ep, eh, map_mul]; ring
    have hk1h : h1 * k1 ≠ 0 := mul_ne_zero hh1 hk1
    refine survivor_false P hr01 (cB := h1 * p1) (e0 := -(h1 * k1)) (e1 := h1 * k1)
      (e2 := h1 * k1 * (r0 - r1)) (e3 := h1 * k1 * (r1 - r0)) (mul_ne_zero hh1 hp1)
      (neg_ne_zero.mpr hk1h) hk1h (mul_ne_zero hk1h (sub_ne_zero.mpr hr01))
      (mul_ne_zero hk1h (sub_ne_zero.mpr hr01.symm)) hβ' ρ ?_ ?_ ?_ ?_ U
      (g := algebraMap C F lam * (4 * P.d (h * k) * (β ^ 2)⁻¹ ^ 2
        - 3 * (h * k) * (β ^ 2)⁻¹ ^ 3 * P.d (β ^ 2))) ?_ ?_
    · rw [hρ.1, eh, ek, map_neg, map_mul]; ring
    · rw [hρ.2.1, ex, ey, map_mul]; ring
    · rw [hρ.2.2.1, ex, eh, ey]; simp only [map_mul, map_sub]; ring
    · rw [hρ.2.2.2, ex, ey, ek]; simp only [map_mul, map_sub]; ring
    · exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (mul_mem (mul_mem h4K hdTK) (pow_mem (inv_mem hBK) 2))
          (mul_mem (mul_mem (mul_mem h3K hTK) (pow_mem (inv_mem hBK) 3)) hdBK))
    · rw [hthird]; field_simp

/-! ## The packaged exclusion and the hypothesis `hAdjacent` -/

/-- **Leading flow-box data of two adjacent binary zeros** (Section 4.5): the coefficient identities
that the TeX derives from Newton's equations in a tangential flow box when the only two vanishing
lengths meet at one body. `h, k` are the limiting large components of the two edges, `β` the
common leading signed length (`B = β²`), `(x, y)` body four relative to the shared body, `ρ` the
four limiting exterior signed lengths. The three alternatives are `δ = 2n`, `0 < δ - 2n < n`,
`δ - 2n ≥ n` (`δ = 2m - 3n`; `δ < 2n` is excluded in the TeX by the order count of Section `sec:d2-tangent-adjacent`). -/
def AdjacentLeading (P : FlowCoeff C F) : Prop :=
  ∃ (h k β x y : F) (ι U : C) (ρ : Fin 4 → F),
    h ≠ 0 ∧ k ≠ 0 ∧ β ≠ 0 ∧ P.d (P.d h) = 0 ∧ P.d (P.d k) = 0 ∧
    ((∃ μ : C, μ ≠ 0 ∧ P.d (P.d (β ^ 2 / h)) = algebraMap C F μ * k * β⁻¹ ^ 3 ∧
        P.d (P.d (β ^ 2 / k)) = -(algebraMap C F μ * h * β⁻¹ ^ 3)) ∨
      (P.d (P.d (β ^ 2 / h)) = 0 ∧ P.d (P.d (β ^ 2 / k)) = 0 ∧
        P.d (P.d x) = 0 ∧ P.d (P.d y) = 0 ∧
        ¬(P.d h = 0 ∧ P.d k = 0 ∧ P.d x = 0 ∧ P.d y = 0) ∧
        ι ≠ 0 ∧ 3 * x * y - h * y - k * x - h * k = algebraMap C F ι ∧
        (∀ i, ρ i ≠ 0) ∧
        (ρ 0 ^ 2 = -(h * k) ∧ ρ 1 ^ 2 = x * y ∧ ρ 2 ^ 2 = (x - h) * y ∧ ρ 3 ^ 2 = x * (y - k)) ∧
        ((4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2) = 0 ∧
            (P.d h = 0 → P.d k = 0 → P.d β = 0 →
              ∃ p : C[X], algebraMap C F U - ∑ i, (ρ i)⁻¹ = aeval P.ξ p)) ∨
          (∃ lam : C, P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, (ρ i)⁻¹)))) =
            algebraMap C F lam *
              (4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2))))))

/-- **Section 4.5**: adjacent binary zeros cannot support a tangential divisor. -/
theorem AdjacentLeading.false {P : FlowCoeff C F} (H : AdjacentLeading P) : False := by
  obtain ⟨h, k, β, x, y, ι, U, ρ, hh0, hk0, hβ0, hh, hk, hcase⟩ := H
  rcases hcase with ⟨μ, hμ, hp, hq⟩ | ⟨hp, hq, hx, hy, hvar, hι, hI, hρ₀, hρ, hcase⟩
  · exact adjacent_critical P.d μ hμ hh0 hk0 hβ0 hh hk hp hq
  · rcases hcase with ⟨hlead, hpoly⟩ | ⟨lam, hthird⟩
    · exact adjacent_small P hh0 hk0 hβ0 hh hk hp hlead hx hy hvar ι hι hI ρ hρ₀ hρ U hpoly
    · exact adjacent_large P hβ0 hh hk hp hq hx hy hvar ι hι hI ρ hρ₀ hρ U lam hthird

open DimTwoGraphs in
/-- **The hypothesis `hAdjacent` of `no_complementary_pole`** (exact shape). `Pc, M` are the
limiting circular coordinates; the only input is that two adjacent zeros (and no other zero)
produce the leading data `AdjacentLeading` of Section 4.5 in the flow box. -/
theorem adjacent_excluded [DecidableEq F] (P : FlowCoeff C F) (Pc M : Fin 4 → F)
    (hlead : maskCount (fun e => eqMask Pc e || eqMask M e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask Pc e || eqMask M e) = true ∧
        (eqMask Pc f || eqMask M f) = true) → AdjacentLeading P) :
    maskCount (fun e => eqMask Pc e || eqMask M e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask Pc e || eqMask M e) = true ∧
        (eqMask Pc f || eqMask M f) = true) → False :=
  fun h2 hex => (hlead h2 hex).false

open DimTwoGraphs Finset in
/-- `no_complementary_pole` with its hypothesis `hAdjacent` discharged by Section 4.5. -/
theorem no_complementary_pole_of_adjacentLeading [DecidableEq F] {L : Type*} [Field L]
    [Algebra C L] {X : Derivation C L L} (FB : TangentFlowBox C F X) (r : Fin 6 → L) (U : C)
    (hU : ∑ e, (r e)⁻¹ = algebraMap C L U)
    (Pc M : Fin 4 → F)
    (hzero : ∀ e, (FB.emb (r e)⁻¹).orderTop < 0 ↔ (eqMask Pc e || eqMask M e) = true)
    (hP : 2 ≤ (univ.image Pc).card) (hM : 2 ≤ (univ.image M).card)
    (h5 : 5 ≤ (univ.image Pc).card + (univ.image M).card)
    (hlead : maskCount (fun e => eqMask Pc e || eqMask M e) = 2 →
      (∃ e f : Fin 6, f ≠ e ∧ f ≠ compEdge e ∧ (eqMask Pc e || eqMask M e) = true ∧
        (eqMask Pc f || eqMask M f) = true) → AdjacentLeading FB.toFlowCoeff)
    (hA : PatternA (eqMask Pc) (eqMask M) → False)
    (hB : PatternB (eqMask Pc) (eqMask M) → False)
    (hC : PatternC (eqMask Pc) (eqMask M) → False)
    (hD : PatternD (eqMask Pc) (eqMask M) → False)
    (e : Fin 6) : 0 ≤ (FB.emb ((r e)⁻¹ + (r (compEdge e))⁻¹)).orderTop :=
  no_complementary_pole FB r U hU Pc M hzero hP hM h5
    (adjacent_excluded FB.toFlowCoeff Pc M hlead) hA hB hC hD e

end

end DimTwoTangent
end Saari.EqualMass
