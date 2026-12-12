import Saari.EqualMassDimTwo.TangentPoint
import Saari.EqualMassDimTwo.TanOscillator

/-!
# Equal-Mass (`no_dim_two`): tangential disjoint nontrue binaries (`0 sorry`)

`saari_equal_mass.tex` Section 4.3 (`sec:d2-tangent-binaries`), at the level of the leading flow-box coefficients.
Notation of the TeX: `h, k` the limiting large circular components of the two binaries in the frame
`W = (1, 1)`, `B = β²` the common divided squared length, `B/h`, `B/k` the divided small components,
`δ = 2m - 3n`.  The four exterior signed lengths `ρ i j` have squares

* same axis: `1 + σᵢ (h + σⱼ k)/2`,
* opposite axes: `(1 + σᵢ h/2)(1 + σⱼ k/2)`, with `σ₀ = 1`, `σ₁ = -1`.

Proved here (hypotheses = the coefficient identities derived in the TeX from Newton's equations):

* `disjoint_delta_zero` (`δ = 0`, Section `sec:d2-tangent-binaries`): oscillators with multipliers `A`, `-A` and constant
  `B`, with `k` algebraic over `C(h)`: impossible.
* `disjoint_delta_small` (`0 < δ < n`, Section `sec:d2-tangent-binaries`): affine components with constant product.
* `disjoint_same_axis`, `disjoint_opposite_axes` (`δ ≥ n`, Section `sec:d2-tangent-binaries`): affine components and
  `(β³ (U - U_ext))''' = λ β⁻³ B'` (`λ = 2` for `δ = n`, `λ = 0` for `δ > n`): impossible.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Affine polynomials and signs -/

/-- the affine polynomial `α X + γ`. -/
def aff (α γ : C) : C[X] := Polynomial.C α * X + Polynomial.C γ

omit [CharZero C] in
@[simp] lemma eval_aff (α γ x : C) : (aff α γ).eval x = α * x + γ := by simp [aff]

omit [CharZero C] in
lemma aeval_aff (ξ : F) (α γ : C) :
    aeval ξ (aff α γ) = algebraMap C F α * ξ + algebraMap C F γ := by simp [aff]

omit [CharZero C] in
lemma aff_zero_zero : aff (0 : C) 0 = 0 := by simp [aff]

/-- vanishing order of `α X + γ` at `x`. -/
def vord (α γ x : C) : ℕ := if α * x + γ = 0 then 1 else 0

/-- cofactor of `α X + γ` at `x`. -/
def cof (α γ x : C) : C[X] := if α * x + γ = 0 then Polynomial.C α else aff α γ

omit [CharZero C] in
lemma aff_factor (α γ x : C) : aff α γ = (X - Polynomial.C x) ^ vord α γ x * cof α γ x := by
  unfold vord cof
  split_ifs with h
  · have hγ : γ = -(α * x) := by linear_combination h
    rw [hγ, pow_one]; simp only [aff, map_neg, map_mul]; ring
  · simp

omit [CharZero C] in
lemma vord_eq_one {α γ x : C} (h : α * x + γ = 0) : vord α γ x = 1 := by unfold vord; simp [h]

omit [CharZero C] in
lemma vord_eq_zero {α γ x : C} (h : α * x + γ ≠ 0) : vord α γ x = 0 := by unfold vord; simp [h]

omit [CharZero C] in
lemma vord_le_one (α γ x : C) : vord α γ x ≤ 1 := by unfold vord; split_ifs <;> simp

omit [CharZero C] in
lemma cof_eval_of_eq {α γ x : C} (h : α * x + γ = 0) : (cof α γ x).eval x = α := by
  unfold cof; simp [h]

omit [CharZero C] in
lemma cof_eval_of_ne {α γ x : C} (h : α * x + γ ≠ 0) : (cof α γ x).eval x = α * x + γ := by
  unfold cof; simp [h]

omit [CharZero C] in
lemma cof_eval_ne {α γ x : C} (h : aff α γ ≠ 0) : (cof α γ x).eval x ≠ 0 := by
  by_cases h0 : α * x + γ = 0
  · rw [cof_eval_of_eq h0]
    rintro rfl
    apply h
    have : γ = 0 := by simpa using h0
    rw [this]; exact aff_zero_zero
  · rw [cof_eval_of_ne h0]; exact h0

omit [CharZero C] in
lemma two_roots_aff {α γ x y : C} (hxy : x ≠ y) (hx : α * x + γ = 0) (hy : α * y + γ = 0) :
    α = 0 ∧ γ = 0 := by
  have h1 : α * (x - y) = 0 := by linear_combination hx - hy
  have hα : α = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hxy
  exact ⟨hα, by rw [hα] at hx; simpa using hx⟩

/-- the signs `σ₀ = 1`, `σ₁ = -1`. -/
def sg (i : Fin 2) : C := if i = 0 then 1 else -1

omit [CharZero C] in
lemma sg_sq (i : Fin 2) : (sg i : C) * sg i = 1 := by unfold sg; split_ifs <;> ring

omit [CharZero C] in
lemma sg_of_ne {i s : Fin 2} (h : i ≠ s) : (sg i : C) = -sg s := by
  fin_cases i <;> fin_cases s <;> simp_all [sg]

lemma sg_ne_zero (i : Fin 2) : (sg i : C) ≠ 0 := by
  intro h; have := sg_sq (C := C) i; rw [h] at this; simp at this

lemma sg_inj {i s : Fin 2} (h : (sg i : C) = sg s) : i = s := by
  by_contra hne
  have h1 := sg_of_ne (C := C) hne
  rw [h] at h1
  have : (sg s : C) = 0 := by linear_combination (1 / 2 : C) * h1
  exact sg_ne_zero s this

omit [CharZero C] in
lemma exists_other (j : Fin 2) : ∃ j' : Fin 2, j' ≠ j := by
  fin_cases j
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-! ## `δ = 0` and `0 < δ < n` -/

/-- A constant nonzero product of two affine functions has constant factors
(Section 4.3, `sec:d2-tangent-binaries`). -/
theorem const_of_affine_mul_const (D : Derivation C F F) {f g : F} (hg0 : g ≠ 0)
    (hf : D (D f) = 0) (hg : D (D g) = 0) (hfg : D (f * g) = 0) : D f = 0 := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have h1 : f * D g + g * D f = 0 := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hfg; exact hfg
  have h2 : 2 * (D f * D g) = 0 := by
    have h := congrArg D h1
    simp only [map_add, D.leibniz, smul_eq_mul, hf, hg, map_zero] at h
    linear_combination h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2F) with h | h
  · exact h
  · rw [h, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hg0

/-- **Section 4.3, `0 < δ < n`** (Section `sec:d2-tangent-binaries`): all four limiting components are affine and their
common product `B` is constant; then `h, k` are both constant. -/
theorem disjoint_delta_small (D : Derivation C F F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hB : D (β ^ 2) = 0)
    (hh : D (D h) = 0) (hp : D (D (β ^ 2 / h)) = 0)
    (hk : D (D k) = 0) (hq : D (D (β ^ 2 / k)) = 0)
    (hvar : ¬(D h = 0 ∧ D k = 0)) : False := by
  have hb : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  refine hvar ⟨const_of_affine_mul_const D (div_ne_zero hb hh0) hh hp ?_,
    const_of_affine_mul_const D (div_ne_zero hb hk0) hk hq ?_⟩
  · rw [mul_div_cancel₀ _ hh0]; exact hB
  · rw [mul_div_cancel₀ _ hk0]; exact hB

/-- `(f'/f)² = A` for an oscillator pair `f`, `B/f` with constant product. -/
private lemma log_sq_of_pair (D : Derivation C F F) {f B A : F} (hf0 : f ≠ 0) (hB0 : B ≠ 0)
    (hB : D B = 0) (hf : D (D f) = A * f) (hg : D (D (B / f)) = A * (B / f)) :
    (D f / f) ^ 2 = A := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e1 := DimTwoTan.oscillator_log_deriv D hf hf0
  have e2 := DimTwoTan.oscillator_log_deriv D hg (div_ne_zero hB0 hf0)
  have hlog : D (B / f) / (B / f) = -(D f / f) := by
    rw [div_eq_mul_inv B f, D.leibniz, D.leibniz_inv, hB]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hlog, map_neg, neg_sq] at e2
  have : 2 * (A - (D f / f) ^ 2) = 0 := by linear_combination -e1 - e2
  have := (mul_eq_zero.mp this).resolve_left h2F
  linear_combination -this

/-- **Section 4.3, `δ = 0`** (Section `sec:d2-tangent-binaries`): the pairs `(h, B/h)`, `(k, B/k)` satisfy the oscillator
equations with opposite multipliers `A = -2β⁻³`, `-A`, `B` is constant, and `k` is algebraic over
`C(h)` (both live on the divisor curve). Then `dk/k = ± i dh/h`, which is impossible. -/
theorem disjoint_delta_zero (P : FlowCoeff C F) {h k β A : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hB : P.d (β ^ 2) = 0)
    (hh : P.d (P.d h) = A * h) (hp : P.d (P.d (β ^ 2 / h)) = A * (β ^ 2 / h))
    (hk : P.d (P.d k) = -A * k) (hq : P.d (P.d (β ^ 2 / k)) = -A * (β ^ 2 / k))
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0))
    (halg : IsAlgebraic (IntermediateField.adjoin C {h}) k) : False := by
  have hb : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have eH := log_sq_of_pair P.d hh0 hb hB hh hp
  have eG := log_sq_of_pair P.d hk0 hb hB hk hq
  by_cases hdh : P.d h = 0
  · have hA : A = 0 := by rw [← eH, hdh]; simp
    have hG : P.d k / k = 0 := by
      have : (P.d k / k) ^ 2 = 0 := by rw [eG, hA]; simp
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    exact hvar ⟨hdh, by simpa [hk0] using hG⟩
  · exact no_imaginary_log_ratio P hh0 hk0 hdh halg (by rw [eG, eH])

/-! ## `δ ≥ n`: opposite axes -/

/-- Core for opposite axes when `h` varies. -/
private theorem opp_core (P : FlowCoeff C F) {h k β : F}
    {a b c d a' b' : C} (hh : h = aeval P.ξ (aff a b)) (hk : k = aeval P.ξ (aff c d))
    (hβ : β ^ 2 = aeval P.ξ (aff a b * aff a' b')) (hβ0 : β ≠ 0)
    (hkdvd : ∀ x : C, c * x + d = 0 → (a * x + b) * (a' * x + b') = 0)
    (ha : a ≠ 0)
    (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 =
      (1 + algebraMap C F (sg i) * h / 2) * (1 + algebraMap C F (sg j) * k / 2))
    (U lam : C)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, ∑ j, (ρ i j)⁻¹)))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) : False := by
  set αA : Fin 2 → C := fun i => sg i * a / 2 with hαA
  set γA : Fin 2 → C := fun i => 1 + sg i * b / 2 with hγA
  set αB : Fin 2 → C := fun j => sg j * c / 2 with hαB
  set γB : Fin 2 → C := fun j => 1 + sg j * d / 2 with hγB
  have hA : ∀ i, 1 + algebraMap C F (sg i) * h / 2 = aeval P.ξ (aff (αA i) (γA i)) := by
    intro i
    rw [hh, aeval_aff, aeval_aff]
    simp only [hαA, hγA, map_add, map_mul, map_div₀, map_one, map_ofNat]; ring
  have hBf : ∀ j, 1 + algebraMap C F (sg j) * k / 2 = aeval P.ξ (aff (αB j) (γB j)) := by
    intro j
    rw [hk, aeval_aff, aeval_aff]
    simp only [hαB, hγB, map_add, map_mul, map_div₀, map_one, map_ofNat]; ring
  have hsq : ∀ i j, ρ i j ^ 2 = aeval P.ξ (aff (αA i) (γA i) * aff (αB j) (γB j)) := by
    intro i j; rw [hρ, hA, hBf, map_mul]
  have hAne : ∀ i, aff (αA i) (γA i) ≠ 0 := by
    intro i h0
    have := hsq i 0
    rw [h0, zero_mul, map_zero] at this
    exact hρ0 i 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hBne : ∀ j, aff (αB j) (γB j) ≠ 0 := by
    intro j h0
    have := hsq 0 j
    rw [h0, mul_zero, map_zero] at this
    exact hρ0 0 j (pow_eq_zero_iff two_ne_zero |>.mp this)
  -- the two candidate points `h = -2 σ_s`
  set y : Fin 2 → C := fun s => (-2 * sg s - b) / a with hy
  have hyv : ∀ s, a * y s + b = -2 * sg s := by intro s; simp only [hy]; field_simp; ring
  have hy01 : y 0 ≠ y 1 := by
    intro h01
    have h0 := hyv 0
    rw [h01, hyv 1] at h0
    have : (0 : Fin 2) = 1 := sg_inj (C := C) (by linear_combination (1 / 2 : C) * h0)
    exact absurd this (by decide)
  clear_value y
  have hp0 : ¬(a' = 0 ∧ b' = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2, aff_zero_zero, mul_zero, map_zero] at hβ
    exact hβ0 (pow_eq_zero_iff two_ne_zero |>.mp hβ)
  obtain ⟨s, hs⟩ : ∃ s, a' * y s + b' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp0 (two_roots_aff hy01 (hcon 0) (hcon 1))
  set x₀ := y s with hx₀
  have hx : a * x₀ + b = -2 * sg s := hyv s
  have hhx : a * x₀ + b ≠ 0 := by
    rw [hx]; exact mul_ne_zero (by norm_num) (sg_ne_zero s)
  have hB₀ : (aff a b * aff a' b').eval x₀ ≠ 0 := by
    rw [eval_mul, eval_aff, eval_aff]; exact mul_ne_zero hhx hs
  have hkv : c * x₀ + d ≠ 0 := fun h0 => (mul_ne_zero hhx hs) (hkdvd x₀ h0)
  obtain ⟨pt⟩ := P.exists_flowPoint x₀
  -- vanishing of the factors at `x₀`
  have hAval : ∀ i, αA i * x₀ + γA i = 1 - sg i * sg s := by
    intro i; simp only [hαA, hγA]; linear_combination (sg i / 2) * hx
  have hAs : αA s * x₀ + γA s = 0 := by rw [hAval, sg_sq]; ring
  have hAns : ∀ i, i ≠ s → αA i * x₀ + γA i ≠ 0 := by
    intro i hi
    rw [hAval, sg_of_ne hi]
    have := sg_sq (C := C) s
    intro h0
    have : (2 : C) = 0 := by linear_combination h0 - this
    exact two_ne_zero this
  have hBval : ∀ j, αB j * x₀ + γB j = 1 + sg j * (c * x₀ + d) / 2 := by
    intro j; simp only [hαB, hγB]; ring
  let e : Fin 2 × Fin 2 → ℕ := fun x => vord (αA x.1) (γA x.1) x₀ + vord (αB x.2) (γB x.2) x₀
  let R : Fin 2 × Fin 2 → C[X] := fun x => cof (αA x.1) (γA x.1) x₀ * cof (αB x.2) (γB x.2) x₀
  have hρ' : ∀ x : Fin 2 × Fin 2, (fun x : Fin 2 × Fin 2 => ρ x.1 x.2) x ^ 2 =
      aeval P.ξ ((X - Polynomial.C x₀) ^ e x * R x) := by
    intro x
    show ρ x.1 x.2 ^ 2 = _
    rw [hsq]
    congr 1
    conv_lhs => rw [aff_factor (αA x.1) (γA x.1) x₀, aff_factor (αB x.2) (γB x.2) x₀]
    simp only [e, R, pow_add]; ring
  have hR : ∀ x, (R x).eval x₀ ≠ 0 := fun x => by
    simp only [R, eval_mul]
    exact mul_ne_zero (cof_eval_ne (hAne x.1)) (cof_eval_ne (hBne x.2))
  have hρ0' : ∀ x : Fin 2 × Fin 2, (fun x : Fin 2 × Fin 2 => ρ x.1 x.2) x ≠ 0 :=
    fun x => hρ0 x.1 x.2
  have hsum : ∑ i, ∑ j, (ρ i j)⁻¹ = ∑ x : Fin 2 × Fin 2, (ρ x.1 x.2)⁻¹ :=
    (Fintype.sum_prod_type (fun x : Fin 2 × Fin 2 => (ρ x.1 x.2)⁻¹)).symm
  rw [hsum] at hthird
  have hY := pt.sum_integral hβ hB₀ (ρ := fun x : Fin 2 × Fin 2 => ρ x.1 x.2) U lam hthird
  by_cases hj : ∃ j₀, 1 + sg j₀ * (c * x₀ + d) / 2 = 0
  · -- a double zero: unique strongest pole
    obtain ⟨j₀, hj₀⟩ := hj
    have hBj : αB j₀ * x₀ + γB j₀ = 0 := by rw [hBval]; exact hj₀
    have hBn : ∀ j, j ≠ j₀ → αB j * x₀ + γB j ≠ 0 := by
      intro j hjj h0
      rw [hBval] at h0
      apply hjj
      apply sg_inj (C := C)
      have : (sg j - sg j₀) * (c * x₀ + d) = 0 := by linear_combination 2 * h0 - 2 * hj₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hkv)
    refine pt.ext_pole_unique hβ hB₀ hρ' hρ0' hR hY (s, j₀) ?_ ?_
    · simp only [e, vord_eq_one hAs, vord_eq_one hBj]; norm_num
    · intro x hxne
      simp only [e, vord_eq_one hAs, vord_eq_one hBj]
      by_cases h1 : x.1 = s
      · have h2 : x.2 ≠ j₀ := fun h2 => hxne (Prod.ext h1 h2)
        rw [vord_eq_zero (hBn _ h2)]
        have := vord_le_one (αA x.1) (γA x.1) x₀
        omega
      · rw [vord_eq_zero (hAns _ h1)]
        have := vord_le_one (αB x.2) (γB x.2) x₀
        omega
  · -- two half poles with distinct cofactors
    push Not at hj
    have hBn : ∀ j, αB j * x₀ + γB j ≠ 0 := fun j => by rw [hBval]; exact hj j
    refine pt.ext_pole_double hβ hB₀ hρ' hρ0' hR hY (s, 0) (s, 1) (by simp) ?_ ?_ ?_ ?_
    · simp only [e, vord_eq_one hAs, vord_eq_zero (hBn 0)]; norm_num
    · simp only [e, vord_eq_one hAs, vord_eq_zero (hBn 0), vord_eq_zero (hBn 1)]
    · simp only [R, eval_mul, cof_eval_of_eq hAs, cof_eval_of_ne (hBn 0), cof_eval_of_ne (hBn 1),
        hBval]
      intro h0
      have hαs : αA s ≠ 0 := by
        simp only [hαA]
        exact div_ne_zero (mul_ne_zero (sg_ne_zero s) ha) two_ne_zero
      have h1 : αA s * (c * x₀ + d) = 0 := by
        have e0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
        have e1 : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
        rw [e0, e1] at h0
        linear_combination h0
      exact (mul_ne_zero hαs hkv) h1
    · intro x hx1 hx2
      have h1 : x.1 ≠ s := by
        intro h1
        have : x.2 = 0 ∨ x.2 = 1 := by
          rcases x with ⟨x1, x2⟩; fin_cases x2 <;> simp
        rcases this with h2 | h2
        · exact hx1 (Prod.ext h1 h2)
        · exact hx2 (Prod.ext h1 h2)
      simp only [e, vord_eq_one hAs, vord_eq_zero (hBn 0), vord_eq_zero (hAns _ h1),
        vord_eq_zero (hBn x.2)]
      norm_num

/-- Coefficients of the affine limiting components. -/
private theorem affine_data (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0)) :
    ∃ a b c d a' b' c' d' : C, h = aeval P.ξ (aff a b) ∧ k = aeval P.ξ (aff c d) ∧
      β ^ 2 = aeval P.ξ (aff a b * aff a' b') ∧ β ^ 2 = aeval P.ξ (aff c d * aff c' d') ∧
      (∀ x : C, (a * x + b) * (a' * x + b') = (c * x + d) * (c' * x + d')) ∧ (a ≠ 0 ∨ c ≠ 0) := by
  obtain ⟨a, b, e1⟩ := P.affine_of_dd_eq_zero hh
  obtain ⟨c, d, e2⟩ := P.affine_of_dd_eq_zero hk
  obtain ⟨a', b', e3⟩ := P.affine_of_dd_eq_zero hp
  obtain ⟨c', d', e4⟩ := P.affine_of_dd_eq_zero hq
  have f1 : β ^ 2 = aeval P.ξ (aff a b * aff a' b') := by
    rw [map_mul]; show _ = aeval P.ξ (Polynomial.C a * X + Polynomial.C b) * aeval P.ξ
      (Polynomial.C a' * X + Polynomial.C b')
    rw [← e1, ← e3]; field_simp
  have f2 : β ^ 2 = aeval P.ξ (aff c d * aff c' d') := by
    rw [map_mul]; show _ = aeval P.ξ (Polynomial.C c * X + Polynomial.C d) * aeval P.ξ
      (Polynomial.C c' * X + Polynomial.C d')
    rw [← e2, ← e4]; field_simp
  have hpoly : aff a b * aff a' b' = aff c d * aff c' d' := P.aeval_xi_injective (f1.symm.trans f2)
  refine ⟨a, b, c, d, a', b', c', d', e1, e2, f1, f2, ?_, ?_⟩
  · intro x
    have := congrArg (eval x) hpoly
    simpa using this
  · by_contra hcon
    push Not at hcon
    apply hvar
    constructor
    · rw [e1, hcon.1]; simp
    · rw [e2, hcon.2]; simp

/-- **Section 4.3, `δ ≥ n`, opposite axes** (Section `sec:d2-tangent-binaries`). All four limiting components
`h, k, B/h, B/k` are affine in `ξ`, not both of `h, k` are constant, the exterior squares are
`(1 ± h/2)(1 ± k/2)`, and the potential equation gives
`(β³ (U - U_ext))''' = λ β⁻³ B'` (`λ = 2` if `δ = n`, `λ = 0` if `δ > n`). Impossible: some
exterior reciprocal has an uncancelled pole at a finite point with `B ≠ 0`. -/
theorem disjoint_opposite_axes (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0))
    (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 =
      (1 + algebraMap C F (sg i) * h / 2) * (1 + algebraMap C F (sg j) * k / 2))
    (U lam : C)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, ∑ j, (ρ i j)⁻¹)))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) : False := by
  obtain ⟨a, b, c, d, a', b', c', d', e1, e2, f1, f2, hev, hac⟩ :=
    affine_data P hh0 hk0 hh hp hk hq hvar
  rcases hac with ha | hc
  · refine opp_core P e1 e2 f1 hβ0 (fun x hx => ?_) ha ρ hρ0 hρ U lam hthird
    rw [hev, hx, zero_mul]
  · refine opp_core P e2 e1 f2 hβ0 (fun x hx => ?_) hc (fun i j => ρ j i) (fun i j => hρ0 j i)
      (fun i j => by rw [hρ, mul_comm]) U lam ?_
    · rw [← hev, hx, zero_mul]
    · rw [Finset.sum_comm]; exact hthird

/-! ## `δ ≥ n`: same axis -/

/-- **Section 4.3, `δ ≥ n`, same axis** (Section `sec:d2-tangent-binaries`). As `disjoint_opposite_axes`, with exterior
squares `1 ± (h + k)/2`, `1 ± (h - k)/2`. -/
theorem disjoint_same_axis (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0))
    (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 =
      1 + algebraMap C F (sg i) * (h + algebraMap C F (sg j) * k) / 2)
    (U lam : C)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, ∑ j, (ρ i j)⁻¹)))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) : False := by
  obtain ⟨a, b, c, d, a', b', c', d', e1, e2, hβ, f2, hev, hac⟩ :=
    affine_data P hh0 hk0 hh hp hk hq hvar
  set αS : Fin 2 → Fin 2 → C := fun i j => sg i * (a + sg j * c) / 2 with hαS
  set γS : Fin 2 → Fin 2 → C := fun i j => 1 + sg i * (b + sg j * d) / 2 with hγS
  have hsq : ∀ i j, ρ i j ^ 2 = aeval P.ξ (aff (αS i j) (γS i j)) := by
    intro i j
    rw [hρ, e1, e2, aeval_aff, aeval_aff, aeval_aff]
    simp only [hαS, hγS, map_add, map_mul, map_div₀, map_one, map_ofNat]; ring
  have hSne : ∀ i j, aff (αS i j) (γS i j) ≠ 0 := by
    intro i j h0
    have := hsq i j
    rw [h0, map_zero] at this
    exact hρ0 i j (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hSval : ∀ i j x, αS i j * x + γS i j = 1 + sg i * ((a * x + b) + sg j * (c * x + d)) / 2 := by
    intro i j x; simp only [hαS, hγS]; ring
  have hb0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hne4 : ¬(a = 0 ∧ b = 0) ∧ ¬(a' = 0 ∧ b' = 0) ∧ ¬(c = 0 ∧ d = 0) ∧ ¬(c' = 0 ∧ d' = 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩
    · rw [h1, h2, aff_zero_zero, zero_mul, map_zero] at hβ; exact hb0 hβ
    · rw [h1, h2, aff_zero_zero, mul_zero, map_zero] at hβ; exact hb0 hβ
    · rw [h1, h2, aff_zero_zero, zero_mul, map_zero] at f2; exact hb0 f2
    · rw [h1, h2, aff_zero_zero, mul_zero, map_zero] at f2; exact hb0 f2
  obtain ⟨hhP, hpP, hkP, hqP⟩ := hne4
  -- a varying sum or difference
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, a + sg j₀ * c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have e0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
    have e1' : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
    rw [e0] at h0
    rw [e1'] at h1
    have ha : a = 0 := by linear_combination (1 / 2 : C) * h0 + (1 / 2 : C) * h1
    have hc : c = 0 := by linear_combination (1 / 2 : C) * h0 - (1 / 2 : C) * h1
    rcases hac with h | h
    · exact h ha
    · exact h hc
  set y : Fin 2 → C := fun i => (-2 * sg i - (b + sg j₀ * d)) / (a + sg j₀ * c) with hy
  have hyv : ∀ i, (a * y i + b) + sg j₀ * (c * y i + d) = -2 * sg i := by
    intro i; simp only [hy]; field_simp; ring
  have hyinj : ∀ i i', y i = y i' → i = i' := by
    intro i i' hii
    have h0 := hyv i
    rw [hii, hyv i'] at h0
    exact (sg_inj (C := C) (by linear_combination (-1 / 2 : C) * h0)).symm
  clear_value y
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (a * y i₀ + b) * (a' * y i₀ + b') ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hy01 : y 0 ≠ y 1 := fun h => absurd (hyinj 0 1 h) (by decide)
    have hall : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
    -- `h` vanishes at one of the two points
    obtain ⟨ia, hia⟩ : ∃ ia, a * y ia + b = 0 := by
      by_contra hno
      push Not at hno
      exact hpP (two_roots_aff hy01 ((mul_eq_zero.mp (hcon 0)).resolve_left (hno 0))
        ((mul_eq_zero.mp (hcon 1)).resolve_left (hno 1)))
    obtain ⟨ib, hib⟩ : ∃ ib, c * y ib + d = 0 := by
      by_contra hno
      push Not at hno
      have hc0 := hcon 0
      have hc1 := hcon 1
      rw [hev] at hc0 hc1
      exact hqP (two_roots_aff hy01 ((mul_eq_zero.mp hc0).resolve_left (hno 0))
        ((mul_eq_zero.mp hc1).resolve_left (hno 1)))
    by_cases hab : ia = ib
    · subst hab
      have h0 := hyv ia
      rw [hia, hib] at h0
      exact sg_ne_zero (C := C) ia (by linear_combination (1 / 2 : C) * h0)
    · -- the other combination is the constant `2 σ_ia`
      obtain ⟨j₁, hj₁⟩ := exists_other j₀
      have hsj : (sg j₁ : C) = -sg j₀ := sg_of_ne hj₁
      have hsb : (sg ib : C) = -sg ia := sg_of_ne (Ne.symm hab)
      have va := hyv ia
      have vb := hyv ib
      rw [hia] at va
      rw [hib] at vb
      have r1 : (a + sg j₁ * c) * y ia + (b + sg j₁ * d - 2 * sg ia) = 0 := by
        rw [hsj]; linear_combination hia - va
      have r2 : (a + sg j₁ * c) * y ib + (b + sg j₁ * d - 2 * sg ia) = 0 := by
        rw [hsj]; linear_combination vb - sg j₀ * hib - 2 * hsb
      obtain ⟨z1, z2⟩ := two_roots_aff (fun h => hab (hyinj _ _ h)) r1 r2
      apply hSne ib j₁
      have hα0 : αS ib j₁ = 0 := by simp only [hαS]; rw [z1]; ring
      have hγ0 : γS ib j₁ = 0 := by
        simp only [hγS]
        have := sg_sq (C := C) ia
        linear_combination (sg ib / 2) * z2 + sg ia * hsb - this
      rw [hα0, hγ0]; exact aff_zero_zero
  set x₀ := y i₀ with hx₀
  have hx : (a * x₀ + b) + sg j₀ * (c * x₀ + d) = -2 * sg i₀ := hyv i₀
  have hH : a * x₀ + b ≠ 0 := left_ne_zero_of_mul hi₀
  have hK : c * x₀ + d ≠ 0 := by
    rw [hev] at hi₀; exact left_ne_zero_of_mul hi₀
  have hB₀ : (aff a b * aff a' b').eval x₀ ≠ 0 := by
    rw [eval_mul, eval_aff, eval_aff]; exact hi₀
  obtain ⟨pt⟩ := P.exists_flowPoint x₀
  have hS0 : αS i₀ j₀ * x₀ + γS i₀ j₀ = 0 := by
    rw [hSval, hx]
    have := sg_sq (C := C) i₀
    linear_combination -this
  have hSn : ∀ i j, (i, j) ≠ (i₀, j₀) → αS i j * x₀ + γS i j ≠ 0 := by
    intro i j hij h0
    rw [hSval] at h0
    have hsi := sg_sq (C := C) i
    by_cases hjj : j = j₀
    · subst hjj
      have hii : i ≠ i₀ := fun h => hij (by rw [h])
      rw [hx, sg_of_ne hii] at h0
      have := sg_sq (C := C) i₀
      have : (2 : C) = 0 := by linear_combination h0 - this
      exact two_ne_zero this
    · rw [sg_of_ne hjj] at h0
      -- `H - σ K = -2 σ_i`, `H + σ K = -2 σ_{i₀}`
      have h1 : (a * x₀ + b) - sg j₀ * (c * x₀ + d) = -2 * sg i := by
        linear_combination 2 * sg i * h0 - ((a * x₀ + b) - sg j₀ * (c * x₀ + d)) * hsi
      by_cases hii : i = i₀
      · subst hii
        have : sg j₀ * (c * x₀ + d) = 0 := by linear_combination (1 / 2 : C) * hx - (1 / 2 : C) * h1
        exact (mul_ne_zero (sg_ne_zero j₀) hK) this
      · have hs := sg_of_ne (C := C) hii
        have : a * x₀ + b = 0 := by
          linear_combination (1 / 2 : C) * hx + (1 / 2 : C) * h1 - hs
        exact hH this
  let e : Fin 2 × Fin 2 → ℕ := fun x => vord (αS x.1 x.2) (γS x.1 x.2) x₀
  let R : Fin 2 × Fin 2 → C[X] := fun x => cof (αS x.1 x.2) (γS x.1 x.2) x₀
  have hρ' : ∀ x : Fin 2 × Fin 2, (fun x : Fin 2 × Fin 2 => ρ x.1 x.2) x ^ 2 =
      aeval P.ξ ((X - Polynomial.C x₀) ^ e x * R x) := by
    intro x
    show ρ x.1 x.2 ^ 2 = _
    rw [hsq]
    congr 1
    exact aff_factor _ _ x₀
  have hR : ∀ x, (R x).eval x₀ ≠ 0 := fun x => cof_eval_ne (hSne x.1 x.2)
  have hρ0' : ∀ x : Fin 2 × Fin 2, (fun x : Fin 2 × Fin 2 => ρ x.1 x.2) x ≠ 0 :=
    fun x => hρ0 x.1 x.2
  have hsum : ∑ i, ∑ j, (ρ i j)⁻¹ = ∑ x : Fin 2 × Fin 2, (ρ x.1 x.2)⁻¹ :=
    (Fintype.sum_prod_type (fun x : Fin 2 × Fin 2 => (ρ x.1 x.2)⁻¹)).symm
  rw [hsum] at hthird
  have hY := pt.sum_integral hβ hB₀ (ρ := fun x : Fin 2 × Fin 2 => ρ x.1 x.2) U lam hthird
  refine pt.ext_pole_unique hβ hB₀ hρ' hρ0' hR hY (i₀, j₀) ?_ ?_
  · simp only [e, vord_eq_one hS0]; norm_num
  · intro x hxne
    simp only [e, vord_eq_one hS0, vord_eq_zero (hSn x.1 x.2 hxne)]
    norm_num

end

end DimTwoTangent
end Saari.EqualMass
