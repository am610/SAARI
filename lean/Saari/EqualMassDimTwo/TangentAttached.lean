import Saari.EqualMassDimTwo.TangentCombined

/-!
# Equal-Mass (`no_dim_two`): an attached nontrue triangle (Sections 4.16-4.17) (`0 sorry`)

`saari_equal_mass.tex` Sections 4.16-4.17 (`sec:d2-tangent-attached`) at the level of leading coefficients
in a flow box `P : FlowCoeff C F`. TeX notation: `p, q` large plus differences of `12, 13`
(`p + q` a nonzero constant, `p` nonconstant affine), `w` the constant large minus difference of
`14`, `A, B` divided small differences of `12, 13`, `Z` divided small plus component of `14`.

Proved here:

* `attached_force_ratio` (Section `sec:d2-tangent-attached`): vanishing leading internal plus force on body one,
  `p u³ + q v³ = 0`, with the small-difference consistency relation forces
  `(1+f)³ (1+f³) = f³` for `f = v/u`, hence `p/q = -f³` is constant. This is the terminal step of
  the sub-cases `δ < 0`, `δ = 0 ∧ s = 3t`, `δ > 0 ∧ δ + s = 3t` of the smaller attached order.

`attached_pattern_excluded` has exactly the shape of the hypothesis `hC` of
`no_complementary_pole`. It takes the series-level reduction `hred` and, as explicit named
hypotheses, the exclusions NOT proved in this file: `AttachedAffineTriangle` (Section `sec:d2-tangent-attached`),
`AttachedEqualGeneric` (Section `sec:d2-tangent-attached`), `AttachedCritical` (Section 4.17), and a caller-chosen
proposition `Other` for the remaining order patterns (Section `sec:d2-tangent-attached`: the critical star system
of Sections 4.9-4.10; Section `sec:d2-tangent-attached`: exactly one maximal triangle edge).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section Attached

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- **Section `sec:d2-tangent-attached`.** `u, v` are the leading signed divided reciprocals of `12, 13` (and
`-u-v` that of `23`), `f = v/u`. Vanishing of the leading internal plus force on body one and
consistency of the oriented divided small differences force `(1+f)³(1+f³) = f³`; so `f`, and
with it `p/q = -f³`, is constant, contradicting the varying shape. -/
theorem attached_force_ratio (P : FlowCoeff C F) {p q u v : F} (hq : q ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hqp : q - p ≠ 0) (huv : u + v ≠ 0)
    (hforce : p * u ^ 3 + q * v ^ 3 = 0)
    (hcons : 1 / (q * (v / u) ^ 2) - 1 / p = 1 / ((q - p) * (1 + v / u) ^ 2))
    (hvar : P.d (p / q) ≠ 0) : False := by
  obtain ⟨f, hf⟩ : ∃ f : F, f = v / u := ⟨_, rfl⟩
  rw [← hf] at hcons
  have hf0 : f ≠ 0 := by rw [hf]; exact div_ne_zero hv hu
  have h1f : 1 + f ≠ 0 := by
    have : 1 + f = (u + v) / u := by rw [hf]; field_simp
    rw [this]; exact div_ne_zero huv hu
  have hpf : p = -(q * f ^ 3) := by
    rw [hf]; field_simp; linear_combination hforce
  have hq1 : q - p = q * (1 + f ^ 3) := by rw [hpf]; ring
  have h3 : 1 + f ^ 3 ≠ 0 := by
    intro h; rw [h, mul_zero] at hq1; exact hqp hq1
  have hp0 : p ≠ 0 := by
    rw [hpf]; exact neg_ne_zero.mpr (mul_ne_zero hq (pow_ne_zero 3 hf0))
  have key : (1 + f) ^ 3 * (1 + f ^ 3) = f ^ 3 := by
    have e1 : (1 + f) ^ 3 * (1 + f ^ 3) =
        q * f ^ 3 * (1 + f ^ 3) * (1 + f) ^ 2 * (1 / (q * f ^ 2) - 1 / p) := by
      have hpinv : 1 / p = -(1 / (q * f ^ 3)) := by rw [hpf]; field_simp
      rw [hpinv]; field_simp; ring
    have e2 : q * f ^ 3 * (1 + f ^ 3) * (1 + f) ^ 2 * (1 / ((q - p) * (1 + f) ^ 2)) = f ^ 3 := by
      rw [hq1]; field_simp
    rw [e1, hcons, e2]
  have hfd : P.d f = 0 := by
    by_contra hne
    apply P.transcendental_of_d_ne_zero hne
    refine ⟨(1 + X) ^ 3 * (1 + X ^ 3) - X ^ 3, ?_, ?_⟩
    · intro h0
      have := congrArg (eval 0) h0
      simp at this
    · simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X]
      rw [key, sub_self]
  apply hvar
  have : p / q = -(f ^ 3) := by rw [hpf]; field_simp
  rw [this, map_neg, P.d.leibniz_pow, hfd]; simp

/-- The terminal case excluded in this file (Section `sec:d2-tangent-attached`), in leading-coefficient form. -/
def AttachedCase (P : FlowCoeff C F) : Prop :=
  ∃ p q u v : F, q ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ q - p ≠ 0 ∧ u + v ≠ 0 ∧
    p * u ^ 3 + q * v ^ 3 = 0 ∧
    1 / (q * (v / u) ^ 2) - 1 / p = 1 / ((q - p) * (1 + v / u) ^ 2) ∧ P.d (p / q) ≠ 0

theorem attachedCase_false (P : FlowCoeff C F) (H : AttachedCase P) : False := by
  obtain ⟨p, q, u, v, hq, hu, hv, hqp, huv, hforce, hcons, hvar⟩ := H
  exact attached_force_ratio P hq hu hv hqp huv hforce hcons hvar

/-- Terminal case kept as a named hypothesis in this file (Section `sec:d2-tangent-attached`): smaller attached order, `δ > 0`, `δ + s > 3t`. The two
leading divided triangle columns are affine: `p`, `q = p₀ - p` and `A`, `B`; the three triangle
squares `pA`, `qB`, `(q-p)(B-A)` have signed roots with zero reciprocal sum. -/
def AttachedAffineTriangle (P : FlowCoeff C F) : Prop :=
  ∃ (p q A B β₁₂ β₁₃ β₂₃ : F) (p₀ : C), p₀ ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
    q = algebraMap C F p₀ - p ∧ P.d (P.d A) = 0 ∧ P.d (P.d B) = 0 ∧
    β₁₂ ^ 2 = p * A ∧ β₁₃ ^ 2 = q * B ∧ β₂₃ ^ 2 = (q - p) * (B - A) ∧
    β₁₂ ≠ 0 ∧ β₁₃ ≠ 0 ∧ β₂₃ ≠ 0 ∧ β₁₂⁻¹ + β₁₃⁻¹ + β₂₃⁻¹ = 0

/-- Terminal case kept as a named hypothesis in this file (Section `sec:d2-tangent-attached`): all four orders equal, `δ > 2s`. `A, B, Z` affine,
`w` constant, four-term reciprocal cancellation of the divided squares
`pA`, `qB`, `(q-p)(B-A)`, `wZ`. -/
def AttachedEqualGeneric (P : FlowCoeff C F) : Prop :=
  ∃ (p q A B Z β₁₂ β₁₃ β₂₃ β₁₄ : F) (p₀ w : C), p₀ ≠ 0 ∧ w ≠ 0 ∧ P.d p ≠ 0 ∧
    P.d (P.d p) = 0 ∧ q = algebraMap C F p₀ - p ∧
    P.d (P.d A) = 0 ∧ P.d (P.d B) = 0 ∧ P.d (P.d Z) = 0 ∧
    β₁₂ ^ 2 = p * A ∧ β₁₃ ^ 2 = q * B ∧ β₂₃ ^ 2 = (q - p) * (B - A) ∧
    β₁₄ ^ 2 = algebraMap C F w * Z ∧
    β₁₂ ≠ 0 ∧ β₁₃ ≠ 0 ∧ β₂₃ ≠ 0 ∧ β₁₄ ≠ 0 ∧ β₁₂⁻¹ + β₁₃⁻¹ + β₂₃⁻¹ + β₁₄⁻¹ = 0

/-- Terminal case kept as a named hypothesis in this file (Section 4.17, `sec:d2-critical-attached`): the critical attached triangle, all four
orders `s` and `δ = 2s`. The last two clauses are the algebraicity of Section `sec:d2-critical-attached`. -/
def AttachedCritical (P : FlowCoeff C F) : Prop :=
  ∃ (p q A B Z β₁₂ β₁₃ β₂₃ β₁₄ : F) (p₀ w : C), p₀ ≠ 0 ∧ w ≠ 0 ∧ P.d p ≠ 0 ∧
    P.d (P.d p) = 0 ∧ q = algebraMap C F p₀ - p ∧
    P.d (P.d A) = -(algebraMap C F w * β₁₄⁻¹ ^ 3) ∧
    P.d (P.d B) = -(algebraMap C F w * β₁₄⁻¹ ^ 3) ∧
    P.d (P.d Z) = -(p * β₁₂⁻¹ ^ 3) - q * β₁₃⁻¹ ^ 3 ∧
    β₁₂ ^ 2 = p * A ∧ β₁₃ ^ 2 = q * B ∧ β₂₃ ^ 2 = (q - p) * (B - A) ∧
    β₁₄ ^ 2 = algebraMap C F w * Z ∧
    β₁₂ ≠ 0 ∧ β₁₃ ≠ 0 ∧ β₂₃ ≠ 0 ∧ β₁₄ ≠ 0 ∧ β₁₂⁻¹ + β₁₃⁻¹ + β₂₃⁻¹ + β₁₄⁻¹ = 0 ∧
    IsAlgebraic (IntermediateField.adjoin C {p}) (A / (B - A)) ∧
    IsAlgebraic (IntermediateField.adjoin C {p}) (B / (B - A))

/-- **Sections 4.16-4.17: an attached nontrue triangle is not tangential** — exactly the
hypothesis `hC` of `no_complementary_pole` (take `mP = eqMask P`, `mM = eqMask M`). `hred` is the
series-level reduction of Section 4.16 to leading-coefficient cases. The cases not excluded in
this file enter as named hypotheses; `Other` collects the order patterns that have no
leading-coefficient statement here (Section `sec:d2-tangent-attached`). -/
theorem attached_pattern_excluded (P : FlowCoeff C F) (mP mM : Fin 6 → Bool) (Other : Prop)
    (hred : PatternC mP mM → AttachedCase P ∨ AttachedAffineTriangle P ∨
      AttachedEqualGeneric P ∨ AttachedCritical P ∨ Other)
    (haff : AttachedAffineTriangle P → False) (hgen : AttachedEqualGeneric P → False)
    (hcrit : AttachedCritical P → False) (hother : Other → False) :
    PatternC mP mM → False := by
  intro hC
  rcases hred hC with h | h | h | h | h
  · exact attachedCase_false P h
  · exact haff h
  · exact hgen h
  · exact hcrit h
  · exact hother h

end Attached

end DimTwoTangent
end Saari.EqualMass
