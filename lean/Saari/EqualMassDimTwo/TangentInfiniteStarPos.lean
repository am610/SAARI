import Saari.EqualMassDimTwo.TangentInfiniteStar
import Saari.EqualMassDimTwo.TanPoly

/-!
# Equal-Mass (`no_dim_two`): the star of three maximal poles, `δ > 0` (`0 sorry`)

`saari_equal_mass.tex` Section 4.9, `sec:d2-tangent-star`.  The three oriented leading plus differences
`p₀, p₁, p₂` and minus differences `m₀, m₁, m₂` of the divided internal triangle are affine in `ξ`
with zero cyclic sums, the signed lengths satisfy `bₖ² = pₖ mₖ ≠ 0` and `∑ 1/bₖ = 0`.
`star_delta_pos`: the plus ratios `p₁/p₀`, `p₂/p₀` are constant.

Proof (square classes via root-multiplicity parity): `∑ 1/bₖ = 0` gives the polynomial identity
`B₁ B₂ D² = (2 B₁ B₂ B₃)²`, `D = B₁B₂ - B₂B₃ - B₁B₃`, so the root multiplicities of `B₁, B₂` have
the same parity at every point.  If the plus differences were pairwise nonproportional, parity at
their roots forces `mₖ = cₖ pₖ`, so `bₖ = κₖ pₖ` with constants `κₖ`, and the reciprocal relation
evaluated at a root of one `pₖ` is contradictory.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

/-- exactly one of `α a + γ`, `μ a + ν` vanishes: odd root multiplicity of the product. -/
def oddAt (α γ μ ν a : C) : Prop :=
  (α * a + γ = 0 ∧ μ * a + ν ≠ 0) ∨ (α * a + γ ≠ 0 ∧ μ * a + ν = 0)

omit [CharZero C] in
lemma rootMultiplicity_aff {α γ : C} (h : aff α γ ≠ 0) (a : C) :
    (aff α γ).rootMultiplicity a = vord α γ a := by
  by_cases hr : α * a + γ = 0
  · have hα : α ≠ 0 := by
      rintro rfl
      apply h
      have hγ : γ = 0 := by simpa using hr
      rw [hγ]; exact aff_zero_zero
    rw [vord_eq_one hr, aff_eq_mul_of_root hr,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) (C_ne_zero.mpr hα)),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_C]
  · rw [vord_eq_zero hr]
    exact rootMultiplicity_eq_zero (by rw [IsRoot, eval_aff]; exact hr)

omit [CharZero C] in
lemma odd_iff_of_even {α γ μ ν α' γ' μ' ν' a : C}
    (h : Even (vord α γ a + vord μ ν a + (vord α' γ' a + vord μ' ν' a))) :
    oddAt α γ μ ν a ↔ oddAt α' γ' μ' ν' a := by
  have h' := Nat.even_iff.mp h
  unfold vord at h'
  unfold oddAt
  split_ifs at h' <;> first | omega | tauto

omit [CharZero C] in
private lemma poly_ne_zero_of_sq (P : FlowCoeff C F) {b : F} {B : C[X]}
    (h : b ^ 2 = aeval P.ξ B) (hb : b ≠ 0) : B ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact hb (pow_eq_zero_iff two_ne_zero |>.mp h)

/-- **Square class of a vanishing reciprocal sum, polynomial form**: equal parities of the root
multiplicities. -/
theorem parity_of_recip (P : FlowCoeff C F) {b1 b2 b3 : F} {B1 B2 B3 : C[X]}
    (h1 : b1 ^ 2 = aeval P.ξ B1) (h2 : b2 ^ 2 = aeval P.ξ B2) (h3 : b3 ^ 2 = aeval P.ξ B3)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0) (hsum : b1⁻¹ + b2⁻¹ + b3⁻¹ = 0) (a : C) :
    Even (B1.rootMultiplicity a + B2.rootMultiplicity a) := by
  have hinj := P.aeval_xi_injective
  have hB1 := poly_ne_zero_of_sq P h1 hb1
  have hB2 := poly_ne_zero_of_sq P h2 hb2
  have hB3 := poly_ne_zero_of_sq P h3 hb3
  have i1 : b1 * b1⁻¹ = 1 := mul_inv_cancel₀ hb1
  have i2 : b2 * b2⁻¹ = 1 := mul_inv_cancel₀ hb2
  have i3 : b3 * b3⁻¹ = 1 := mul_inv_cancel₀ hb3
  have e : b2 * b3 + b1 * b3 + b1 * b2 = 0 := by
    linear_combination (b1 * b2 * b3) * hsum - b2 * b3 * i1 - b1 * b3 * i2 - b1 * b2 * i3
  obtain ⟨Dn, hDn⟩ : ∃ Dn : C[X], Dn = B1 * B2 - B2 * B3 - B1 * B3 := ⟨_, rfl⟩
  have hpoly : B1 * (B2 * Dn ^ 2) = (2 * (B1 * B2 * B3)) ^ 2 := by
    apply hinj
    simp only [hDn, map_mul, map_pow, map_sub, map_ofNat, ← h1, ← h2, ← h3]
    linear_combination (b1 * b2 * (b1 ^ 2 * b2 ^ 2 - b2 ^ 2 * b3 ^ 2 - b1 ^ 2 * b3 ^ 2)
      + 2 * (b1 ^ 2 * b2 ^ 2 * b3 ^ 2)) * (b1 * b2 * (b1 * b2 - b3 * b1 - b3 * b2)) * e
  have h2P : (2 : C[X]) ≠ 0 := by
    rw [← map_ofNat (Polynomial.C (R := C)) 2]
    exact C_ne_zero.mpr two_ne_zero
  have hS : (2 * (B1 * B2 * B3) : C[X]) ≠ 0 :=
    mul_ne_zero h2P (mul_ne_zero (mul_ne_zero hB1 hB2) hB3)
  have hDn0 : Dn ≠ 0 := by
    intro h
    have h0 : (2 * (B1 * B2 * B3)) ^ 2 = 0 := by rw [← hpoly, h]; ring
    exact hS (pow_eq_zero_iff two_ne_zero |>.mp h0)
  have hQ : B2 * Dn ^ 2 ≠ 0 := mul_ne_zero hB2 (pow_ne_zero 2 hDn0)
  have ev := DimTwoTan.even_add_rootMultiplicity_of_mul_eq_sq hB1 hQ hpoly a
  rw [rootMultiplicity_mul hQ, DimTwoTan.rootMultiplicity_pow_eq hDn0] at ev
  obtain ⟨r, hr⟩ := ev
  exact ⟨r - Dn.rootMultiplicity a, by omega⟩

private lemma par_aff (P : FlowCoeff C F) {b1 b2 b3 : F} {α₁ γ₁ μ₁ ν₁ α₂ γ₂ μ₂ ν₂ : C}
    {B3 : C[X]}
    (h1 : b1 ^ 2 = aeval P.ξ (aff α₁ γ₁ * aff μ₁ ν₁))
    (h2 : b2 ^ 2 = aeval P.ξ (aff α₂ γ₂ * aff μ₂ ν₂)) (h3 : b3 ^ 2 = aeval P.ξ B3)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0) (hsum : b1⁻¹ + b2⁻¹ + b3⁻¹ = 0) (a : C) :
    oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₂ γ₂ μ₂ ν₂ a := by
  have hB1 := poly_ne_zero_of_sq P h1 hb1
  have hB2 := poly_ne_zero_of_sq P h2 hb2
  have ev := parity_of_recip P h1 h2 h3 hb1 hb2 hb3 hsum a
  rw [rootMultiplicity_mul hB1, rootMultiplicity_mul hB2,
    rootMultiplicity_aff (left_ne_zero_of_mul hB1), rootMultiplicity_aff (right_ne_zero_of_mul hB1),
    rootMultiplicity_aff (left_ne_zero_of_mul hB2),
    rootMultiplicity_aff (right_ne_zero_of_mul hB2)] at ev
  exact odd_iff_of_even ev

omit [CharZero C] in
private lemma star_pos_core1 {α₁ γ₁ μ₁ ν₁ α₂ γ₂ μ₂ ν₂ α₃ γ₃ μ₃ ν₃ : C}
    (hα : α₁ ≠ 0) (hΔ2 : α₁ * γ₂ - α₂ * γ₁ ≠ 0) (hΔ3 : α₁ * γ₃ - α₃ * γ₁ ≠ 0)
    (hμs : μ₁ + μ₂ + μ₃ = 0) (hνs : ν₁ + ν₂ + ν₃ = 0) (hN : ¬(μ₁ = 0 ∧ ν₁ = 0))
    (par2 : ∀ a, oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₂ γ₂ μ₂ ν₂ a)
    (par3 : ∀ a, oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₃ γ₃ μ₃ ν₃ a) :
    μ₁ ≠ 0 ∧ μ₁ * γ₁ = ν₁ * α₁ := by
  obtain ⟨a, hz⟩ : ∃ a, α₁ * a + γ₁ = 0 := ⟨-γ₁ / α₁, by field_simp; ring⟩
  have hf2 : α₂ * a + γ₂ ≠ 0 := by
    intro h; apply hΔ2; linear_combination α₁ * h - α₂ * hz
  have hf3 : α₃ * a + γ₃ ≠ 0 := by
    intro h; apply hΔ3; linear_combination α₁ * h - α₃ * hz
  have hw : μ₁ * a + ν₁ = 0 := by
    by_contra hw
    have o1 : oddAt α₁ γ₁ μ₁ ν₁ a := Or.inl ⟨hz, hw⟩
    rcases (par2 a).mp o1 with ⟨h, -⟩ | ⟨-, h2⟩
    · exact hf2 h
    rcases (par3 a).mp o1 with ⟨h, -⟩ | ⟨-, h3⟩
    · exact hf3 h
    exact hw (by linear_combination a * hμs + hνs - h2 - h3)
  refine ⟨?_, by linear_combination μ₁ * hz - α₁ * hw⟩
  intro h
  exact hN ⟨h, by rw [h] at hw; linear_combination hw⟩

omit [CharZero C] in
private lemma star_pos_core2 {α₁ γ₁ μ₁ ν₁ α₂ γ₂ μ₂ ν₂ : C}
    (hα : α₁ = 0) (hγ : γ₁ ≠ 0) (hα2 : α₂ ≠ 0) (hμ2 : μ₂ ≠ 0) (h2 : μ₂ * γ₂ = ν₂ * α₂)
    (par2 : ∀ a, oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₂ γ₂ μ₂ ν₂ a) : μ₁ = 0 := by
  by_contra hμ
  obtain ⟨a, hw⟩ : ∃ a, μ₁ * a + ν₁ = 0 := ⟨-ν₁ / μ₁, by field_simp; ring⟩
  have o1 : oddAt α₁ γ₁ μ₁ ν₁ a := Or.inr ⟨by rw [hα, zero_mul, zero_add]; exact hγ, hw⟩
  rcases (par2 a).mp o1 with ⟨hf, hg⟩ | ⟨hf, hg⟩
  · have h0 : α₂ * (μ₂ * a + ν₂) = 0 := by linear_combination μ₂ * hf - h2
    exact hg ((mul_eq_zero.mp h0).resolve_left hα2)
  · have h0 : μ₂ * (α₂ * a + γ₂) = 0 := by linear_combination α₂ * hg + h2
    exact hf ((mul_eq_zero.mp h0).resolve_left hμ2)

omit [CharZero C] in
private lemma star_pos_const {α₁ γ₁ μ₁ ν₁ α₂ γ₂ μ₂ ν₂ α₃ γ₃ μ₃ ν₃ : C}
    (hΔ12 : α₁ * γ₂ - α₂ * γ₁ ≠ 0) (hΔ13 : α₁ * γ₃ - α₃ * γ₁ ≠ 0)
    (hΔ23 : α₂ * γ₃ - α₃ * γ₂ ≠ 0)
    (hμs : μ₁ + μ₂ + μ₃ = 0) (hνs : ν₁ + ν₂ + ν₃ = 0)
    (hN1 : ¬(μ₁ = 0 ∧ ν₁ = 0)) (hN2 : ¬(μ₂ = 0 ∧ ν₂ = 0))
    (par12 : ∀ a, oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₂ γ₂ μ₂ ν₂ a)
    (par13 : ∀ a, oddAt α₁ γ₁ μ₁ ν₁ a ↔ oddAt α₃ γ₃ μ₃ ν₃ a)
    (par23 : ∀ a, oddAt α₂ γ₂ μ₂ ν₂ a ↔ oddAt α₃ γ₃ μ₃ ν₃ a) :
    ∃ c : C, μ₁ = c * α₁ ∧ ν₁ = c * γ₁ := by
  by_cases hα : α₁ = 0
  · have hα2 : α₂ ≠ 0 := by intro h; apply hΔ12; rw [hα, h]; ring
    have hγ1 : γ₁ ≠ 0 := by intro h; apply hΔ12; rw [hα, h]; ring
    obtain ⟨hμ2, h2⟩ := star_pos_core1 hα2
      (fun h => hΔ12 (by linear_combination -h)) hΔ23
      (by linear_combination hμs) (by linear_combination hνs) hN2
      (fun a => (par12 a).symm) par23
    have hμ1 := star_pos_core2 hα hγ1 hα2 hμ2 h2 par12
    exact ⟨ν₁ / γ₁, by rw [hμ1, hα, mul_zero], by rw [div_mul_eq_mul_div, eq_div_iff hγ1]⟩
  · obtain ⟨-, h1⟩ := star_pos_core1 hα hΔ12 hΔ13 hμs hνs hN1 par12 par13
    exact ⟨μ₁ / α₁, by rw [div_mul_eq_mul_div, eq_div_iff hα],
      by rw [div_mul_eq_mul_div, eq_div_iff hα]; linear_combination -h1⟩

omit [CharZero C] in
private lemma star_pos_eval {κ₁ κ₂ κ₃ α₁ γ₁ α₂ γ₂ α₃ γ₃ : C} (hα : α₁ ≠ 0)
    (hΔ2 : α₁ * γ₂ - α₂ * γ₁ ≠ 0) (hΔ3 : α₁ * γ₃ - α₃ * γ₁ ≠ 0) (hκ2 : κ₂ ≠ 0) (hκ3 : κ₃ ≠ 0)
    (hrel : ∀ x, κ₂ * κ₃ * ((α₂ * x + γ₂) * (α₃ * x + γ₃))
      + (α₁ * x + γ₁) * (κ₁ * κ₃ * (α₃ * x + γ₃) + κ₁ * κ₂ * (α₂ * x + γ₂)) = 0) : False := by
  obtain ⟨a, hz⟩ : ∃ a, α₁ * a + γ₁ = 0 := ⟨-γ₁ / α₁, by field_simp; ring⟩
  have hf2 : α₂ * a + γ₂ ≠ 0 := by
    intro h; apply hΔ2; linear_combination α₁ * h - α₂ * hz
  have hf3 : α₃ * a + γ₃ ≠ 0 := by
    intro h; apply hΔ3; linear_combination α₁ * h - α₃ * hz
  have h := hrel a
  rw [hz, zero_mul, add_zero] at h
  exact mul_ne_zero (mul_ne_zero hκ2 hκ3) (mul_ne_zero hf2 hf3) h

/-- an element with constant square is constant. -/
lemma d_eq_zero_of_sq_const (D : Derivation C F F) {x : F} {c : C}
    (h : x * x = algebraMap C F c) (hx : x ≠ 0) : D x = 0 := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have e := congrArg D h
  rw [D.leibniz, D.map_algebraMap, smul_eq_mul] at e
  have e' : 2 * x * D x = 0 := by linear_combination e
  exact (mul_eq_zero.mp e').resolve_left (mul_ne_zero h2 hx)

private lemma lift_const (P : FlowCoeff C F) {p m b : F} {α γ μ ν c : C}
    (hp : p = aeval P.ξ (aff α γ)) (hm : m = aeval P.ξ (aff μ ν)) (hμ : μ = c * α)
    (hν : ν = c * γ) (hb : b ^ 2 = p * m) (hb0 : b ≠ 0) :
    ∃ κ : C, κ ≠ 0 ∧ b = algebraMap C F κ * p := by
  have hpm : p * m ≠ 0 := by rw [← hb]; exact pow_ne_zero 2 hb0
  have hp0 := left_ne_zero_of_mul hpm
  have hm' : m = algebraMap C F c * p := by
    rw [hm, hp, aeval_aff, aeval_aff, hμ, hν, map_mul, map_mul]; ring
  have hx : (b / p) * (b / p) = algebraMap C F c := by
    rw [div_mul_div_comm, ← pow_two, hb, hm', div_eq_iff (mul_ne_zero hp0 hp0)]; ring
  obtain ⟨κ, hκ⟩ := P.const _ (d_eq_zero_of_sq_const P.d hx (div_ne_zero hb0 hp0))
  refine ⟨κ, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hκ
    exact div_ne_zero hb0 hp0 hκ.symm
  · rw [hκ]; field_simp

/-- **Section 4.9, `δ > 0`** (Section `sec:d2-tangent-star`). Affine leading centered columns, `bₖ² = pₖ mₖ ≠ 0`
and `∑ 1/bₖ = 0` fix the centered plus ratios. -/
theorem star_delta_pos (P : FlowCoeff C F) {p₀ p₁ p₂ m₀ m₁ m₂ b₀ b₁ b₂ : F}
    (hp₀ : P.d (P.d p₀) = 0) (hp₁ : P.d (P.d p₁) = 0) (hp₂ : P.d (P.d p₂) = 0)
    (hm₀ : P.d (P.d m₀) = 0) (hm₁ : P.d (P.d m₁) = 0) (hm₂ : P.d (P.d m₂) = 0)
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hs₀ : b₀ ^ 2 = p₀ * m₀) (hs₁ : b₁ ^ 2 = p₁ * m₁) (hs₂ : b₂ ^ 2 = p₂ * m₂)
    (hps : p₀ + p₁ + p₂ = 0) (hms : m₀ + m₁ + m₂ = 0)
    (hpot : b₀⁻¹ + b₁⁻¹ + b₂⁻¹ = 0) : P.d (p₁ / p₀) = 0 ∧ P.d (p₂ / p₀) = 0 := by
  obtain ⟨α₀, γ₀, e₀⟩ := P.affine_of_dd_eq_zero hp₀
  change p₀ = aeval P.ξ (aff α₀ γ₀) at e₀
  obtain ⟨α₁, γ₁, e₁⟩ := P.affine_of_dd_eq_zero hp₁
  change p₁ = aeval P.ξ (aff α₁ γ₁) at e₁
  obtain ⟨α₂, γ₂, e₂⟩ := P.affine_of_dd_eq_zero hp₂
  change p₂ = aeval P.ξ (aff α₂ γ₂) at e₂
  obtain ⟨μ₀, ν₀, f₀⟩ := P.affine_of_dd_eq_zero hm₀
  change m₀ = aeval P.ξ (aff μ₀ ν₀) at f₀
  obtain ⟨μ₁, ν₁, f₁⟩ := P.affine_of_dd_eq_zero hm₁
  change m₁ = aeval P.ξ (aff μ₁ ν₁) at f₁
  obtain ⟨μ₂, ν₂, f₂⟩ := P.affine_of_dd_eq_zero hm₂
  change m₂ = aeval P.ξ (aff μ₂ ν₂) at f₂
  have hinj := P.aeval_xi_injective
  have sums : ∀ (a0 c0 a1 c1 a2 c2 : C),
      aeval P.ξ (aff a0 c0) + aeval P.ξ (aff a1 c1) + aeval P.ξ (aff a2 c2) = 0 →
      a0 + a1 + a2 = 0 ∧ c0 + c1 + c2 = 0 := by
    intro a0 c0 a1 c1 a2 c2 h
    have hpoly : aff a0 c0 + aff a1 c1 + aff a2 c2 = 0 :=
      hinj (by rw [map_add, map_add, h, map_zero])
    have h0 := congrArg (eval 0) hpoly
    have h1 := congrArg (eval 1) hpoly
    simp only [eval_add, eval_aff, eval_zero, mul_zero, zero_add, mul_one] at h0 h1
    exact ⟨by linear_combination h1 - h0, h0⟩
  obtain ⟨hαs, hγs⟩ := sums α₀ γ₀ α₁ γ₁ α₂ γ₂ (by rw [← e₀, ← e₁, ← e₂]; exact hps)
  obtain ⟨hμs, hνs⟩ := sums μ₀ ν₀ μ₁ ν₁ μ₂ ν₂ (by rw [← f₀, ← f₁, ← f₂]; exact hms)
  have hpm0 : p₀ * m₀ ≠ 0 := by rw [← hs₀]; exact pow_ne_zero 2 hb₀
  have hpm1 : p₁ * m₁ ≠ 0 := by rw [← hs₁]; exact pow_ne_zero 2 hb₁
  have hpm2 : p₂ * m₂ ≠ 0 := by rw [← hs₂]; exact pow_ne_zero 2 hb₂
  have hp0ne : p₀ ≠ 0 := left_ne_zero_of_mul hpm0
  have hΔ : α₀ * γ₁ - α₁ * γ₀ = 0 := by
    by_contra hΔ
    have hΔ02 : α₀ * γ₂ - α₂ * γ₀ ≠ 0 := by
      intro h; apply hΔ; linear_combination -h - γ₀ * hαs + α₀ * hγs
    have hΔ12 : α₁ * γ₂ - α₂ * γ₁ ≠ 0 := by
      intro h; apply hΔ; linear_combination h - α₁ * hγs + γ₁ * hαs
    have neg : ∀ {x y z w : C}, x * y - z * w ≠ 0 → z * w - x * y ≠ 0 :=
      fun h h' => h (by linear_combination -h')
    have hN : ∀ {μ ν : C} {m : F}, m = aeval P.ξ (aff μ ν) → m ≠ 0 → ¬(μ = 0 ∧ ν = 0) := by
      rintro μ ν m h hm ⟨rfl, rfl⟩
      exact hm (by rw [h, aff_zero_zero, map_zero])
    have hN0 := hN f₀ (right_ne_zero_of_mul hpm0)
    have hN1 := hN f₁ (right_ne_zero_of_mul hpm1)
    have hN2 := hN f₂ (right_ne_zero_of_mul hpm2)
    have q₀ : b₀ ^ 2 = aeval P.ξ (aff α₀ γ₀ * aff μ₀ ν₀) := by
      rw [map_mul, ← e₀, ← f₀]; exact hs₀
    have q₁ : b₁ ^ 2 = aeval P.ξ (aff α₁ γ₁ * aff μ₁ ν₁) := by
      rw [map_mul, ← e₁, ← f₁]; exact hs₁
    have q₂ : b₂ ^ 2 = aeval P.ξ (aff α₂ γ₂ * aff μ₂ ν₂) := by
      rw [map_mul, ← e₂, ← f₂]; exact hs₂
    have par01 := fun a => par_aff P q₀ q₁ q₂ hb₀ hb₁ hb₂ hpot a
    have par02 := fun a => par_aff P q₀ q₂ q₁ hb₀ hb₂ hb₁ (by linear_combination hpot) a
    have par12 := fun a => par_aff P q₁ q₂ q₀ hb₁ hb₂ hb₀ (by linear_combination hpot) a
    obtain ⟨c₀, hc₀μ, hc₀ν⟩ := star_pos_const hΔ hΔ02 hΔ12 hμs hνs hN0 hN1 par01 par02 par12
    obtain ⟨c₁, hc₁μ, hc₁ν⟩ := star_pos_const (neg hΔ) hΔ12 hΔ02
      (by linear_combination hμs) (by linear_combination hνs) hN1 hN0
      (fun a => (par01 a).symm) par12 par02
    obtain ⟨c₂, hc₂μ, hc₂ν⟩ := star_pos_const (neg hΔ02) (neg hΔ12) hΔ
      (by linear_combination hμs) (by linear_combination hνs) hN2 hN0
      (fun a => (par02 a).symm) (fun a => (par12 a).symm) par01
    obtain ⟨κ₀, hκ₀, hb₀'⟩ := lift_const P e₀ f₀ hc₀μ hc₀ν hs₀ hb₀
    obtain ⟨κ₁, hκ₁, hb₁'⟩ := lift_const P e₁ f₁ hc₁μ hc₁ν hs₁ hb₁
    obtain ⟨κ₂, hκ₂, hb₂'⟩ := lift_const P e₂ f₂ hc₂μ hc₂ν hs₂ hb₂
    have i0 : b₀ * b₀⁻¹ = 1 := mul_inv_cancel₀ hb₀
    have i1 : b₁ * b₁⁻¹ = 1 := mul_inv_cancel₀ hb₁
    have i2 : b₂ * b₂⁻¹ = 1 := mul_inv_cancel₀ hb₂
    have e : b₁ * b₂ + b₀ * b₂ + b₀ * b₁ = 0 := by
      linear_combination (b₀ * b₁ * b₂) * hpot - b₁ * b₂ * i0 - b₀ * b₂ * i1 - b₀ * b₁ * i2
    have hQ : Polynomial.C (κ₁ * κ₂) * (aff α₁ γ₁ * aff α₂ γ₂)
        + Polynomial.C (κ₀ * κ₂) * (aff α₀ γ₀ * aff α₂ γ₂)
        + Polynomial.C (κ₀ * κ₁) * (aff α₀ γ₀ * aff α₁ γ₁) = 0 := by
      apply hinj
      simp only [map_add, map_mul, aeval_C, map_zero, ← e₀, ← e₁, ← e₂]
      rw [hb₀', hb₁', hb₂'] at e
      linear_combination e
    have hrel : ∀ x : C, κ₁ * κ₂ * ((α₁ * x + γ₁) * (α₂ * x + γ₂))
        + κ₀ * κ₂ * ((α₀ * x + γ₀) * (α₂ * x + γ₂))
        + κ₀ * κ₁ * ((α₀ * x + γ₀) * (α₁ * x + γ₁)) = 0 := by
      intro x
      have h := congrArg (eval x) hQ
      simp only [eval_add, eval_mul, eval_C, eval_aff, eval_zero] at h
      exact h
    by_cases hα0 : α₀ = 0
    · have hα1 : α₁ ≠ 0 := by intro h; apply hΔ; rw [hα0, h]; ring
      exact star_pos_eval (κ₁ := κ₁) (κ₂ := κ₀) (κ₃ := κ₂) hα1 (neg hΔ) hΔ12 hκ₀ hκ₂
        (fun x => by linear_combination hrel x)
    · exact star_pos_eval (κ₁ := κ₀) (κ₂ := κ₁) (κ₃ := κ₂) hα0 hΔ hΔ02 hκ₁ hκ₂
        (fun x => by linear_combination hrel x)
  have ratio : ∀ {q : F} {α γ : C}, q = aeval P.ξ (aff α γ) → α₀ * γ - α * γ₀ = 0 →
      P.d (q / p₀) = 0 := by
    intro q α γ hq hd
    by_cases hα0 : α₀ = 0
    · have hγ0 : γ₀ ≠ 0 := by
        intro h; apply hp0ne; rw [e₀, hα0, h, aff_zero_zero, map_zero]
      have hα' : α = 0 := by
        rw [hα0] at hd
        have h0 : α * γ₀ = 0 := by linear_combination -hd
        exact (mul_eq_zero.mp h0).resolve_right hγ0
      have dq : P.d q = 0 := by rw [hq, hα', aeval_aff]; simp
      have dp : P.d p₀ = 0 := by rw [e₀, hα0, aeval_aff]; simp
      exact d_div_eq_zero P.d dq dp
    · obtain ⟨c, hc⟩ : ∃ c : C, c = α / α₀ := ⟨_, rfl⟩
      have hα' : α = c * α₀ := by rw [hc, div_mul_eq_mul_div, eq_div_iff hα0]
      have hγ : γ = c * γ₀ := by
        rw [hc, div_mul_eq_mul_div, eq_div_iff hα0]; linear_combination hd
      have hqc : q / p₀ = algebraMap C F c := by
        rw [div_eq_iff hp0ne, hq, e₀, aeval_aff, aeval_aff, hα', hγ, map_mul, map_mul]; ring
      rw [hqc]; exact P.d_algebraMap _
  exact ⟨ratio e₁ hΔ, ratio e₂ (by linear_combination -hΔ - γ₀ * hαs + α₀ * hγs)⟩

end DimTwoTangent
end Saari.EqualMass
