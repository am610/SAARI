import Saari.EqualMassDimTwo.TangentTriangle
import Saari.EqualMassDimTwo.TanPoly

/-!
# Equal-Mass (`no_dim_two`): a triangle with one true coincidence is not tangential (`0 sorry`)

`saari_equal_mass.tex` Section 4.13 (`sec:d2-tangent-true-triangle`), at the level of the leading flow-box
coefficients (same style as `Saari.EqualMassDimTwo.TangentDisjoint` and `Saari.EqualMassDimTwo.TangentTriangle`).

Notation of the TeX: `12` is the true pair, the relative separations from body one are
`(z^a A, z^{2t} B)` and `(h, z^{2s} C)`, `δ = 2m - 3s`, `j = δ - a`, `ℓ = s - t`,
`E = A B = h C` (the common leading divided square of `12`, `13`), `T = h B` (minus the divided
square of `23`), `W = (w, w)`. For `j > 0` the four functions `A, B, C, h` are affine in `ξ`.

* `no_log_derivative_balance` (`0 < j < ℓ`, Section `sec:d2-tangent-true-triangle`; also the non-square subcase of
  `j = ℓ`, Section `sec:d2-tangent-true-triangle`): `4 T' E = 3 T E'` is impossible in degree `≤ 2` with `T` varying.
* `prop_of_third_derivative_zero` (`j > ℓ`, Section `sec:d2-tangent-true-triangle`): `(E^{3/2}/√(-T))''' = 0` forces
  `C ∝ B` (hence `A ∝ h`, `E ∝ T`).
* `true_triangle_exterior` (`j > ℓ`, Section `sec:d2-tangent-true-triangle`): the two exterior potential comparisons
  (order `0` and order `e = min (a, 2t)`) are contradictory.
* `TrueTriangleLeading`, `TrueTriangleLeading.false`, `hB_of_trueTriangleLeading`: the cases
  combined, in the exact shape of hypothesis `hB` of `no_complementary_pole`.

NOT covered (must be excluded by the supplier of `TrueTriangleLeading`): the critical case
`δ = a` (`j = 0`, Section `sec:d2-tangent-true-triangle`, the critical adjacent equations of Section 4.5) and the square
subcase of `j = ℓ`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section Poly

variable {C : Type*} [Field C] [CharZero C]

/-- **`4 T' E = 3 T E'` is impossible** (Section 4.13, `sec:d2-tangent-true-triangle`: "the third derivative
comparison gives `E³ ∝ T⁴`, impossible since `T = h B` varies and its finite root multiplicities
are one or two"). Degree form: the leading coefficients give `4 deg T = 3 deg E`. -/
theorem no_log_derivative_balance {E T : C[X]} (hE0 : E ≠ 0) (hE : E.natDegree ≤ 2)
    (hT1 : 1 ≤ T.natDegree) (hT2 : T.natDegree ≤ 2)
    (h : 4 * derivative T * E = 3 * T * derivative E) : False := by
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT1
  have hlt : T.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hT0
  have hle : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hE0
  rcases Nat.eq_zero_or_pos E.natDegree with he | he
  · have hdE : derivative E = 0 := derivative_of_natDegree_zero he
    rw [hdE, mul_zero] at h
    have hdT : derivative T = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (by norm_num)
        · exact h2
      · exact absurd h1 hE0
    have := Polynomial.derivative_eq_zero.mp hdT
    omega
  · have hc : (4 * derivative T * E).coeff ((T.natDegree - 1) + E.natDegree) =
        (3 * T * derivative E).coeff ((T.natDegree - 1) + E.natDegree) := by rw [h]
    have c1 : (4 * derivative T * E).coeff ((T.natDegree - 1) + E.natDegree) =
        4 * ((T.natDegree : C) * T.leadingCoeff) * E.leadingCoeff := by
      have e4 : (4 : C[X]) = Polynomial.C 4 := rfl
      rw [mul_assoc, e4, coeff_C_mul,
        coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le T) le_rfl, coeff_derivative,
        Nat.sub_add_cancel hT1]
      have : ((T.natDegree - 1 : ℕ) : C) + 1 = (T.natDegree : C) := by
        rw [← Nat.cast_succ]; congr 1; omega
      rw [this]; simp only [leadingCoeff]; ring
    have c2 : (3 * T * derivative E).coeff ((T.natDegree - 1) + E.natDegree) =
        3 * (T.leadingCoeff * ((E.natDegree : C) * E.leadingCoeff)) := by
      have e3 : (3 : C[X]) = Polynomial.C 3 := rfl
      have hidx : (T.natDegree - 1) + E.natDegree = T.natDegree + (E.natDegree - 1) := by omega
      rw [hidx, mul_assoc, e3, coeff_C_mul,
        coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le E), coeff_derivative,
        Nat.sub_add_cancel he]
      have : ((E.natDegree - 1 : ℕ) : C) + 1 = (E.natDegree : C) := by
        rw [← Nat.cast_succ]; congr 1; omega
      rw [this]; simp only [leadingCoeff]; ring
    rw [c1, c2] at hc
    have key : (4 * (T.natDegree : C) - 3 * (E.natDegree : C)) *
        (T.leadingCoeff * E.leadingCoeff) = 0 := by linear_combination hc
    have h43 := (mul_eq_zero.mp key).resolve_right (mul_ne_zero hlt hle)
    have : ((4 * T.natDegree : ℕ) : C) = ((3 * E.natDegree : ℕ) : C) := by
      push_cast; linear_combination h43
    have := Nat.cast_injective this
    omega

end Poly


/-! ## The exterior comparisons (`j > ℓ`) -/

section Exterior

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ι" => algebraMap C F

lemma aeval_xi_ne_zero (P : FlowCoeff C F) {R : C[X]} {y : C} (h : R.eval y ≠ 0) :
    aeval P.ξ R ≠ 0 := by
  intro h0
  have : R = 0 := P.aeval_xi_injective (by rw [h0, map_zero])
  rw [this] at h; simp at h

/-- **Section 4.13, `j > ℓ`: the exterior potential comparisons** (Section `sec:d2-tangent-true-triangle`). Here
`h = a ξ + b` varies, `B = a' ξ + b' ≠ 0`, `A = κ h` (so `E = A B = κ T`, `T = h B`), and the
exterior squares are `w (w - h/3)` for the two bodies of the true pair (`ρ 0`, `ρ 1`) and
`w (w + 2h/3)` for the third body (`ρ 2`).

* `hreg0` (Section `sec:d2-tangent-true-triangle`): away from `E T = 0` the order-zero interior coefficient
  `U - U_ext` is holomorphic (on some branch).
* `hrege` (Section `sec:d2-tangent-true-triangle`): at the target `h = 3w`, if `E T ≠ 0` there and the two true-pair
  reciprocals cancel at order zero, the order-`e` interior coefficient is holomorphic; by the
  potential equation it is a nonzero constant multiple of `(w A_e + D B_e) / (D w)^{3/2}`,
  `D = w - h/3`, where `(A_e, B_e) = (εA A, εB B)` are the entries present at order
  `e = min (a, 2t)` (not both absent), up to a holomorphic term absorbed in the hypothesis.

Conclusion: contradiction (uncancelled pole at `h = -3w/2`, or at `h = 3w` at order `0` or `e`). -/
theorem true_triangle_exterior (P : FlowCoeff C F) {w κ a b a' b' : C} (hw : w ≠ 0)
    (hκ : κ ≠ 0) (ha : a ≠ 0) (hB : ¬(a' = 0 ∧ b' = 0))
    (ρ : Fin 3 → F)
    (hρ0 : ρ 0 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)))
    (hρ1 : ρ 1 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)))
    (hρ2 : ρ 2 ^ 2 = ι w * aeval P.ξ (aff (2 * a / 3) (w + 2 * b / 3)))
    (U : C)
    (hreg0 : ∀ x₀ : C, (a * x₀ + b) * (a' * x₀ + b') ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (ι U - ∑ i, (ρ i)⁻¹) ≤ 1)
    (hrege : ∀ x₀ : C, a * x₀ + b = 3 * w → a' * x₀ + b' ≠ 0 → ρ 0 + ρ 1 = 0 →
      ∃ (pt : FlowPoint P x₀) (lam εA εB : C), lam ≠ 0 ∧ ¬(εA = 0 ∧ εB = 0) ∧
        pt.v (ι lam * (ι w * (ι εA * (ι κ * aeval P.ξ (aff a b))) +
          aeval P.ξ (aff (-a / 3) (w - b / 3)) * (ι εB * aeval P.ξ (aff a' b'))) *
            (ρ 0 ^ 3)⁻¹) ≤ 1) : False := by
  obtain ⟨x1, hx1⟩ : ∃ x1 : C, a * x1 + b = 3 * w := ⟨(3 * w - b) / a, by field_simp; ring⟩
  obtain ⟨x3, hx3⟩ : ∃ x3 : C, 2 * (a * x3 + b) = -(3 * w) :=
    ⟨(-(3 * w) / 2 - b) / a, by field_simp; ring⟩
  have hx13 : x1 ≠ x3 := by
    rintro rfl
    rw [hx1] at hx3
    exact hw (by linear_combination (1 / 9 : C) * hx3)
  have hh1 : a * x1 + b ≠ 0 := by rw [hx1]; exact mul_ne_zero (by norm_num) hw
  have hh3 : a * x3 + b ≠ 0 := by
    intro h0; rw [h0] at hx3; exact hw (by linear_combination (1 / 3 : C) * hx3)
  have hD1 : (aff (-a / 3) (w - b / 3)).eval x1 = 0 := by
    rw [eval_aff]; linear_combination (-1 / 3 : C) * hx1
  have hD3 : (aff (-a / 3) (w - b / 3)).eval x3 ≠ 0 := by
    rw [eval_aff]; intro h0; exact hw (by linear_combination (2 / 3 : C) * h0 + (1 / 9 : C) * hx3)
  have hT3 : (aff (2 * a / 3) (w + 2 * b / 3)).eval x3 = 0 := by
    rw [eval_aff]; linear_combination (1 / 3 : C) * hx3
  have hT1 : (aff (2 * a / 3) (w + 2 * b / 3)).eval x1 ≠ 0 := by
    rw [eval_aff]; intro h0; exact hw (by linear_combination (1 / 3 : C) * h0 - (2 / 9 : C) * hx1)
  have hwF : ι w ≠ 0 := (_root_.map_ne_zero _).mpr hw
  have hρ0ne : ρ 0 ≠ 0 := by
    intro h0; rw [h0] at hρ0
    exact mul_ne_zero hwF (aeval_xi_ne_zero P hD3) (by simpa using hρ0.symm)
  have hρ2ne : ρ 2 ≠ 0 := by
    intro h0; rw [h0] at hρ2
    exact mul_ne_zero hwF (aeval_xi_ne_zero P hT1) (by simpa using hρ2.symm)
  -- the root of `B` is at `h = -3w/2`
  have hB3 : a' * x3 + b' = 0 := by
    by_contra hB3
    obtain ⟨pt, hpt⟩ := hreg0 x3 (mul_ne_zero hh3 hB3)
    have hu : pt.v (ι w * aeval P.ξ (aff (-a / 3) (w - b / 3))) = 1 := by
      rw [map_mul, pt.v_const_eq_one hw, one_mul]; exact pt.v_aeval_eq_one hD3
    refine pole_sum_not_integral pt.v ρ 2 hρ2ne ?_ ?_ (pt.v_const U) hpt
    · rw [hρ2, map_mul, pt.v_const_eq_one hw, one_mul]; exact pt.v_aeval_lt_one hT3
    · intro i hi
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
      · rw [hρ0]; exact hu
      · rw [hρ1]; exact hu
      · exact absurd rfl hi
  have hB1 : a' * x1 + b' ≠ 0 := fun h0 => hB (two_roots_aff hx13 h0 hB3)
  -- the true-pair reciprocals cancel at order zero
  have hcancel : ρ 0 + ρ 1 = 0 := by
    have hsq : ρ 1 ^ 2 = ρ 0 ^ 2 := by rw [hρ0, hρ1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exfalso
      obtain ⟨pt, hpt⟩ := hreg0 x1 (mul_ne_zero hh1 hB1)
      rw [Fin.sum_univ_three, h] at hpt
      refine not_integral_sub_pole pt.v (pt.v_const U) ?_ ?_ hpt
      · have e : (ρ 0)⁻¹ + (ρ 0)⁻¹ = 2 * (ρ 0)⁻¹ := by ring
        rw [e, map_mul, pt.v_two, one_mul]
        refine one_lt_val_inv pt.v hρ0ne (val_lt_one_of_sq_lt pt.v ?_)
        rw [hρ0, map_mul, pt.v_const_eq_one hw, one_mul]; exact pt.v_aeval_lt_one hD1
      · refine val_inv_le_one_of_sq pt.v ?_
        rw [hρ2, map_mul, pt.v_const_eq_one hw, one_mul]; exact pt.v_aeval_eq_one hT1
    · rw [h]; ring
  -- the order-`e` comparison at `h = 3w`
  obtain ⟨pt, lam, εA, εB, hlam, hε, hG⟩ := hrege x1 hx1 hB1 hcancel
  have hDv : pt.v (aeval P.ξ (aff (-a / 3) (w - b / 3))) < 1 := pt.v_aeval_lt_one hD1
  have hρv : pt.v (ρ 0) < 1 := by
    refine val_lt_one_of_sq_lt pt.v ?_
    rw [hρ0, map_mul, pt.v_const_eq_one hw, one_mul]; exact hDv
  have hpole : 1 < pt.v (ρ 0)⁻¹ := one_lt_val_inv pt.v hρ0ne hρv
  have hBv : pt.v (aeval P.ξ (aff a' b')) = 1 := pt.v_aeval_eq_one (by rw [eval_aff]; exact hB1)
  apply absurd hG
  rw [not_le]
  by_cases hA : εA = 0
  · have hεB : εB ≠ 0 := fun h0 => hε ⟨hA, h0⟩
    have hD' : aeval P.ξ (aff (-a / 3) (w - b / 3)) = ρ 0 ^ 2 * (ι w)⁻¹ := by
      rw [hρ0]; field_simp
    have e : ι lam * (ι w * (ι εA * (ι κ * aeval P.ξ (aff a b))) +
          aeval P.ξ (aff (-a / 3) (w - b / 3)) * (ι εB * aeval P.ξ (aff a' b'))) *
            (ρ 0 ^ 3)⁻¹ =
        (ι lam * ι εB * aeval P.ξ (aff a' b') * (ι w)⁻¹) * (ρ 0)⁻¹ := by
      rw [hA, map_zero, hD']; field_simp; ring
    rw [e, map_mul, map_mul, map_mul, map_mul, pt.v_const_eq_one hlam, pt.v_const_eq_one hεB, hBv,
      map_inv₀ pt.v (ι w), pt.v_const_eq_one hw, inv_one, one_mul, one_mul, one_mul, one_mul]
    exact hpole
  · have hnum : pt.v (ι w * (ι εA * (ι κ * aeval P.ξ (aff a b))) +
        aeval P.ξ (aff (-a / 3) (w - b / 3)) * (ι εB * aeval P.ξ (aff a' b'))) = 1 := by
      have h1 : pt.v (ι w * (ι εA * (ι κ * aeval P.ξ (aff a b)))) = 1 := by
        rw [map_mul, map_mul, map_mul, pt.v_const_eq_one hw, pt.v_const_eq_one hA,
          pt.v_const_eq_one hκ, pt.v_aeval_eq_one (by rw [eval_aff]; exact hh1)]
        simp
      rw [← h1]
      refine Valuation.map_add_eq_of_lt_left _ ?_
      rw [h1, map_mul]
      have h2 : pt.v (ι εB * aeval P.ξ (aff a' b')) ≤ 1 := by
        rw [map_mul, hBv, mul_one]; exact pt.v_const εB
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h2) (by rw [mul_one]; exact hDv)
    rw [map_mul, map_mul, hnum, pt.v_const_eq_one hlam, one_mul, one_mul, ← inv_pow, map_pow]
    exact one_lt_pow' hpole (by norm_num)

end Exterior


/-! ## `j > ℓ`: equal square classes force `E ∝ T` -/

section SquareClass

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ι" => algebraMap C F

omit [CharZero C] in
lemma aff_ne_zero {α γ : C} (h : ¬(α = 0 ∧ γ = 0)) : aff α γ ≠ 0 := by
  intro h0
  have e0 := congrArg (eval 0) h0
  have e1 := congrArg (eval 1) h0
  simp only [eval_aff, eval_zero, mul_zero, zero_add, mul_one] at e0 e1
  exact h ⟨by rw [e0, add_zero] at e1; exact e1, e0⟩

omit [CharZero C] in
lemma rootMultiplicity_aff_le_one {α γ : C} (h : aff α γ ≠ 0) (x : C) :
    (aff α γ).rootMultiplicity x ≤ 1 := by
  rw [rootMultiplicity_le_iff h]
  intro hdvd
  have h1 := natDegree_le_of_dvd hdvd h
  have h2 : (aff α γ).natDegree ≤ 1 := natDegree_linear_le
  rw [natDegree_pow, natDegree_X_sub_C] at h1
  omega

omit [CharZero C] in
/-- two nonzero affine polynomials with the same roots are proportional. -/
lemma aff_prop_of_same_roots {α γ α' γ' : C} (h : ¬(α = 0 ∧ γ = 0)) (h' : ¬(α' = 0 ∧ γ' = 0))
    (hroots : ∀ x : C, α * x + γ = 0 ↔ α' * x + γ' = 0) :
    ∃ κ : C, κ ≠ 0 ∧ α = κ * α' ∧ γ = κ * γ' := by
  by_cases hα : α = 0
  · have hγ : γ ≠ 0 := fun h0 => h ⟨hα, h0⟩
    have hα' : α' = 0 := by
      by_contra hne
      have := (hroots (-γ' / α')).mpr (by field_simp; ring)
      rw [hα, zero_mul, zero_add] at this
      exact hγ this
    have hγ' : γ' ≠ 0 := fun h0 => h' ⟨hα', h0⟩
    exact ⟨γ / γ', div_ne_zero hγ hγ', by rw [hα, hα', mul_zero], by field_simp⟩
  · have hx := (hroots (-γ / α)).mp (by field_simp; ring)
    have hα' : α' ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_add] at hx; exact h' ⟨h0, hx⟩
    have hcross : γ' * α = α' * γ := by
      have : α * (α' * (-γ / α) + γ') = 0 := by rw [hx, mul_zero]
      have e : α * (α' * (-γ / α) + γ') = γ' * α - α' * γ := by field_simp; ring
      rw [e] at this
      linear_combination this
    refine ⟨α / α', div_ne_zero hα hα', by field_simp, ?_⟩
    field_simp
    linear_combination -hcross

/-- a function with vanishing third derivative is a polynomial in `ξ`. -/
lemma exists_poly_of_third_zero (P : FlowCoeff C F) {g : F} (h : P.d (P.d (P.d g)) = 0) :
    ∃ Q : C[X], g = aeval P.ξ Q := by
  obtain ⟨α, β, hαβ⟩ := P.affine_of_dd_eq_zero (f := P.d g) h
  have h2 : ι (α / 2) * 2 = ι α := by
    rw [← map_ofNat ι 2, ← map_mul]; congr 1; field_simp
  have hd : P.d (g - (ι (α / 2) * P.ξ ^ 2 + ι β * P.ξ)) = 0 := by
    rw [map_sub, hαβ]
    simp only [map_add, map_mul, aeval_C, aeval_X, P.d.leibniz, P.d_algebraMap, P.d_ξ, pow_two,
      smul_eq_mul, mul_zero, add_zero, mul_one]
    linear_combination -P.ξ * h2
  obtain ⟨c, hc⟩ := P.const _ hd
  refine ⟨Polynomial.C (α / 2) * X ^ 2 + Polynomial.C β * X + Polynomial.C c, ?_⟩
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
  rw [hc]; ring

/-- **Section 4.13, `j > ℓ`** (Section `sec:d2-tangent-true-triangle`). With `E = h C`, `T = h B` (affine factors,
`ε² = E`, `σ² = -T`), `(E^{3/2}/√(-T))''' = 0` puts `E`, `T` in one square class, and then
`C ∝ B`. -/
theorem prop_of_third_derivative_zero (P : FlowCoeff C F) {a b a' b' aC bC : C}
    (hh : ¬(a = 0 ∧ b = 0)) (hB : ¬(a' = 0 ∧ b' = 0)) (hC : ¬(aC = 0 ∧ bC = 0))
    {ε σ : F} (hε : ε ^ 2 = aeval P.ξ (aff a b * aff aC bC))
    (hσ : σ ^ 2 = -aeval P.ξ (aff a b * aff a' b'))
    (hthird : P.d (P.d (P.d (ε ^ 3 * σ⁻¹))) = 0) :
    ∃ κ : C, κ ≠ 0 ∧ aC = κ * a' ∧ bC = κ * b' := by
  have hh0 := aff_ne_zero hh
  have hB0 := aff_ne_zero hB
  have hC0 := aff_ne_zero hC
  have hσ0 : σ ≠ 0 := by
    intro h0
    rw [h0] at hσ
    have h1 : aeval P.ξ (aff a b * aff a' b') = 0 := by
      have := hσ.symm; simpa using this
    exact mul_ne_zero hh0 hB0 (P.aeval_xi_injective (by rw [h1, map_zero]))
  obtain ⟨Q, hQ⟩ := exists_poly_of_third_zero P hthird
  have hpoly : (aff a b * aff aC bC) ^ 3 = -(Q ^ 2 * (aff a b * aff a' b')) := by
    apply P.aeval_xi_injective
    simp only [map_pow, map_neg, map_mul] at hε hσ ⊢
    have hgσ : aeval P.ξ Q * σ = ε ^ 3 := by rw [← hQ]; field_simp
    have : (aeval P.ξ Q * σ) ^ 2 = (ε ^ 2) ^ 3 := by rw [hgσ]; ring
    rw [mul_pow, hσ, hε] at this
    linear_combination -this
  have hred : aff a b ^ 2 * aff aC bC ^ 3 = (Polynomial.C (-1) * aff a' b') * Q ^ 2 := by
    apply mul_left_cancel₀ hh0
    simp only [map_neg, map_one]
    linear_combination hpoly
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have h0 : aff a b ^ 2 * aff aC bC ^ 3 = 0 := by rw [hred]; simp
    exact mul_ne_zero (pow_ne_zero 2 hh0) (pow_ne_zero 3 hC0) h0
  have hm1 : (Polynomial.C (-1 : C) * aff a' b') ≠ 0 :=
    mul_ne_zero (by simp) hB0
  have hmult : ∀ x : C, (aff aC bC).rootMultiplicity x = (aff a' b').rootMultiplicity x := by
    intro x
    have e := congrArg (rootMultiplicity x) hred
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hh0) (pow_ne_zero 3 hC0)),
      rootMultiplicity_mul (mul_ne_zero hm1 (pow_ne_zero 2 hQ0)),
      rootMultiplicity_mul hm1, DimTwoTan.rootMultiplicity_pow_eq hh0,
      DimTwoTan.rootMultiplicity_pow_eq hC0, DimTwoTan.rootMultiplicity_pow_eq hQ0,
      rootMultiplicity_C] at e
    have h1 := rootMultiplicity_aff_le_one hC0 x
    have h2 := rootMultiplicity_aff_le_one hB0 x
    omega
  refine aff_prop_of_same_roots hC hB fun x => ?_
  have e1 : aC * x + bC = 0 ↔ 0 < (aff aC bC).rootMultiplicity x := by
    rw [rootMultiplicity_pos hC0, IsRoot.def, eval_aff]
  have e2 : a' * x + b' = 0 ↔ 0 < (aff a' b').rootMultiplicity x := by
    rw [rootMultiplicity_pos hB0, IsRoot.def, eval_aff]
  rw [e1, e2, hmult x]

/-- **Section 4.13, `j > ℓ`** (Section `sec:d2-tangent-true-triangle`): the square-class step combined with the exterior
comparisons. `A = aA ξ + bA`, `B = a' ξ + b'`, `C = aC ξ + bC`, `h = a ξ + b` (varying),
`E = A B = h C`, `T = h B`. See `true_triangle_exterior` for `hreg0`, `hrege`. -/
theorem true_triangle_large_j (P : FlowCoeff C F) {w a b a' b' aA bA aC bC : C} (hw : w ≠ 0)
    (ha : a ≠ 0) (hB : ¬(a' = 0 ∧ b' = 0)) (hC : ¬(aC = 0 ∧ bC = 0))
    (hE : aff aA bA * aff a' b' = aff a b * aff aC bC)
    {ε σ : F} (hε : ε ^ 2 = aeval P.ξ (aff a b * aff aC bC))
    (hσ : σ ^ 2 = -aeval P.ξ (aff a b * aff a' b'))
    (hthird : P.d (P.d (P.d (ε ^ 3 * σ⁻¹))) = 0)
    (ρ : Fin 3 → F)
    (hρ0 : ρ 0 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)))
    (hρ1 : ρ 1 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)))
    (hρ2 : ρ 2 ^ 2 = ι w * aeval P.ξ (aff (2 * a / 3) (w + 2 * b / 3)))
    (U : C)
    (hreg0 : ∀ x₀ : C, (a * x₀ + b) * (a' * x₀ + b') ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (ι U - ∑ i, (ρ i)⁻¹) ≤ 1)
    (hrege : ∀ x₀ : C, a * x₀ + b = 3 * w → a' * x₀ + b' ≠ 0 → ρ 0 + ρ 1 = 0 →
      ∃ (pt : FlowPoint P x₀) (lam εA εB : C), lam ≠ 0 ∧ ¬(εA = 0 ∧ εB = 0) ∧
        pt.v (ι lam * (ι w * (ι εA * aeval P.ξ (aff aA bA)) +
          aeval P.ξ (aff (-a / 3) (w - b / 3)) * (ι εB * aeval P.ξ (aff a' b'))) *
            (ρ 0 ^ 3)⁻¹) ≤ 1) : False := by
  obtain ⟨κ, hκ, hκa, hκb⟩ :=
    prop_of_third_derivative_zero P (fun h => ha h.1) hB hC hε hσ hthird
  have hAff : aff aA bA = Polynomial.C κ * aff a b := by
    apply mul_right_cancel₀ (aff_ne_zero hB)
    rw [hE, hκa, hκb]
    simp only [aff, map_mul]; ring
  have hA' : aeval P.ξ (aff aA bA) = ι κ * aeval P.ξ (aff a b) := by
    rw [hAff, map_mul, aeval_C]
  refine true_triangle_exterior P hw hκ ha hB ρ hρ0 hρ1 hρ2 U hreg0 ?_
  intro x₀ h1 h2 h3
  obtain ⟨pt, lam, εA, εB, hl, hε', hG⟩ := hrege x₀ h1 h2 h3
  exact ⟨pt, lam, εA, εB, hl, hε', by rw [← hA']; exact hG⟩

/-- **Leading-coefficient data of a triangle with one true coincidence on a tangential divisor**
(Section 4.13), in the cases excluded here: `0 < j < ℓ` (and the non-square subcase of `j = ℓ`),
or `j > ℓ`. -/
def TrueTriangleLeading (P : FlowCoeff C F) : Prop :=
  (∃ E T : C[X], E ≠ 0 ∧ E.natDegree ≤ 2 ∧ 1 ≤ T.natDegree ∧ T.natDegree ≤ 2 ∧
    4 * derivative T * E = 3 * T * derivative E) ∨
  (∃ (w a b a' b' aA bA aC bC : C) (ε σ : F) (ρ : Fin 3 → F) (U : C),
    w ≠ 0 ∧ a ≠ 0 ∧ ¬(a' = 0 ∧ b' = 0) ∧ ¬(aC = 0 ∧ bC = 0) ∧
    aff aA bA * aff a' b' = aff a b * aff aC bC ∧
    ε ^ 2 = aeval P.ξ (aff a b * aff aC bC) ∧ σ ^ 2 = -aeval P.ξ (aff a b * aff a' b') ∧
    P.d (P.d (P.d (ε ^ 3 * σ⁻¹))) = 0 ∧
    ρ 0 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)) ∧
    ρ 1 ^ 2 = ι w * aeval P.ξ (aff (-a / 3) (w - b / 3)) ∧
    ρ 2 ^ 2 = ι w * aeval P.ξ (aff (2 * a / 3) (w + 2 * b / 3)) ∧
    (∀ x₀ : C, (a * x₀ + b) * (a' * x₀ + b') ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (ι U - ∑ i, (ρ i)⁻¹) ≤ 1) ∧
    ∀ x₀ : C, a * x₀ + b = 3 * w → a' * x₀ + b' ≠ 0 → ρ 0 + ρ 1 = 0 →
      ∃ (pt : FlowPoint P x₀) (lam εA εB : C), lam ≠ 0 ∧ ¬(εA = 0 ∧ εB = 0) ∧
        pt.v (ι lam * (ι w * (ι εA * aeval P.ξ (aff aA bA)) +
          aeval P.ξ (aff (-a / 3) (w - b / 3)) * (ι εB * aeval P.ξ (aff a' b'))) *
            (ρ 0 ^ 3)⁻¹) ≤ 1)

/-- **A triangle with one true coincidence cannot be tangential** (Section 4.13), at the level of
the leading flow-box coefficients, in the cases `0 < j < ℓ` and `j > ℓ`. -/
theorem TrueTriangleLeading.false {P : FlowCoeff C F} (H : TrueTriangleLeading P) : False := by
  rcases H with H | H
  · obtain ⟨E, T, hE0, hE, hT1, hT2, h⟩ := H
    exact no_log_derivative_balance hE0 hE hT1 hT2 h
  · obtain ⟨w, a, b, a', b', aA, bA, aC, bC, ε, σ, ρ, U, hw, ha, hB, hC, hE, hε, hσ, hthird, hρ0,
      hρ1, hρ2, hreg0, hrege⟩ := H
    exact true_triangle_large_j P hw ha hB hC hE hε hσ hthird ρ hρ0 hρ1 hρ2 U hreg0 hrege

/-- **Hypothesis `hB` of `no_complementary_pole`** (exact shape), from the leading data of
Section 4.13: it suffices that the pattern `B` (a triangle with one true coincidence) forces
`TrueTriangleLeading` in the flow box. -/
theorem hB_of_trueTriangleLeading [DecidableEq F] (FC : FlowCoeff C F) (Pc Mc : Fin 4 → F)
    (hlead : PatternB (DimTwoGraphs.eqMask Pc) (DimTwoGraphs.eqMask Mc) →
      TrueTriangleLeading FC) :
    PatternB (DimTwoGraphs.eqMask Pc) (DimTwoGraphs.eqMask Mc) → False :=
  fun h => (hlead h).false

end SquareClass

end DimTwoTangent
end Saari.EqualMass
