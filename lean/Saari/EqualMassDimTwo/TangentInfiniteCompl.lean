import Saari.EqualMassDimTwo.TangentDisjoint

/-!
# Equal-Mass (`no_dim_two`): four maximal poles with complementary zeros (`0 sorry`)

`saari_equal_mass.tex` Section 4.7 (`sec:d2-tangent-four-poles`), at the level of the leading flow-box
coefficients, in the style of `Saari.EqualMassDimTwo.TangentDisjoint` (Section 4.3).  Notation of the TeX:
`h, k` the leading large components of the two binaries, `B = β²` the common divided squared length,
`B/h`, `B/k` the divided small components, `δ = 2m - 3s`, `U` the potential.

* `FlowPoint.two_simple_poles`: two exterior squares with a simple zero at a point with `B ≠ 0` and
  different cofactor values, all other squares nonzero there: the reciprocal sum has an uncancelled
  pole (wrapper of `ext_pole_double`; reused for Section 4.8).
* `opposite_pair_core`: the same for squares `γ σᵢ Sⱼ` (two leading squares with a common vanishing
  factor and opposite coefficients).
* `sqrt_cube_third`: `8 β³ (β³)''' = -3 B'³ + 18 B B' B'' + 12 B² B'''` for `B = β²`.
* `dd_sq_eq_zero_of_third`: the order-`s` potential identity `(U β³)''' = λ β⁻³ B'` with `U ≠ 0` and
  `B''' = 0` forces `B'' = 0` (Section `sec:d2-tangent-four-poles`: "the quadratic coefficient forces `B` affine").
* `four_pole_compl_delta_zero`, `four_pole_compl_delta_small`: `δ = 0` and `0 < δ < s`
  (Section `sec:d2-tangent-four-poles`; these are `disjoint_delta_zero`, `disjoint_delta_small`).
* `four_pole_compl_same_axis`, `four_pole_compl_bounded`: `δ ≥ s` in the two surviving leading
  configurations (Section `sec:d2-tangent-four-poles`).

The hypothesis `hY` of the last two theorems is the order-`s+n` comparison (Section `sec:d2-tangent-four-poles`): at a
finite point `x₀` with `B(x₀) ≠ 0` the first exterior potential coefficient, multiplied by `β³`, has
a holomorphic third derivative.  It is stated with a `FlowPoint` (valuation) at `x₀`, existentially.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Two simple poles with different cofactors -/

/-- **Two uncancelled simple zeros** (Sections 4.7, 4.8). The exterior squares are `ρᵢ² = Qᵢ(ξ)`;
two of them vanish to first order at `x₀` with different cofactor values, the others do not vanish
at `x₀`, and `B(x₀) ≠ 0`. Then `∑ (β³/ρᵢ)'''` is not holomorphic at `x₀`. -/
theorem FlowPoint.two_simple_poles {P : FlowCoeff C F} {x₀ : C} (pt : FlowPoint P x₀)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {β : F} {BP : C[X]}
    (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval x₀ ≠ 0)
    {ρ : ι → F} (hρ0 : ∀ i, ρ i ≠ 0) (Q : ι → C[X]) (hρ : ∀ i, ρ i ^ 2 = aeval P.ξ (Q i))
    (hY : pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1)
    (i₁ i₂ : ι) (h12 : i₁ ≠ i₂) (T₁ T₂ : C[X])
    (h1 : Q i₁ = (X - Polynomial.C x₀) * T₁) (h2 : Q i₂ = (X - Polynomial.C x₀) * T₂)
    (hT₁ : T₁.eval x₀ ≠ 0) (hT₂ : T₂.eval x₀ ≠ 0) (hne : T₁.eval x₀ ≠ T₂.eval x₀)
    (hoth : ∀ i, i ≠ i₁ → i ≠ i₂ → (Q i).eval x₀ ≠ 0) : False := by
  let e : ι → ℕ := fun i => if i = i₁ then 1 else if i = i₂ then 1 else 0
  let R : ι → C[X] := fun i => if i = i₁ then T₁ else if i = i₂ then T₂ else Q i
  have hρ' : ∀ i, ρ i ^ 2 = aeval P.ξ ((X - Polynomial.C x₀) ^ e i * R i) := by
    intro i
    rw [hρ i]
    congr 1
    by_cases hi1 : i = i₁
    · simp only [e, R, ite_eq_left hi1, pow_one]; rw [hi1]; exact h1
    · by_cases hi2 : i = i₂
      · simp only [e, R, ite_eq_right hi1, ite_eq_left hi2, pow_one]; rw [hi2]; exact h2
      · simp only [e, R, ite_eq_right hi1, ite_eq_right hi2, pow_zero, one_mul]
  have hR : ∀ i, (R i).eval x₀ ≠ 0 := by
    intro i
    by_cases hi1 : i = i₁
    · simp only [R, ite_eq_left hi1]; exact hT₁
    · by_cases hi2 : i = i₂
      · simp only [R, ite_eq_right hi1, ite_eq_left hi2]; exact hT₂
      · simp only [R, ite_eq_right hi1, ite_eq_right hi2]; exact hoth i hi1 hi2
  have h21 : i₂ ≠ i₁ := fun h => h12 h.symm
  refine pt.ext_pole_double hβ hB₀ hρ' hρ0 hR hY i₁ i₂ h12 ?_ ?_ ?_ ?_
  · simp only [e, ite_true]; norm_num
  · simp only [e, ite_eq_right h21, ite_true]
  · simp only [R, ite_eq_right h21, ite_true]; exact hne
  · intro i hi1 hi2
    simp only [e, ite_eq_right hi1, ite_eq_right hi2, ite_true]; norm_num

/-- **Two leading squares with a common vanishing factor and opposite coefficients**
(Section 4.7, `sec:d2-tangent-four-poles`). The four exterior squares are `γ σᵢ Sⱼ(ξ)`; `S_{j₀}` has a simple
zero at `x₀`, the other `Sⱼ` and `B` do not vanish there. -/
theorem opposite_pair_core (P : FlowCoeff C F) {β : F} {BP : C[X]} {x₀ : C}
    (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval x₀ ≠ 0) (γ : C)
    (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0) (S : Fin 2 → C[X])
    (hρ : ∀ i j, ρ i j ^ 2 = aeval P.ξ (Polynomial.C (γ * sg i) * S j))
    (j₀ : Fin 2) (T : C[X]) (hS : S j₀ = (X - Polynomial.C x₀) * T) (hT : T.eval x₀ ≠ 0)
    (hoth : ∀ j, j ≠ j₀ → (S j).eval x₀ ≠ 0)
    (pt : FlowPoint P x₀)
    (hY : pt.v (∑ i, ∑ j, P.d (P.d (P.d (β ^ 3 * (ρ i j)⁻¹)))) ≤ 1) : False := by
  have hγ : γ ≠ 0 := by
    intro h0
    have := hρ 0 0
    rw [h0, zero_mul, map_zero, zero_mul, map_zero] at this
    exact hρ0 0 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hsum : ∑ i, ∑ j, P.d (P.d (P.d (β ^ 3 * (ρ i j)⁻¹))) =
      ∑ x : Fin 2 × Fin 2, P.d (P.d (P.d (β ^ 3 * (ρ x.1 x.2)⁻¹))) :=
    (Fintype.sum_prod_type (fun x : Fin 2 × Fin 2 => P.d (P.d (P.d (β ^ 3 * (ρ x.1 x.2)⁻¹))))).symm
  rw [hsum] at hY
  have e0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
  have e1 : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
  refine pt.two_simple_poles hβ hB₀ (ρ := fun x : Fin 2 × Fin 2 => ρ x.1 x.2)
    (fun x => hρ0 x.1 x.2) (fun x => Polynomial.C (γ * sg x.1) * S x.2) (fun x => hρ x.1 x.2) hY
    (0, j₀) (1, j₀) (by simp) (Polynomial.C (γ * sg 0) * T) (Polynomial.C (γ * sg 1) * T)
    ?_ ?_ ?_ ?_ ?_ ?_
  · show Polynomial.C (γ * sg 0) * S j₀ = _
    rw [hS]; ring
  · show Polynomial.C (γ * sg 1) * S j₀ = _
    rw [hS]; ring
  · rw [eval_mul, eval_C, e0]; exact mul_ne_zero (mul_ne_zero hγ one_ne_zero) hT
  · rw [eval_mul, eval_C, e1]; exact mul_ne_zero (mul_ne_zero hγ (neg_ne_zero.mpr one_ne_zero)) hT
  · rw [eval_mul, eval_C, eval_mul, eval_C, e0, e1]
    intro h
    have : 2 * (γ * T.eval x₀) = 0 := by linear_combination h
    exact mul_ne_zero two_ne_zero (mul_ne_zero hγ hT) this
  · intro x hx1 hx2
    have hx : x.2 ≠ j₀ := by
      intro h2
      have : x.1 = 0 ∨ x.1 = 1 := by
        rcases x with ⟨x1, x2⟩; fin_cases x1 <;> simp
      rcases this with h1 | h1
      · exact hx1 (Prod.ext h1 h2)
      · exact hx2 (Prod.ext h1 h2)
    rw [eval_mul, eval_C]
    exact mul_ne_zero (mul_ne_zero hγ (sg_ne_zero x.1)) (hoth x.2 hx)

/-! ## The order-`s` identity -/

omit [CharZero C] in
/-- numerals are constants. -/
lemma d_ofNat_inf (D : Derivation C F F) (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : F) = 0 := by
  rw [← Nat.cast_ofNat]; exact D.map_natCast n

omit [CharZero C] in
/-- **Third derivative of `B^{3/2}`**: with `B = β²`,
`8 β³ (β³)''' = -3 B'³ + 18 B B' B'' + 12 B² B'''`. -/
theorem sqrt_cube_third (D : Derivation C F F) (β : F) :
    8 * β ^ 3 * D (D (D (β ^ 3))) = -3 * D (β ^ 2) ^ 3 + 18 * β ^ 2 * D (β ^ 2) * D (D (β ^ 2))
      + 12 * (β ^ 2) ^ 2 * D (D (D (β ^ 2))) := by
  have a1 : D (β ^ 2) = β * D β + β * D β := by
    rw [pow_two, D.leibniz, smul_eq_mul]
  have a2 : D (D (β ^ 2)) = (β * D (D β) + D β * D β) + (β * D (D β) + D β * D β) := by
    rw [a1, map_add, D.leibniz, smul_eq_mul, smul_eq_mul]
  have a3 : D (D (D (β ^ 2))) = 2 * (β * D (D (D β)) + 3 * (D β * D (D β))) := by
    rw [a2]
    simp only [map_add, D.leibniz, smul_eq_mul]
    ring
  have c1 : D (β ^ 3) = 3 * (β ^ 2 * D β) := by
    rw [show β ^ 3 = β * β * β by ring]
    simp only [D.leibniz, smul_eq_mul]
    ring
  have c2 : D (D (β ^ 3)) = 3 * (β ^ 2 * D (D β) + 2 * (β * D β ^ 2)) := by
    rw [c1, show (3 : F) * (β ^ 2 * D β) = β * β * D β + β * β * D β + β * β * D β by ring]
    simp only [map_add, D.leibniz, smul_eq_mul]
    ring
  have c3 : D (D (D (β ^ 3))) =
      3 * (β ^ 2 * D (D (D β)) + 6 * (β * D β * D (D β)) + 2 * D β ^ 3) := by
    rw [c2, show (3 : F) * (β ^ 2 * D (D β) + 2 * (β * D β ^ 2)) =
      β * β * D (D β) + β * β * D (D β) + β * β * D (D β) +
        (β * D β * D β + β * D β * D β + β * D β * D β + β * D β * D β + β * D β * D β +
          β * D β * D β) by ring]
    simp only [map_add, D.leibniz, smul_eq_mul]
    ring
  rw [c3, a3, a2, a1]
  ring

omit [CharZero C] in
/-- A cubic identity `u (-3 B'³ + 18 B B' B'') = 8 l B'` with constants `u ≠ 0`, `l` and `B''' = 0`
forces `B'' = 0` (differentiate three times). -/
lemma dd_eq_zero_of_cubic (D : Derivation C F F) {B u l : F} (hdu : D u = 0) (hdl : D l = 0)
    (hB3 : D (D (D B)) = 0) (hu0 : u ≠ 0) (h36 : (36 : F) ≠ 0)
    (E0 : u * (-3 * D B ^ 3 + 18 * B * D B * D (D B)) = 8 * l * D B) : D (D B) = 0 := by
  have d3 : D (3 : F) = 0 := d_ofNat_inf D 3
  have d8 : D (8 : F) = 0 := d_ofNat_inf D 8
  have d9 : D (9 : F) = 0 := d_ofNat_inf D 9
  have d18 : D (18 : F) = 0 := d_ofNat_inf D 18
  have d36 : D (36 : F) = 0 := d_ofNat_inf D 36
  have E1 : u * (9 * D B ^ 2 * D (D B) + 18 * B * D (D B) ^ 2) = 8 * l * D (D B) := by
    have h := congrArg D E0
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add, map_neg, hdu, hdl,
      hB3, d3, d8, d18, mul_zero, add_zero, zero_add, neg_zero] at h
    push_cast at h
    linear_combination h
  have E2 : 36 * u * D B * D (D B) ^ 2 = 0 := by
    have h := congrArg D E1
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add, hdu, hdl,
      hB3, d8, d9, d18, mul_zero, add_zero, zero_add] at h
    push_cast at h
    linear_combination h
  have E3 : 36 * u * D (D B) ^ 3 = 0 := by
    have h := congrArg D E2
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hdu, 
      hB3, d36, mul_zero, add_zero, zero_add, map_zero] at h
    linear_combination h
  have := (mul_eq_zero.mp E3).resolve_left (mul_ne_zero h36 hu0)
  exact pow_eq_zero_iff (three_ne_zero) |>.mp this

/-- **`B` is affine** (Section 4.7, `sec:d2-tangent-four-poles`). The order-`s` comparison
`(U β³)''' = λ β⁻³ B'` (`λ = 2` if `δ = s`, `λ = 0` if `δ > s`), with `U ≠ 0` and `B = β²` of degree
at most two (`B''' = 0`), forces `B'' = 0`. -/
theorem dd_sq_eq_zero_of_third (D : Derivation C F F) {β : F} (hβ0 : β ≠ 0)
    (hB3 : D (D (D (β ^ 2))) = 0) {U lam : C} (hU : U ≠ 0)
    (hthird0 : D (D (D (β ^ 3 * algebraMap C F U))) = algebraMap C F lam * β⁻¹ ^ 3 * D (β ^ 2)) :
    D (D (β ^ 2)) = 0 := by
  have hu0 : algebraMap C F U ≠ 0 := (_root_.map_ne_zero _).mpr hU
  have h36 : (36 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 36]; exact (_root_.map_ne_zero _).mpr (by norm_num)
  have hdu : D (algebraMap C F U) = 0 := D.map_algebraMap U
  have hdl : D (algebraMap C F lam) = 0 := D.map_algebraMap lam
  have hpull : D (D (D (β ^ 3 * algebraMap C F U))) = algebraMap C F U * D (D (D (β ^ 3))) := by
    rw [mul_comm (β ^ 3)]
    simp only [D.leibniz, smul_eq_mul, hdu, mul_zero, add_zero]
  rw [hpull] at hthird0
  have hβ3 : β ^ 3 * β⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hβ0, one_pow]
  refine dd_eq_zero_of_cubic D hdu hdl hB3 hu0 h36 ?_
  have h := sqrt_cube_third D β
  rw [hB3] at h
  linear_combination -(algebraMap C F U) * h + 8 * β ^ 3 * hthird0
    + 8 * algebraMap C F lam * D (β ^ 2) * hβ3

/-! ## `δ = 0` and `0 < δ < s` -/

/-- **Section 4.7, `δ = 0`** (Section `sec:d2-tangent-four-poles`): constant `B` and oscillators with opposite
multipliers, `k` algebraic over `C(h)`. This is `disjoint_delta_zero`. -/
theorem four_pole_compl_delta_zero (P : FlowCoeff C F) {h k β A : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hB : P.d (β ^ 2) = 0)
    (hh : P.d (P.d h) = A * h) (hp : P.d (P.d (β ^ 2 / h)) = A * (β ^ 2 / h))
    (hk : P.d (P.d k) = -A * k) (hq : P.d (P.d (β ^ 2 / k)) = -A * (β ^ 2 / k))
    (hvar : ¬(P.d h = 0 ∧ P.d k = 0))
    (halg : IsAlgebraic (IntermediateField.adjoin C {h}) k) : False :=
  disjoint_delta_zero P hh0 hk0 hβ0 hB hh hp hk hq hvar halg

/-- **Section 4.7, `0 < δ < s`** (Section `sec:d2-tangent-four-poles`): constant `B` and affine factors. This is
`disjoint_delta_small`. -/
theorem four_pole_compl_delta_small (D : Derivation C F F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hB : D (β ^ 2) = 0)
    (hh : D (D h) = 0) (hp : D (D (β ^ 2 / h)) = 0)
    (hk : D (D k) = 0) (hq : D (D (β ^ 2 / k)) = 0)
    (hvar : ¬(D h = 0 ∧ D k = 0)) : False :=
  disjoint_delta_small D hh0 hk0 hβ0 hB hh hp hk hq hvar

/-! ## `δ ≥ s` -/

omit [CharZero C] in
lemma aff_eq_mul_of_root {α γ x : C} (h : α * x + γ = 0) :
    aff α γ = (X - Polynomial.C x) * Polynomial.C α := by
  rw [aff_factor α γ x, vord_eq_one h, pow_one]
  unfold cof
  rw [ite_eq_left h]

/-- Affine data of the four limiting components `h, B/h, k, B/k`. -/
theorem affine_quadruple (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0) (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0) :
    ∃ a b c d a' b' c' d' : C, h = aeval P.ξ (aff a b) ∧ k = aeval P.ξ (aff c d) ∧
      β ^ 2 / h = aeval P.ξ (aff a' b') ∧ β ^ 2 / k = aeval P.ξ (aff c' d') ∧
      β ^ 2 = aeval P.ξ (aff a b * aff a' b') ∧ β ^ 2 = aeval P.ξ (aff c d * aff c' d') ∧
      (∀ x : C, (a * x + b) * (a' * x + b') = (c * x + d) * (c' * x + d')) ∧
      ¬(a = 0 ∧ b = 0) ∧ ¬(a' = 0 ∧ b' = 0) ∧ ¬(c = 0 ∧ d = 0) ∧ ¬(c' = 0 ∧ d' = 0) ∧
      P.d h = algebraMap C F a ∧ P.d k = algebraMap C F c ∧
      P.d (β ^ 2 / h) = algebraMap C F a' ∧ P.d (β ^ 2 / k) = algebraMap C F c' := by
  obtain ⟨a, b, e1⟩ := P.affine_of_dd_eq_zero hh
  obtain ⟨c, d, e2⟩ := P.affine_of_dd_eq_zero hk
  obtain ⟨a', b', e3⟩ := P.affine_of_dd_eq_zero hp
  obtain ⟨c', d', e4⟩ := P.affine_of_dd_eq_zero hq
  change h = aeval P.ξ (aff a b) at e1
  change k = aeval P.ξ (aff c d) at e2
  change β ^ 2 / h = aeval P.ξ (aff a' b') at e3
  change β ^ 2 / k = aeval P.ξ (aff c' d') at e4
  have f1 : β ^ 2 = aeval P.ξ (aff a b * aff a' b') := by
    rw [map_mul, ← e1, ← e3]; field_simp
  have f2 : β ^ 2 = aeval P.ξ (aff c d * aff c' d') := by
    rw [map_mul, ← e2, ← e4]; field_simp
  have hpoly : aff a b * aff a' b' = aff c d * aff c' d' := P.aeval_xi_injective (f1.symm.trans f2)
  have hb0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hder : ∀ α γ : C, P.d (aeval P.ξ (aff α γ)) = algebraMap C F α := by
    intro α γ
    rw [P.d_aeval]; simp [aff]
  refine ⟨a, b, c, d, a', b', c', d', e1, e2, e3, e4, f1, f2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := congrArg (eval x) hpoly
    simpa using this
  · rintro ⟨h1, h2⟩
    rw [h1, h2, aff_zero_zero, zero_mul, map_zero] at f1; exact hb0 f1
  · rintro ⟨h1, h2⟩
    rw [h1, h2, aff_zero_zero, mul_zero, map_zero] at f1; exact hb0 f1
  · rintro ⟨h1, h2⟩
    rw [h1, h2, aff_zero_zero, zero_mul, map_zero] at f2; exact hb0 f2
  · rintro ⟨h1, h2⟩
    rw [h1, h2, aff_zero_zero, mul_zero, map_zero] at f2; exact hb0 f2
  · rw [e1]; exact hder a b
  · rw [e2]; exact hder c d
  · rw [e3]; exact hder a' b'
  · rw [e4]; exact hder c' d'

/-- **Section 4.7, `δ ≥ s`, both binaries polar in the same circular component**
(Section `sec:d2-tangent-four-poles`). All four limiting components `h, k, B/h, B/k` are affine in `ξ`, the
ratio `h/k` varies (curve in the projective distance image), the four leading crossing squares are
`γ σᵢ (h + σⱼ k)`, the order-`s` potential comparison is `(U β³)''' = λ β⁻³ B'` with `U ≠ 0`, and at
finite points with `B ≠ 0` the order-`s+n` comparison is holomorphic (`hY`). Impossible. -/
theorem four_pole_compl_same_axis (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hvar : P.d (h / k) ≠ 0)
    (γ : C) (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 = algebraMap C F (γ * sg i) * (h + algebraMap C F (sg j) * k))
    (U lam : C) (hU : U ≠ 0)
    (hthird0 : P.d (P.d (P.d (β ^ 3 * algebraMap C F U))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2))
    (hY : ∀ (BP : C[X]) (x₀ : C), β ^ 2 = aeval P.ξ BP → BP.eval x₀ ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (∑ i, ∑ j, P.d (P.d (P.d (β ^ 3 * (ρ i j)⁻¹)))) ≤ 1) :
    False := by
  obtain ⟨a, b, c, d, a', b', c', d', e1, e2, e3, e4, f1, f2, hev, hhP, hpP, hkP, hqP,
    dh, dk, dp, dq⟩ := affine_quadruple P hh0 hk0 hβ0 hh hp hk hq
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hinj := (algebraMap C F).injective
  -- `B` is affine
  have hprod_h : β ^ 2 = h * (β ^ 2 / h) := by field_simp
  have hprod_k : β ^ 2 = k * (β ^ 2 / k) := by field_simp
  have hB3 : P.d (P.d (P.d (β ^ 2))) = 0 := by
    rw [hprod_h, DimTwoTan.derivation_three_mul, hh, hp]; simp
  have hB2 := dd_sq_eq_zero_of_third P.d hβ0 hB3 hU hthird0
  have haa : a * a' = 0 := by
    have h1 := hB2
    rw [hprod_h, DimTwoTan.derivation_two_mul, hh, hp, dh, dp] at h1
    have h3 : algebraMap C F (a * a') = 0 := by
      rw [map_mul]
      have : 2 * (algebraMap C F a * algebraMap C F a') = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left h2F
    exact hinj (by rw [h3, map_zero])
  have hcc : c * c' = 0 := by
    have h1 := hB2
    rw [hprod_k, DimTwoTan.derivation_two_mul, hk, hq, dk, dq] at h1
    have h3 : algebraMap C F (c * c') = 0 := by
      rw [map_mul]
      have : 2 * (algebraMap C F c * algebraMap C F c') = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left h2F
    exact hinj (by rw [h3, map_zero])
  have hconst : ∀ γ' : C, aeval P.ξ (aff 0 γ') = algebraMap C F γ' := by
    intro γ'; rw [aeval_aff]; simp
  have e0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
  have e1' : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hhP ⟨ha, hb⟩
    have h_c : h = algebraMap C F b := by rw [e1, ha]; exact hconst b
    by_cases hc : c = 0
    · -- both constant
      have hd : d ≠ 0 := fun hd => hkP ⟨hc, hd⟩
      have k_c : k = algebraMap C F d := by rw [e2, hc]; exact hconst d
      apply hvar
      rw [h_c, k_c, ← map_div₀]; exact P.d_algebraMap _
    · -- `h` constant, `k` proportional to `B`
      have hc' : c' = 0 := (mul_eq_zero.mp hcc).resolve_left hc
      have hd' : d' ≠ 0 := fun hd' => hqP ⟨hc', hd'⟩
      set x₀ : C := (-b - d) / c with hx₀
      have hx : c * x₀ + d = -b := by rw [hx₀]; field_simp; ring
      have hB₀ : (aff c d * aff c' d').eval x₀ ≠ 0 := by
        rw [eval_mul, eval_aff, eval_aff, hx, hc', zero_mul, zero_add]
        exact mul_ne_zero (neg_ne_zero.mpr hb) hd'
      obtain ⟨pt, hpt⟩ := hY _ x₀ f2 hB₀
      refine opposite_pair_core P f2 hB₀ γ ρ hρ0 (fun j => aff (sg j * c) (b + sg j * d)) ?_ 0
        (Polynomial.C (sg 0 * c)) ?_ ?_ ?_ pt hpt
      · intro i j
        rw [hρ, h_c, e2]
        simp only [map_mul, map_add, aeval_C, aeval_aff]; ring
      · exact aff_eq_mul_of_root (by rw [e0]; linear_combination hx)
      · rw [eval_C, e0, one_mul]; exact hc
      · intro j hj
        have : j = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) j hj
        rw [this, eval_aff, e1']
        intro h0
        exact hb (by linear_combination (1 / 2 : C) * h0 + (1 / 2 : C) * hx)
  · have ha' : a' = 0 := (mul_eq_zero.mp haa).resolve_left ha
    have hb' : b' ≠ 0 := fun hb' => hpP ⟨ha', hb'⟩
    by_cases hc : c = 0
    · -- `k` constant, `h` proportional to `B`
      have hd : d ≠ 0 := fun hd => hkP ⟨hc, hd⟩
      have k_c : k = algebraMap C F d := by rw [e2, hc]; exact hconst d
      set x₀ : C := (-b - d) / a with hx₀
      have hx : a * x₀ + b = -d := by rw [hx₀]; field_simp; ring
      have hB₀ : (aff a b * aff a' b').eval x₀ ≠ 0 := by
        rw [eval_mul, eval_aff, eval_aff, hx, ha', zero_mul, zero_add]
        exact mul_ne_zero (neg_ne_zero.mpr hd) hb'
      obtain ⟨pt, hpt⟩ := hY _ x₀ f1 hB₀
      refine opposite_pair_core P f1 hB₀ γ ρ hρ0 (fun j => aff a (b + sg j * d)) ?_ 0
        (Polynomial.C a) ?_ ?_ ?_ pt hpt
      · intro i j
        rw [hρ, k_c, e1]
        simp only [map_mul, map_add, aeval_C, aeval_aff]; ring
      · exact aff_eq_mul_of_root (by rw [e0]; linear_combination hx)
      · rw [eval_C]; exact ha
      · intro j hj
        have : j = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) j hj
        rw [this, eval_aff, e1']
        intro h0
        exact hd (by linear_combination (-1 / 2 : C) * h0 + (1 / 2 : C) * hx)
    · -- both proportional to `B`
      have hc' : c' = 0 := (mul_eq_zero.mp hcc).resolve_left hc
      have hd' : d' ≠ 0 := fun hd' => hqP ⟨hc', hd'⟩
      have p_c : β ^ 2 / h = algebraMap C F b' := by rw [e3, ha']; exact hconst b'
      have q_c : β ^ 2 / k = algebraMap C F d' := by rw [e4, hc']; exact hconst d'
      have hb'F : algebraMap C F b' ≠ 0 := (_root_.map_ne_zero _).mpr hb'
      apply hvar
      have : h / k = algebraMap C F (d' / b') := by
        rw [map_div₀, ← p_c, ← q_c]; field_simp
      rw [this]; exact P.d_algebraMap _

/-- **Section 4.7, `δ ≥ s`, a polar binary with a bounded companion** (Section `sec:d2-tangent-four-poles`).
`h` is the leading polar component of one binary, `k` the finite leading component of the other in
the opposite circular axis; `k` varies, the four leading crossing squares are
`γ σᵢ h (1 + σⱼ k/2)`. At one of the points `k = ±2` (where `B, h ≠ 0`) two crossing squares
vanish with opposite coefficients: impossible by the order-`s+n` comparison `hY`. -/
theorem four_pole_compl_bounded (P : FlowCoeff C F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hvar : P.d k ≠ 0)
    (γ : C) (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 =
      algebraMap C F (γ * sg i) * h * (1 + algebraMap C F (sg j) * k / 2))
    (hY : ∀ (BP : C[X]) (x₀ : C), β ^ 2 = aeval P.ξ BP → BP.eval x₀ ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (∑ i, ∑ j, P.d (P.d (P.d (β ^ 3 * (ρ i j)⁻¹)))) ≤ 1) :
    False := by
  obtain ⟨a, b, c, d, a', b', c', d', e1, e2, e3, e4, f1, f2, hev, hhP, hpP, hkP, hqP,
    dh, dk, dp, dq⟩ := affine_quadruple P hh0 hk0 hβ0 hh hp hk hq
  have hc : c ≠ 0 := by
    intro hc; apply hvar; rw [dk, hc, map_zero]
  set y : Fin 2 → C := fun s => (-2 * sg s - d) / c with hy
  have hyv : ∀ s, c * y s + d = -2 * sg s := by intro s; simp only [hy]; field_simp; ring
  have hy01 : y 0 ≠ y 1 := by
    intro h01
    have h0 := hyv 0
    rw [h01, hyv 1] at h0
    have : (0 : Fin 2) = 1 := sg_inj (C := C) (by linear_combination (1 / 2 : C) * h0)
    exact absurd this (by decide)
  clear_value y
  obtain ⟨s, hs⟩ : ∃ s, c' * y s + d' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hqP (two_roots_aff hy01 (hcon 0) (hcon 1))
  set x₀ := y s with hx₀
  have hx : c * x₀ + d = -2 * sg s := hyv s
  have hkx : c * x₀ + d ≠ 0 := by
    rw [hx]; exact mul_ne_zero (by norm_num) (sg_ne_zero s)
  have hBne : (a * x₀ + b) * (a' * x₀ + b') ≠ 0 := by
    rw [hev]; exact mul_ne_zero hkx hs
  have hhx : a * x₀ + b ≠ 0 := left_ne_zero_of_mul hBne
  have hB₀ : (aff a b * aff a' b').eval x₀ ≠ 0 := by
    rw [eval_mul, eval_aff, eval_aff]; exact hBne
  obtain ⟨pt, hpt⟩ := hY _ x₀ f1 hB₀
  refine opposite_pair_core P f1 hB₀ γ ρ hρ0
    (fun j => aff a b * aff (sg j * c / 2) (1 + sg j * d / 2)) ?_ s
    (aff a b * Polynomial.C (sg s * c / 2)) ?_ ?_ ?_ pt hpt
  · intro i j
    rw [hρ, e1, e2]
    simp only [map_mul, map_add, aeval_C, aeval_aff, map_div₀, map_one, map_ofNat]; ring
  · show aff a b * aff (sg s * c / 2) (1 + sg s * d / 2) = _
    rw [aff_eq_mul_of_root (x := x₀) (α := sg s * c / 2) (γ := 1 + sg s * d / 2)
      (by linear_combination (sg s / 2) * hx - sg_sq (C := C) s)]
    ring
  · rw [eval_mul, eval_aff, eval_C]
    exact mul_ne_zero hhx (div_ne_zero (mul_ne_zero (sg_ne_zero s) hc) two_ne_zero)
  · intro j hj
    rw [eval_mul, eval_aff, eval_aff, sg_of_ne hj]
    refine mul_ne_zero hhx ?_
    intro h0
    have : (2 : C) = 0 := by linear_combination h0 + (sg s / 2) * hx - sg_sq (C := C) s
    exact two_ne_zero this

end

end DimTwoTangent
end Saari.EqualMass
