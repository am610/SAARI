import Saari.EqualMassDimTwo.TangentAdjacent

/-!
# Equal-Mass (`no_dim_two`): disjoint binary with one true pair, `δ ≥ n` (`0 sorry`)

`saari_equal_mass.tex` Section 4.4 (`sec:d2-tangent-mixed`), the part `δ ≥ n` (`δ = 0` and `0 < δ < n` are
`disjoint_delta_zero`, `disjoint_delta_small` of `Saari.EqualMassDimTwo.TangentDisjoint`), at the level of the
leading flow-box coefficients. Notation of the TeX: `h` the nonvanishing component of the nontrue
pair in the frame `W = (1, 1)`, `B = β²` the common divided squared length, exterior squares
`1 ± h/2`, each occurring twice (`ρ s j`, `s` the sign, `j` the true body).

* `truepair_candidate` (Section `sec:d2-tangent-mixed`): affine components and
  `(β³ (U - U_ext))''' = λ β⁻³ B'` force `U_ext = 0` (square classes of `1 ± h/2` over `C(ξ, √B)`),
  `B` affine, `λ ≠ 0` (so `δ = n`, `m = 2n`) and `3 U (B')² = -8 λ` (TeX: `(B')² = -16/(3U)`, `λ = 2`).
* `FlowPoint.half_pole_false`, `truepair_order_e_false` (Section `sec:d2-tangent-mixed`): the order-`e` exterior
  coefficient `κ (A + D_s C) / D_s^{3/2} + (holomorphic)` cannot have an integral third derivative
  (after multiplication by `β³`) at the point `D_s = 0`. The holomorphy inputs (Section `sec:d2-tangent-mixed`) are
  explicit hypotheses.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

noncomputable section

/-! ## Polynomial helpers -/

/-- An element of `C(ξ)` whose square is a polynomial with a root of odd multiplicity. -/
theorem not_sq_of_odd_root (P : FlowCoeff C F) {R : C[X]} {r : C}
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
lemma rootMultiplicity_aff_root {a b r : C} (ha : a ≠ 0) (hr : a * r + b = 0) :
    (aff a b).rootMultiplicity r = 1 := by
  have e : aff a b = Polynomial.C a * (X - Polynomial.C r) := by
    have hb : b = -(a * r) := by linear_combination hr
    rw [hb]; simp only [aff, map_neg, map_mul]; ring
  have hne : Polynomial.C a * (X - Polynomial.C r) ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (X_sub_C_ne_zero r)
  rw [e, rootMultiplicity_mul hne, rootMultiplicity_C, rootMultiplicity_X_sub_C_self]

omit [CharZero C] in
lemma rootMultiplicity_aff_ne {a b r : C} (hr : a * r + b ≠ 0) :
    (aff a b).rootMultiplicity r = 0 :=
  rootMultiplicity_eq_zero (by simpa [IsRoot.def] using hr)

omit [CharZero C] in
lemma aff_ne_zero_of_eval {a b r : C} (hr : a * r + b ≠ 0) : aff a b ≠ 0 := by
  intro h0
  apply hr
  have := congrArg (eval r) h0
  simpa using this

/-- A function with vanishing third derivative is a polynomial in `ξ`. -/
theorem FlowCoeff.exists_poly_of_d3 (P : FlowCoeff C F) {G : F} (h : P.d (P.d (P.d G)) = 0) :
    ∃ Q : C[X], G = aeval P.ξ Q := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨a, b, e⟩ := P.exists_aff h
  rw [aeval_aff] at e
  have h2 : P.d (G - (algebraMap C F (a / 2) * (P.ξ * P.ξ) + algebraMap C F b * P.ξ)) = 0 := by
    have ea : algebraMap C F a = 2 * algebraMap C F (a / 2) := by
      rw [← map_ofNat (algebraMap C F) 2, ← map_mul]; congr 1; ring
    rw [map_sub, e, ea]
    simp only [map_add, P.d.leibniz, P.d_ξ, P.d_algebraMap, smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ := P.const _ h2
  refine ⟨Polynomial.C (a / 2) * (X * X) + Polynomial.C b * X + Polynomial.C c, ?_⟩
  simp only [map_add, map_mul, aeval_C, aeval_X]
  rw [hc]; ring

/-! ## The candidate `δ = n` (Section `sec:d2-tangent-mixed`) -/

/-- `(β³)''' = (9/4 B' B'' / B - 3/8 B'³ / B²) β` when `B''' = 0`, `B = β²`. -/
private lemma d3_beta_cube (D : Derivation C F F) {β : F} (hβ0 : β ≠ 0)
    (hB3 : D (D (D (β ^ 2))) = 0) :
    D (D (D (β ^ 2 * β))) =
      (9 / 4 * D (β ^ 2) * D (D (β ^ 2)) * (β ^ 2)⁻¹
        - 3 / 8 * (D (β ^ 2) * D (β ^ 2) * D (β ^ 2)) * ((β ^ 2)⁻¹ * (β ^ 2)⁻¹)) * β := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨B, hB⟩ : ∃ B, B = β ^ 2 := ⟨_, rfl⟩
  rw [← hB] at hB3 ⊢
  have hB0 : B ≠ 0 := by rw [hB]; exact pow_ne_zero 2 hβ0
  have hdβ : D β = D B / (2 * B) * β := by
    have h1 : D B = 2 * β * D β := by
      rw [hB, pow_two, D.leibniz]; simp only [smul_eq_mul]; ring
    rw [h1, hB]; field_simp
  have step : ∀ g : F, D (g * β) = (D g + g * D B / (2 * B)) * β := by
    intro g
    rw [D.leibniz]
    simp only [smul_eq_mul]
    conv_lhs => rw [hdβ]
    ring
  have dq : ∀ q : ℚ, D (algebraMap ℚ F q) = 0 := by
    intro q
    have : algebraMap ℚ F q = algebraMap C F (algebraMap ℚ C q) := by
      rw [← IsScalarTower.algebraMap_apply]
    rw [this]; exact D.map_algebraMap _
  have d32 : D (3 / 2 : F) = 0 := by
    have : (3 / 2 : F) = algebraMap C F (3 / 2) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have d34 : D (3 / 4 : F) = 0 := by
    have : (3 / 4 : F) = algebraMap C F (3 / 4) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact D.map_algebraMap _
  have E1 : D (B * β) = (3 / 2 * D B) * β := by rw [step]; field_simp; ring
  have E2 : D ((3 / 2 * D B) * β) = (3 / 2 * D (D B) + 3 / 4 * (D B * D B) * B⁻¹) * β := by
    rw [step, D.leibniz, d32]; simp only [smul_eq_mul]; field_simp; ring
  have E3 : D ((3 / 2 * D (D B) + 3 / 4 * (D B * D B) * B⁻¹) * β) =
      (9 / 4 * D B * D (D B) * B⁻¹ - 3 / 8 * (D B * D B * D B) * (B⁻¹ * B⁻¹)) * β := by
    rw [step, map_add, D.leibniz, D.leibniz, D.leibniz, D.leibniz, D.leibniz_inv, hB3, d32, d34]
    simp only [smul_eq_mul]; field_simp; ring
  rw [E1, E2, E3]

/-- **Section 4.4, `δ ≥ n`: the candidate** (Section `sec:d2-tangent-mixed`). `h` (nonconstant) and `B/h` are affine
in the fast time, the four exterior squares are `1 ± h/2` (each twice), `U ≠ 0`, and the potential
equation gives `(β³ (U - U_ext))''' = λ β⁻³ B'` (`λ = 2` for `δ = n`, `λ = 0` for `δ > n`, in the
normalization of `disjoint_opposite_axes`). Then the exterior potential cancels in each sign class
(`c₊ = c₋ = 0`), `B` is affine, `λ ≠ 0` and `3 U (B')² = -8 λ`. -/
theorem truepair_candidate (P : FlowCoeff C F) {h β : F} (hh0 : h ≠ 0) (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0) (hdh : P.d h ≠ 0)
    (ρ : Fin 2 → Fin 2 → F) (hρ0 : ∀ i j, ρ i j ≠ 0)
    (hρ : ∀ i j, ρ i j ^ 2 = 1 + algebraMap C F (sg i) * h / 2)
    (U lam : C) (hU : U ≠ 0)
    (hthird : P.d (P.d (P.d (β ^ 3 * (algebraMap C F U - ∑ i, ∑ j, (ρ i j)⁻¹)))) =
      algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2)) :
    (∀ i, ∑ j, (ρ i j)⁻¹ = 0) ∧ P.d (P.d (β ^ 2)) = 0 ∧ lam ≠ 0 ∧
      3 * algebraMap C F U * P.d (β ^ 2) ^ 2 = -8 * algebraMap C F lam := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hB0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  obtain ⟨a, b, eh⟩ := P.exists_aff hh
  obtain ⟨p1, p0, ep⟩ := P.exists_aff hp
  have ha : a ≠ 0 := by
    rintro rfl
    apply hdh; rw [eh, P.d_aeval_aff, map_zero]
  have hβP : β ^ 2 = aeval P.ξ (aff a b * aff p1 p0) := by
    rw [map_mul, ← eh, ← ep]; field_simp
  have hBP0 : aff a b * aff p1 p0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hβP; exact hB0 hβP
  have hp' : ¬(p1 = 0 ∧ p0 = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hBP0; rw [aff_zero_zero, mul_zero]
  have hD3B : P.d (P.d (P.d (β ^ 2))) = 0 := by
    have e : β ^ 2 = h * (β ^ 2 / h) := by field_simp
    rw [e, DimTwoTan.derivation_three_mul, hh, hp]; simp
  -- the two exterior squares as polynomials
  have hD : ∀ i : Fin 2, 1 + algebraMap C F (sg i) * h / 2 =
      aeval P.ξ (aff (sg i * a / 2) (1 + sg i * b / 2)) := by
    intro i
    rw [eh, aeval_aff, aeval_aff]
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat]; ring
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → C, ∀ i, a * t i + b = -2 * sg i :=
    ⟨fun i => (-2 * sg i - b) / a, fun i => by field_simp; ring⟩
  have hDt : ∀ i, sg i * a / 2 * t i + (1 + sg i * b / 2) = 0 := by
    intro i
    have := sg_sq (C := C) i
    linear_combination (sg i / 2) * ht i - this
  have hDa : ∀ i : Fin 2, (sg i : C) * a / 2 ≠ 0 := fun i =>
    div_ne_zero (mul_ne_zero (sg_ne_zero i) ha) two_ne_zero
  obtain ⟨K, hK⟩ : ∃ K, K = IntermediateField.adjoin C {P.ξ} := ⟨_, rfl⟩
  have hcl : ∀ x ∈ K, P.d x ∈ K := by rw [hK]; exact adjoin_xi_d_mem P
  have hpK : ∀ p : C[X], aeval P.ξ p ∈ K := by rw [hK]; exact aeval_mem_adjoin_xi P
  have hcK : ∀ c : C, algebraMap C F c ∈ K := K.algebraMap_mem
  have hBK : β ^ 2 ∈ K := by rw [hβP]; exact hpK _
  have hDK : ∀ i j, ρ i j ^ 2 ∈ K := by intro i j; rw [hρ, hD]; exact hpK _
  -- the sign classes
  have hγ : ∀ i, ∃ γ : C, (γ = 0 ∨ γ = 2) ∧ ∑ j, (ρ i j)⁻¹ = algebraMap C F γ * (ρ i 0)⁻¹ := by
    intro i
    rw [Fin.sum_univ_two]
    have hq : (ρ i 1 - ρ i 0) * (ρ i 1 + ρ i 0) = 0 := by
      have e0 := hρ i 0
      have e1 := hρ i 1
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hq with h1 | h1
    · refine ⟨2, Or.inr rfl, ?_⟩
      have : ρ i 1 = ρ i 0 := by linear_combination h1
      rw [this, map_ofNat]; ring
    · refine ⟨0, Or.inl rfl, ?_⟩
      have : ρ i 1 = -ρ i 0 := by linear_combination h1
      rw [this, map_zero]; ring
  choose γ hγ01 hγs using hγ
  -- classes of `β / ρ`
  have hσ0 : ∀ i, β * (ρ i 0)⁻¹ ≠ 0 := fun i => mul_ne_zero hβ0 (inv_ne_zero (hρ0 i 0))
  have hσK : ∀ i, (β * (ρ i 0)⁻¹) ^ 2 ∈ K := by
    intro i
    rw [mul_pow, inv_pow]
    exact K.mul_mem hBK (K.inv_mem (hDK i 0))
  have hA : ∀ i, ∃ A ∈ K, P.d (P.d (P.d (β ^ 2 * (β * (ρ i 0)⁻¹)))) = A * (β * (ρ i 0)⁻¹) :=
    fun i => sqrt_class_d3 P.d K hcl (hσ0 i) (hσK i) hBK
  choose A hAK hA3 using hA
  obtain ⟨g3, hg3, eg3⟩ := sqrt_class_d3 P.d K hcl hβ0 hBK hBK
  have hsplit : β ^ 3 * (algebraMap C F U - ∑ i, ∑ j, (ρ i j)⁻¹) =
      algebraMap C F U * (β ^ 2 * β) - algebraMap C F (γ 0) * (β ^ 2 * (β * (ρ 0 0)⁻¹))
        - algebraMap C F (γ 1) * (β ^ 2 * (β * (ρ 1 0)⁻¹)) := by
    rw [Fin.sum_univ_two, hγs 0, hγs 1]; ring
  have key : (algebraMap C F U * g3 - algebraMap C F lam * ((β ^ 2)⁻¹ ^ 2 * P.d (β ^ 2))) * β =
      algebraMap C F (γ 0) * A 0 * (β * (ρ 0 0)⁻¹)
        + algebraMap C F (γ 1) * A 1 * (β * (ρ 1 0)⁻¹) := by
    have h3 := hthird
    rw [hsplit] at h3
    simp only [map_sub] at h3
    rw [d3_const_mul P.d (P.d_algebraMap U), d3_const_mul P.d (P.d_algebraMap (γ 0)),
      d3_const_mul P.d (P.d_algebraMap (γ 1)), eg3, hA3 0, hA3 1] at h3
    have e : algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2) =
        algebraMap C F lam * ((β ^ 2)⁻¹ ^ 2 * P.d (β ^ 2)) * β := by field_simp
    rw [e] at h3
    linear_combination h3
  obtain ⟨f, hf⟩ : ∃ f, f = algebraMap C F U * g3
      - algebraMap C F lam * ((β ^ 2)⁻¹ ^ 2 * P.d (β ^ 2)) := ⟨_, rfl⟩
  have hfK : f ∈ K := by
    rw [hf]
    exact K.sub_mem (K.mul_mem (hcK _) hg3)
      (K.mul_mem (hcK _) (K.mul_mem (pow_mem (K.inv_mem hBK) 2) (hcl _ hBK)))
  obtain ⟨α, hα⟩ : ∃ α : Fin 2 → F, ∀ i, α i = algebraMap C F (γ i) * A i :=
    ⟨fun i => algebraMap C F (γ i) * A i, fun _ => rfl⟩
  have hαK : ∀ i, α i ∈ K := fun i => by rw [hα]; exact K.mul_mem (hcK _) (hAK i)
  rw [← hf, ← hα 0, ← hα 1] at key
  have key2 : f * (ρ 0 0 * ρ 1 0) = α 0 * ρ 1 0 + α 1 * ρ 0 0 := by
    apply mul_left_cancel₀ hβ0
    have e : β * (α 0 * ρ 1 0 + α 1 * ρ 0 0) =
        (α 0 * (β * (ρ 0 0)⁻¹) + α 1 * (β * (ρ 1 0)⁻¹)) * (ρ 0 0 * ρ 1 0) := by
      have := hρ0 0 0; have := hρ0 1 0; field_simp
    rw [e, ← key]; ring
  have hodd : ∀ i : Fin 2, Odd ((aff (sg i * a / 2) (1 + sg i * b / 2)).rootMultiplicity (t i)) :=
    fun i => by rw [rootMultiplicity_aff_root (hDa i) (hDt i)]; exact odd_one
  have hDne : ∀ i : Fin 2, aff (sg i * a / 2) (1 + sg i * b / 2) ≠ 0 := by
    intro i h0
    have := hρ i 0
    rw [hD, h0, map_zero] at this
    exact hρ0 i 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
  -- a single class cannot be rational
  have single : ∀ i, f * ρ i 0 = α i → α i = 0 := by
    intro i hi
    by_contra hne
    have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at hi; exact hne hi.symm
    have hm : ρ i 0 ∈ K := by
      have : ρ i 0 = α i / f := by rw [← hi]; field_simp
      rw [this]; exact K.div_mem (hαK i) hfK
    rw [hK] at hm
    exact not_sq_of_odd_root P (hodd i) (hDne i) hm (by rw [hρ, hD])
  have hα0 : α 0 = 0 ∧ α 1 = 0 := by
    by_cases h0 : α 0 = 0
    · refine ⟨h0, single 1 ?_⟩
      rw [h0, zero_mul, zero_add] at key2
      apply mul_left_cancel₀ (hρ0 0 0)
      linear_combination key2
    · by_cases h1 : α 1 = 0
      · exfalso
        apply h0
        apply single 0
        rw [h1, zero_mul, add_zero] at key2
        apply mul_left_cancel₀ (hρ0 1 0)
        linear_combination key2
      · exfalso
        have key3 : 2 * α 0 * α 1 * (ρ 0 0 * ρ 1 0) =
            f ^ 2 * (ρ 0 0 ^ 2 * ρ 1 0 ^ 2) - α 0 ^ 2 * ρ 1 0 ^ 2 - α 1 ^ 2 * ρ 0 0 ^ 2 := by
          linear_combination (-(f * (ρ 0 0 * ρ 1 0)) - (α 0 * ρ 1 0 + α 1 * ρ 0 0)) * key2
        have h2K : (2 : F) ∈ K := by rw [← map_ofNat (algebraMap C F) 2]; exact hcK _
        have hmem : 2 * α 0 * α 1 * (ρ 0 0 * ρ 1 0) ∈ K := by
          rw [key3]
          exact K.sub_mem (K.sub_mem (K.mul_mem (pow_mem hfK 2) (K.mul_mem (hDK 0 0) (hDK 1 0)))
            (K.mul_mem (pow_mem (hαK 0) 2) (hDK 1 0))) (K.mul_mem (pow_mem (hαK 1) 2) (hDK 0 0))
        have hne : 2 * α 0 * α 1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h0) h1
        have hm : ρ 0 0 * ρ 1 0 ∈ K := by
          have : ρ 0 0 * ρ 1 0 = (2 * α 0 * α 1 * (ρ 0 0 * ρ 1 0)) / (2 * α 0 * α 1) := by
            field_simp
          rw [this]
          exact K.div_mem hmem (K.mul_mem (K.mul_mem h2K (hαK 0)) (hαK 1))
        rw [hK] at hm
        have hne01 : a * t 0 + b ≠ a * t 1 + b := by
          rw [ht 0, ht 1]
          intro h
          have : (0 : Fin 2) = 1 := sg_inj (C := C) (by linear_combination (-1 / 2 : C) * h)
          exact absurd this (by decide)
        have hnr : sg (1 : Fin 2) * a / 2 * t 0 + (1 + sg (1 : Fin 2) * b / 2) ≠ 0 := by
          intro h
          apply hne01
          have h1 := hDt 1
          have : sg (1 : Fin 2) * a / 2 * (t 0 - t 1) = 0 := by linear_combination h - h1
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h (hDa 1)
          · rw [sub_eq_zero.mp h]
        refine not_sq_of_odd_root P (R := aff (sg 0 * a / 2) (1 + sg 0 * b / 2) *
          aff (sg 1 * a / 2) (1 + sg 1 * b / 2)) (r := t 0) ?_ (mul_ne_zero (hDne 0) (hDne 1)) hm ?_
        · rw [rootMultiplicity_mul (mul_ne_zero (hDne 0) (hDne 1)),
            rootMultiplicity_aff_root (hDa 0) (hDt 0), rootMultiplicity_aff_ne hnr]
          exact odd_one
        · rw [mul_pow, hρ, hρ, hD, hD, map_mul]
  -- an active class is impossible
  have hγ0 : ∀ i, α i = 0 → γ i = 0 := by
    intro i hαi
    rcases hγ01 i with h0 | h2
    · exact h0
    · exfalso
      rw [hα, h2] at hαi
      have hAi : A i = 0 := by
        rcases mul_eq_zero.mp hαi with h | h
        · rw [map_ofNat] at h; exact absurd h two_ne_zero
        · exact h
      have h3 := hA3 i
      rw [hAi, zero_mul] at h3
      obtain ⟨Q, hQ⟩ := P.exists_poly_of_d3 h3
      have hQ0 : Q ≠ 0 := by
        rintro rfl
        rw [map_zero] at hQ
        exact mul_ne_zero hB0 (hσ0 i) hQ
      have E : Q ^ 2 * aff (sg i * a / 2) (1 + sg i * b / 2) = (aff a b * aff p1 p0) ^ 3 := by
        apply P.aeval_xi_injective
        rw [map_mul, map_pow, map_pow, ← hQ, ← hD, ← hρ i 0, ← hβP]
        have := hρ0 i 0; field_simp
      have hE0 : Q ^ 2 * aff (sg i * a / 2) (1 + sg i * b / 2) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hQ0) (hDne i)
      have hm : ∀ r : C, 2 * Q.rootMultiplicity r +
          (aff (sg i * a / 2) (1 + sg i * b / 2)).rootMultiplicity r =
          3 * ((aff a b).rootMultiplicity r + (aff p1 p0).rootMultiplicity r) := by
        intro r
        have h1 := congrArg (rootMultiplicity r) E
        rw [rootMultiplicity_mul hE0, DimTwoTan.rootMultiplicity_pow_eq hQ0,
          DimTwoTan.rootMultiplicity_pow_eq hBP0, rootMultiplicity_mul hBP0] at h1
        exact h1
      have hpne : aff p1 p0 ≠ 0 := right_ne_zero_of_mul hBP0
      have hroot : ∀ r : C, (aff p1 p0).rootMultiplicity r ≠ 0 → p1 * r + p0 = 0 := by
        intro r hr
        have := (rootMultiplicity_pos hpne).mp (Nat.pos_of_ne_zero hr)
        simpa [IsRoot.def] using this
      -- at the exterior root
      have hti : a * t i + b ≠ 0 := by
        rw [ht i]; exact mul_ne_zero (by norm_num) (sg_ne_zero i)
      have r1 : p1 * t i + p0 = 0 := by
        apply hroot
        have := hm (t i)
        rw [rootMultiplicity_aff_root (hDa i) (hDt i), rootMultiplicity_aff_ne hti] at this
        omega
      -- at the root of `h`
      have hrh : a * (-b / a) + b = 0 := by field_simp; ring
      have hDrh : sg i * a / 2 * (-b / a) + (1 + sg i * b / 2) ≠ 0 := by
        have : sg i * a / 2 * (-b / a) + (1 + sg i * b / 2) = 1 := by field_simp; ring
        rw [this]; exact one_ne_zero
      have r2 : p1 * (-b / a) + p0 = 0 := by
        apply hroot
        have := hm (-b / a)
        rw [rootMultiplicity_aff_ne hDrh, rootMultiplicity_aff_root ha hrh] at this
        omega
      refine hp' (two_roots_aff (x := t i) (y := -b / a) ?_ r1 r2)
      intro h
      rw [h] at hti
      exact hti hrh
  have hsum0 : ∀ i, ∑ j, (ρ i j)⁻¹ = 0 := by
    intro i
    have hi : α i = 0 := by fin_cases i <;> [exact hα0.1; exact hα0.2]
    rw [hγs i, hγ0 i hi, map_zero, zero_mul]
  -- the polynomial equation for `B`
  obtain ⟨B, hB⟩ : ∃ B, B = β ^ 2 := ⟨_, rfl⟩
  have hdB : P.d B ≠ 0 := by
    intro h0
    apply hdh
    refine const_of_affine_mul_const P.d (g := B / h) (div_ne_zero (by rw [hB]; exact hB0) hh0) hh
      (by rw [hB]; exact hp) ?_
    rw [mul_div_cancel₀ _ hh0]; exact h0
  have hE : algebraMap C F U * (9 / 4 * B * P.d (P.d B) - 3 / 8 * (P.d B * P.d B)) =
      algebraMap C F lam := by
    have h3 := hthird
    have e0 : ∑ i, ∑ j, (ρ i j)⁻¹ = 0 := by
      rw [Fin.sum_univ_two, hsum0 0, hsum0 1, add_zero]
    have e1 : β ^ 3 * (algebraMap C F U - 0) = algebraMap C F U * (β ^ 2 * β) := by ring
    rw [e0, e1, d3_const_mul P.d (P.d_algebraMap U), d3_beta_cube P.d hβ0 hD3B, ← hB] at h3
    apply mul_left_cancel₀ hdB
    have hβ4 : β ^ 4 = B ^ 2 := by rw [hB]; ring
    have hB0' : B ≠ 0 := by rw [hB]; exact hB0
    have e2 : algebraMap C F lam * β⁻¹ ^ 3 * P.d B * β ^ 3 = algebraMap C F lam * P.d B := by
      field_simp
    have e3 : algebraMap C F U * ((9 / 4 * P.d B * P.d (P.d B) * B⁻¹
        - 3 / 8 * (P.d B * P.d B * P.d B) * (B⁻¹ * B⁻¹)) * β) * β ^ 3 =
        P.d B * (algebraMap C F U * (9 / 4 * B * P.d (P.d B) - 3 / 8 * (P.d B * P.d B))) := by
      have : β * β ^ 3 = B ^ 2 := by rw [← hβ4]; ring
      calc _ = algebraMap C F U * ((9 / 4 * P.d B * P.d (P.d B) * B⁻¹
            - 3 / 8 * (P.d B * P.d B * P.d B) * (B⁻¹ * B⁻¹))) * (β * β ^ 3) := by ring
        _ = _ := by rw [this]; field_simp
    rw [← e3, h3, e2]; ring
  rw [← hB] at hD3B
  have d94 : P.d (9 / 4 : F) = 0 := by
    have : (9 / 4 : F) = algebraMap C F (9 / 4) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact P.d.map_algebraMap _
  have d38 : P.d (3 / 8 : F) = 0 := by
    have : (3 / 8 : F) = algebraMap C F (3 / 8) := by rw [map_div₀, map_ofNat, map_ofNat]
    rw [this]; exact P.d.map_algebraMap _
  have hU' : algebraMap C F U ≠ 0 := (_root_.map_ne_zero _).mpr hU
  have hB2 : P.d (P.d B) = 0 := by
    have h1 := congrArg P.d hE
    simp only [P.d.leibniz, map_sub, smul_eq_mul, P.d_algebraMap, hD3B, d94, d38, mul_zero,
      add_zero] at h1
    have h2 : 3 / 2 * (algebraMap C F U * (P.d B * P.d (P.d B))) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hU')).resolve_left hdB
  have hfin : 3 * algebraMap C F U * P.d B ^ 2 = -8 * algebraMap C F lam := by
    rw [hB2] at hE
    linear_combination -8 * hE
  subst hB
  refine ⟨hsum0, hB2, ?_, hfin⟩
  rintro rfl
  rw [map_zero, mul_zero] at hfin
  have : algebraMap C F U * P.d (β ^ 2) ^ 2 = 0 := by linear_combination (1 / 3 : F) * hfin
  exact mul_ne_zero hU' (pow_ne_zero 2 hdB) this

/-! ## The order-`e` test of the candidate (Section `sec:d2-tangent-mixed`) -/

/-- A term `β³ N / σ^e` (`σ² = d₁ (ξ - x₀)`, `e > 0`, `β, N` holomorphic units at `x₀`) plus a
holomorphic remainder cannot have an integral third derivative at `x₀`. -/
theorem FlowPoint.half_pole_false {P : FlowCoeff C F} {x₀ : C} (pt : FlowPoint P x₀)
    {β σ N G₂ : F} {d1 : C} (e : ℕ) (he : 0 < e)
    (hβs : Sm pt.v P.d 3 β) (hβ1 : pt.v β = 1) (hd1 : d1 ≠ 0) (hσ0 : σ ≠ 0)
    (hσ : σ ^ 2 = algebraMap C F d1 * pt.t)
    (hNs : Sm pt.v P.d 3 N) (hN1 : pt.v N = 1) (hG : Sm pt.v P.d 3 G₂)
    (hY : pt.v (P.d (P.d (P.d (β ^ 3 * (N * (σ ^ e)⁻¹) + G₂)))) ≤ 1) : False := by
  have hN0 : N ≠ 0 := by
    intro h; rw [h, map_zero] at hN1; exact zero_ne_one hN1
  have hρ : (σ ^ e * N⁻¹) ^ 2 = pt.t ^ e * (algebraMap C F d1 ^ e * (N ^ 2)⁻¹) := by
    rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul, hσ, mul_pow, inv_pow]; ring
  have hρ0 : σ ^ e * N⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero e hσ0) (inv_ne_zero hN0)
  have hus : Sm pt.v P.d 3 (algebraMap C F d1 ^ e * (N ^ 2)⁻¹) :=
    (Sm.pow (Sm.const pt.v_const d1 3) pt.v_const e).mul
      ((Sm.pow hNs pt.v_const 2).inv (by rw [map_pow, hN1, one_pow]))
  have hu1 : pt.v (algebraMap C F d1 ^ e * (N ^ 2)⁻¹) = 1 := by
    rw [map_mul, map_pow, pt.v_const_eq_one hd1, one_pow, one_mul, map_inv₀, map_pow, hN1,
      one_pow, inv_one]
  obtain ⟨⟨w, hw, hE⟩, hval⟩ := pt.pole_term e hβs hβ1 hus hu1 hρ hρ0
  have hinv : (σ ^ e * N⁻¹)⁻¹ = N * (σ ^ e)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  rw [hinv] at hE hval
  obtain ⟨M, hM⟩ : ∃ M, M = β ^ 3 * (N * (σ ^ e)⁻¹) := ⟨_, rfl⟩
  rw [← hM] at hE hval hY
  have hY' : pt.v (P.d (P.d (P.d M))) ≤ 1 := by
    have e1 : P.d (P.d (P.d M)) = P.d (P.d (P.d (M + G₂))) - P.d (P.d (P.d G₂)) := by
      simp only [map_add]; ring
    rw [e1]
    exact pt.v.map_sub_le hY hG.deriv.deriv.deriv.le_one
  have hc : pt.v (algebraMap C F (FlowPoint.poleConst e) + pt.t * w) = 1 := by
    have h1 : pt.v (algebraMap C F (FlowPoint.poleConst e)) = 1 :=
      pt.v_const_eq_one (FlowPoint.poleConst_ne_zero he)
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact pt.v_t_mul_lt hw), h1]
  have hlt : pt.v M < 1 := by
    have h2 := congrArg pt.v hE
    rw [map_mul, map_mul, hc, one_mul, map_pow] at h2
    rw [← h2]
    exact mul_lt_one_of_lt_of_le (pow_lt_one' pt.v_t (by norm_num)) hY'
  have : pt.v M ^ 2 * pt.v pt.t ^ e < 1 :=
    mul_lt_one_of_lt_of_le (pow_lt_one' hlt (by norm_num)) (pow_le_one' pt.v_t.le e)
  rw [hval] at this
  exact lt_irrefl _ this

/-- **Section 4.4: the order-`e` exterior coefficient has a pole at `D_s = 0`** (Section `sec:d2-tangent-mixed`).
`pt` is the point of the flow box where the exterior square `D = D_s = 1 + s h/2` (affine,
nonconstant) vanishes, `σ = √D`, `β` is holomorphic and nonzero there (`B = β²` is proportional to
`h`), `A, C` are the order-`e` components of the true pair's circular difference (holomorphic at
the point; `A`, if present, is nonzero there, otherwise `C` is), `κ ≠ 0`, and `G₂` collects the
holomorphic part (the other nontrue body, `D_{-s} = 2`). Then `β³` times the order-`e` exterior
coefficient `κ (A + D C) / D^{3/2} + …` cannot have an integral third derivative, as the product
equation at order `n + e` requires. -/
theorem truepair_order_e_false {P : FlowCoeff C F} {t₀ : C} (pt : FlowPoint P t₀)
    {β σ A Cc D G₂ : F} {BP : C[X]} {d1 d0 κ : C}
    (hβ : β ^ 2 = aeval P.ξ BP) (hB₀ : BP.eval t₀ ≠ 0)
    (hd1 : d1 ≠ 0) (hroot : d1 * t₀ + d0 = 0) (hD : D = aeval P.ξ (aff d1 d0))
    (hσ : σ ^ 2 = D) (hσ0 : σ ≠ 0) (hκ : κ ≠ 0)
    (hAs : Sm pt.v P.d 3 A) (hCs : Sm pt.v P.d 3 Cc)
    (hAC : pt.v A = 1 ∨ (A = 0 ∧ pt.v Cc = 1)) (hG : Sm pt.v P.d 3 G₂)
    (hY : pt.v (P.d (P.d (P.d
      (β ^ 3 * (algebraMap C F κ * (A + D * Cc) * (σ ^ 3)⁻¹) + G₂)))) ≤ 1) : False := by
  obtain ⟨hβs, hβ1⟩ := pt.beta_sm hβ hB₀
  have hσt : σ ^ 2 = algebraMap C F d1 * pt.t := by
    have hd0 : d0 = -(d1 * t₀) := by linear_combination hroot
    rw [hσ, hD, aeval_aff, hd0]
    simp only [FlowPoint.t, map_neg, map_mul]; ring
  have hκs : Sm pt.v P.d 3 (algebraMap C F κ) := Sm.const pt.v_const κ 3
  have hκ1 := pt.v_const_eq_one hκ
  have hDs : Sm pt.v P.d 3 D := by rw [hD]; exact pt.sm_aeval _ 3
  have hDlt : pt.v D < 1 := by
    rw [hD]; exact pt.v_aeval_lt_one (by rw [eval_aff]; exact hroot)
  rcases hAC with hA1 | ⟨hA0, hC1⟩
  · refine pt.half_pole_false 3 (by norm_num) hβs hβ1 hd1 hσ0 hσt
      (hκs.mul (hAs.add (hDs.mul hCs))) ?_ hG hY
    have hlt : pt.v (D * Cc) < pt.v A := by
      rw [hA1, map_mul]; exact mul_lt_one_of_lt_of_le hDlt hCs.le_one
    rw [map_mul, hκ1, one_mul, Valuation.map_add_eq_of_lt_left _ hlt, hA1]
  · have e1 : algebraMap C F κ * (A + D * Cc) * (σ ^ 3)⁻¹ =
        algebraMap C F κ * Cc * (σ ^ 1)⁻¹ := by
      rw [hA0, ← hσ]; field_simp; ring
    rw [e1] at hY
    exact pt.half_pole_false 1 (by norm_num) hβs hβ1 hd1 hσ0 hσt (hκs.mul hCs)
      (by rw [map_mul, hκ1, one_mul, hC1]) hG hY

end

end DimTwoTangent
end Saari.EqualMass
