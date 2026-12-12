import Saari.EqualMassDimTwo.TangentCombined
import Saari.EqualMassDimTwo.TanAlgebra
import Saari.EqualMassDimTwo.TanPoly

/-!
# Equal-Mass (`no_dim_two`): a path of three zeros (Sections 4.14-4.15) (`0 sorry`)

`saari_equal_mass.tex` Section 4.14 (`sec:d2-tangent-path`) at the level of leading coefficients in a
flow box `P : FlowCoeff C F` (`d = ∂_ξ`). Notation of the TeX: `h` (constant), `p`, `k = p + b`
(`b ≠ 0` constant, `p` nonconstant affine) are the large differences; `B`, `R` leading divided
squares; `G = B^{3/2}/√R` (encoded by `G² R = B³`); `β² = B`.

Proved terminal cases (each concludes `False` from leading-coefficient identities):

* `path_adjacent_high` (Section `sec:d2-tangent-path`, `13,12` maximal, `j > ℓ`);
* `path_ends_low` (Section `sec:d2-tangent-path`, `j < ℓ` resp. `δ < ℓ`: a nonzero self derivative);
* `path_ends_crit` (Section `sec:d2-tangent-path`, both ends maximal, `j > 0`, `δ = ℓ`);
* `path_ends_high` (Section `sec:d2-tangent-path`, both ends maximal, `j > 0`, `δ > ℓ`);
* `path_equal_generic` (Section `sec:d2-tangent-path`, all orders equal, `δ > 2s`);
* `DimTwoTan.path_end_maxima_delta_zero` (Section `sec:d2-tangent-path`) is in `Saari.EqualMassDimTwo.TanAlgebra`.

`path_pattern_excluded` has exactly the shape of the hypothesis `hD` of `no_complementary_pole`.
It takes the series-level reduction `hred` (pattern `D` ⇒ one of the terminal cases `PathCase`)
and the exclusions that are NOT proved here as explicit named hypotheses:
`PathOpen.adjacentCritical` (equality `δ = 2s` in the adjacent comparison, Section 4.5),
`PathOpen.endsLog` (the logarithmic residue of `dξ/√B`), and
`PathOpen.critical` (the critical system of Section 4.15).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

section Path

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

namespace FlowCoeff

variable (P : FlowCoeff C F)

/-- `G''' = 0` iff `G` is a polynomial of degree `≤ 2` in `ξ`. -/
theorem quad_of_ddd_eq_zero {G : F} (h : P.d (P.d (P.d G)) = 0) :
    ∃ q : C[X], q.natDegree ≤ 2 ∧ G = aeval P.ξ q := by
  obtain ⟨a, b, hab⟩ := P.affine_of_dd_eq_zero (f := P.d G) h
  have hder : derivative (Polynomial.C (a / 2) * X ^ 2 + Polynomial.C b * X : C[X]) =
      Polynomial.C a * X + Polynomial.C b := by
    rw [derivative_add, derivative_C_mul_X_pow, derivative_C_mul, derivative_X]
    have : a / 2 * ((2 : ℕ) : C) = a := by push_cast; field_simp
    rw [this]; simp
  have h2 : P.d (G - aeval P.ξ (Polynomial.C (a / 2) * X ^ 2 + Polynomial.C b * X)) = 0 := by
    rw [map_sub, P.d_aeval, hder, hab, sub_self]
  obtain ⟨c, hc⟩ := P.const _ h2
  refine ⟨Polynomial.C (a / 2) * X ^ 2 + Polynomial.C b * X + Polynomial.C c, ?_, ?_⟩
  · compute_degree
  · rw [map_add (aeval P.ξ), aeval_C, hc]; ring

omit [CharZero C] in
/-- A nonconstant affine function is `s (ξ - x₀)` with `s ≠ 0`. -/
theorem exists_linear {p : F} (h1 : P.d p ≠ 0) (h2 : P.d (P.d p) = 0) :
    ∃ s x : C, s ≠ 0 ∧ p = aeval P.ξ (Polynomial.C s * (X - Polynomial.C x)) := by
  obtain ⟨a, b, hab⟩ := P.affine_of_dd_eq_zero h2
  have ha : a ≠ 0 := by
    rintro rfl
    apply h1
    rw [hab]; simp
  refine ⟨a, -b / a, ha, ?_⟩
  rw [hab]
  congr 1
  rw [mul_sub, ← Polynomial.C_mul]
  have : a * (-b / a) = -b := by field_simp
  rw [this, Polynomial.C_neg]; ring

/-- The frame of Section 4.14: `p = s (ξ - x)`, `k = p + b = s (ξ - y)` with `x ≠ y`. -/
theorem exists_frame {p k : F} {b : C} (hb : b ≠ 0) (h1 : P.d p ≠ 0) (h2 : P.d (P.d p) = 0)
    (hk : k = p + algebraMap C F b) :
    ∃ s x y : C, s ≠ 0 ∧ x ≠ y ∧ p = aeval P.ξ (Polynomial.C s * (X - Polynomial.C x)) ∧
      k = aeval P.ξ (Polynomial.C s * (X - Polynomial.C y)) := by
  obtain ⟨s, x, hs, hp⟩ := P.exists_linear h1 h2
  refine ⟨s, x, x - b / s, hs, ?_, hp, ?_⟩
  · intro h
    have : b / s = 0 := by linear_combination h
    rcases div_eq_zero_iff.mp this with h | h
    · exact hb h
    · exact hs h
  · rw [hk, hp]
    simp only [map_mul, map_sub, aeval_C, aeval_X, map_div₀]
    have hsF : algebraMap C F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
    field_simp
    ring

omit P in
theorem charZero (_P : FlowCoeff C F) : CharZero F :=
  charZero_of_injective_algebraMap (R := C) (algebraMap C F).injective

include P in
/-- A function with constant square is constant. -/
theorem const_of_sq {x : F} {a : C} (h : x ^ 2 = algebraMap C F a) :
    ∃ e : C, x = algebraMap C F e := by
  have := FlowCoeff.charZero P
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero]⟩
  · suffices hd : P.d x = 0 by
      obtain ⟨e, he⟩ := P.const x hd
      exact ⟨e, he.symm⟩
    have h' := congrArg P.d h
    rw [pow_two, P.d.leibniz, smul_eq_mul, P.d_algebraMap] at h'
    have : 2 * x * P.d x = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hx)
    · exact h1

end FlowCoeff

omit [CharZero C] in
/-- Logarithmic derivative of `G = B^{3/2}/√R`. -/
private lemma log_deriv_G (D : Derivation C F F) [CharZero F] {G B R : F} (hB : B ≠ 0) (hR : R ≠ 0)
    (hGR : G ^ 2 * R = B ^ 3) : D G = (3 / 2 * (D B / B) - 1 / 2 * (D R / R)) * G := by
  have hG : G ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hB (by rw [← hGR]; ring)
  have h := congrArg D hGR
  rw [D.leibniz, D.leibniz_pow, D.leibniz_pow, smul_eq_mul, smul_eq_mul] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul] at h
  have key : 2 * G * R * B * (D G - (3 / 2 * (D B / B) - 1 / 2 * (D R / R)) * G) = 0 := by
    field_simp
    linear_combination B * h - 3 * D B * hGR
  have hne : 2 * G * R * B ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hG) hR) hB
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

omit [CharZero C] in
/-- `G' = u G` gives `G''' = (u'' + 3 u u' + u³) G`. -/
private lemma third_of_log (D : Derivation C F F) {G u : F} (h : D G = u * G) :
    D (D (D G)) = (D (D u) + 3 * u * D u + u ^ 3) * G := by
  have h2 : D (D G) = (D u + u ^ 2) * G := by
    rw [h, D.leibniz, smul_eq_mul, smul_eq_mul, h]; ring
  rw [h2, D.leibniz, smul_eq_mul, smul_eq_mul, h, map_add, D.leibniz_pow, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

omit [CharZero C] in
/-- `d` preserves `C(ξ)`. -/
private lemma d_mem_adjoin (P : FlowCoeff C F) {x : F} (hx : x ∈ IntermediateField.adjoin C {P.ξ}) :
    P.d x ∈ IntermediateField.adjoin C {P.ξ} := by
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
private lemma aeval_mem_adjoin (P : FlowCoeff C F) (q : C[X]) :
    aeval P.ξ q ∈ IntermediateField.adjoin C {P.ξ} :=
  IntermediateField.algebra_adjoin_le_adjoin C _ (Polynomial.aeval_mem_adjoin_singleton C P.ξ)

/-- **Square-class comparison** (Section `sec:d2-tangent-path`). If `G = B^{3/2}/√R` with `B, R`
rational in `ξ` and `G''' = λ B' β⁻³` (`λ ≠ 0`, `B' ≠ 0`, `β² = B`), then `R` is a square in
`C(ξ)`: there are polynomials `N, D ≠ 0` with `N² R = D²`. -/
private lemma sqclass_core (P : FlowCoeff C F) {G B R β : F} {lam : C} (hlam : lam ≠ 0)
    (hBm : B ∈ IntermediateField.adjoin C {P.ξ}) (hRm : R ∈ IntermediateField.adjoin C {P.ξ})
    (hR : R ≠ 0) (hβ : β ^ 2 = B) (hdB : P.d B ≠ 0) (hGR : G ^ 2 * R = B ^ 3)
    (hthird : P.d (P.d (P.d G)) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B) :
    ∃ N D : C[X], aeval P.ξ D ≠ 0 ∧ aeval P.ξ N ^ 2 * R = aeval P.ξ D ^ 2 := by
  have := FlowCoeff.charZero P
  subst hβ
  set K0 := IntermediateField.adjoin C {P.ξ} with hK0
  have hB : β ^ 2 ≠ 0 := by
    intro h
    rw [h] at hdB
    exact hdB (map_zero _)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hB (by ring)
  have hlamF : algebraMap C F lam ≠ 0 := (_root_.map_ne_zero _).mpr hlam
  set u := 3 / 2 * (P.d (β ^ 2) / β ^ 2) - 1 / 2 * (P.d R / R) with hu
  have hum : u ∈ K0 := by
    have h32 : (3 / 2 : F) ∈ K0 := div_mem (ofNat_mem K0 3) (ofNat_mem K0 2)
    have h12 : (1 / 2 : F) ∈ K0 := div_mem (one_mem K0) (ofNat_mem K0 2)
    exact sub_mem (mul_mem h32 (div_mem (d_mem_adjoin P hBm) hBm))
      (mul_mem h12 (div_mem (d_mem_adjoin P hRm) hRm))
  have h1 : P.d G = u * G := log_deriv_G P.d hB hR hGR
  have h3 := third_of_log P.d h1
  set Q := P.d (P.d u) + 3 * u * P.d u + u ^ 3 with hQ
  have hQm : Q ∈ K0 :=
    add_mem (add_mem (d_mem_adjoin P (d_mem_adjoin P hum))
      (mul_mem (mul_mem (ofNat_mem K0 3) hum) (d_mem_adjoin P hum))) (pow_mem hum 3)
  have hQG : Q * G = algebraMap C F lam * β⁻¹ ^ 3 * P.d (β ^ 2) := by rw [← h3, hthird]
  have hQ0 : Q ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hQG
    exact mul_ne_zero (mul_ne_zero hlamF (pow_ne_zero 3 (inv_ne_zero hβ0))) hdB hQG.symm
  have hinv : β ^ 3 * β⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ0, one_pow]
  -- `w = G β³ / B³ ∈ C(ξ)`, `w² R = 1`
  set w := algebraMap C F lam * P.d (β ^ 2) / (Q * (β ^ 2) ^ 3) with hw
  have hwm : w ∈ K0 :=
    div_mem (mul_mem (K0.algebraMap_mem lam) (d_mem_adjoin P hBm)) (mul_mem hQm (pow_mem hBm 3))
  have hGβ : G * β ^ 3 = algebraMap C F lam * P.d (β ^ 2) / Q := by
    rw [eq_div_iff hQ0]
    linear_combination β ^ 3 * hQG + algebraMap C F lam * P.d (β ^ 2) * hinv
  have hwG : w * (β ^ 2) ^ 3 = G * β ^ 3 := by
    rw [hGβ, hw]; field_simp
  have e : (w * (β ^ 2) ^ 3) ^ 2 * R = (β ^ 2) ^ 6 := by
    rw [hwG]; linear_combination β ^ 6 * hGR
  have hw1 : w ^ 2 * R = 1 := by
    have : (β ^ 2) ^ 6 * (w ^ 2 * R - 1) = 0 := by linear_combination e
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 6 hB)
    linear_combination this
  obtain ⟨N, D, hND⟩ := (IntermediateField.mem_adjoin_simple_iff C w).mp hwm
  have hD0 : aeval P.ξ D ≠ 0 := by
    intro h
    rw [hND, h, div_zero] at hw1
    simp at hw1
  refine ⟨N, D, hD0, ?_⟩
  rw [hND, div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hD0)] at hw1
  exact hw1

/-! ## Terminal cases of Section 4.14 -/

/-- **Section `sec:d2-tangent-path`** (`13, 12` maximal, `j > ℓ`). `B = c p`, `R = k A` with `A` affine, and
the third derivative of `B^{3/2}/√R` vanishes: evaluation at the root of `k` is contradictory. -/
theorem path_adjacent_high (P : FlowCoeff C F) {p k A G : F} {c b : C} (hc : c ≠ 0) (hb : b ≠ 0)
    (hp1 : P.d p ≠ 0) (hp2 : P.d (P.d p) = 0) (hk : k = p + algebraMap C F b)
    (hA : P.d (P.d A) = 0) (hG : P.d (P.d (P.d G)) = 0)
    (hGR : G ^ 2 * (k * A) = (algebraMap C F c * p) ^ 3) : False := by
  obtain ⟨s, x, y, hs, hxy, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  obtain ⟨a1, a0, hAq⟩ := P.affine_of_dd_eq_zero hA
  obtain ⟨Gq, -, hGq⟩ := P.quad_of_ddd_eq_zero hG
  obtain ⟨pq, hpy, hpq⟩ : ∃ pq : C[X], pq.eval y ≠ 0 ∧ p = aeval P.ξ pq :=
    ⟨_, by
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      exact mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm hxy)), hpq⟩
  obtain ⟨kq, hky, hkq⟩ : ∃ kq : C[X], kq.eval y = 0 ∧ k = aeval P.ξ kq := ⟨_, by simp, hkq⟩
  obtain ⟨Aq, hAq⟩ : ∃ Aq : C[X], A = aeval P.ξ Aq := ⟨_, hAq⟩
  have hpoly : Gq ^ 2 * (kq * Aq) = (Polynomial.C c * pq) ^ 3 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, aeval_C, ← hGq, ← hkq, ← hAq, ← hpq]
    exact hGR
  have h := congrArg (eval y) hpoly
  simp only [eval_mul, eval_pow, eval_C, hky, zero_mul, mul_zero] at h
  exact pow_ne_zero 3 (mul_ne_zero hc hpy) h.symm

omit [CharZero C] in
/-- **Section `sec:d2-tangent-path`** (`j < ℓ`, resp. `δ < ℓ`): the nonzero self derivative
`λ B' β⁻³` cannot vanish. -/
theorem path_ends_low (P : FlowCoeff C F) {B β : F} {lam : C} (hlam : lam ≠ 0) (hβ : β ≠ 0)
    (hdB : P.d B ≠ 0) (h : algebraMap C F lam * β⁻¹ ^ 3 * P.d B = 0) : False :=
  mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hlam) (pow_ne_zero 3 (inv_ne_zero hβ))) hdB h

/-- **Section `sec:d2-tangent-path`** (both ends maximal, `j > 0`, `δ > ℓ`). `B = c p k`, `R` affine and
vanishing third derivative of `B^{3/2}/√R` contradict degrees. -/
theorem path_ends_high (P : FlowCoeff C F) {p k G R : F} {c b : C} (hc : c ≠ 0) (hb : b ≠ 0)
    (hp1 : P.d p ≠ 0) (hp2 : P.d (P.d p) = 0) (hk : k = p + algebraMap C F b)
    (hR : P.d (P.d R) = 0) (hG : P.d (P.d (P.d G)) = 0)
    (hGR : G ^ 2 * R = (algebraMap C F c * p * k) ^ 3) : False := by
  obtain ⟨s, x, y, hs, -, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  obtain ⟨a1, a0, hRq⟩ := P.affine_of_dd_eq_zero hR
  obtain ⟨Gq, hGdeg, hGq⟩ := P.quad_of_ddd_eq_zero hG
  obtain ⟨pq, hpd, hpq⟩ : ∃ pq : C[X], pq.natDegree = 1 ∧ p = aeval P.ξ pq :=
    ⟨_, by rw [natDegree_C_mul hs, natDegree_X_sub_C], hpq⟩
  obtain ⟨kq, hkd, hkq⟩ : ∃ kq : C[X], kq.natDegree = 1 ∧ k = aeval P.ξ kq :=
    ⟨_, by rw [natDegree_C_mul hs, natDegree_X_sub_C], hkq⟩
  have hp0 : pq ≠ 0 := by intro h; rw [h] at hpd; simp at hpd
  have hk0 : kq ≠ 0 := by intro h; rw [h] at hkd; simp at hkd
  have hpoly : Gq ^ 2 * (Polynomial.C a1 * X + Polynomial.C a0) =
      (Polynomial.C c * (pq * kq)) ^ 3 := by
    apply P.aeval_xi_injective
    rw [map_mul, map_pow, map_pow, map_mul, map_mul, aeval_C, ← hGq, ← hRq, ← hpq, ← hkq, hGR]
    ring
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow, natDegree_C_mul hc, natDegree_mul hp0 hk0, hpd, hkd] at hdeg
  have h1 := natDegree_mul_le (p := Gq ^ 2) (q := Polynomial.C a1 * X + Polynomial.C a0)
  have h2 := natDegree_pow_le (p := Gq) (n := 2)
  have h3 := natDegree_linear_le (a := a1) (b := a0)
  omega

/-- **Section `sec:d2-tangent-path`** (both ends maximal, `j > 0`, `δ = ℓ`). `B = c p k`, `R` affine,
`G = B^{3/2}/√R` and third derivative `λ B' B^{-3/2}` with `λ ≠ 0`. A nonconstant `R` gives distinct
square classes; a constant `R` would make `9 B B''/4 - 3 B'²/8` constant. -/
theorem path_ends_crit (P : FlowCoeff C F) {p k B β G R : F} {c b lam : C} (hc : c ≠ 0)
    (hb : b ≠ 0) (hlam : lam ≠ 0)
    (hp1 : P.d p ≠ 0) (hp2 : P.d (P.d p) = 0) (hk : k = p + algebraMap C F b)
    (hB : B = algebraMap C F c * p * k) (hβ : β ^ 2 = B) (hR : P.d (P.d R) = 0)
    (hGR : G ^ 2 * R = B ^ 3)
    (hthird : P.d (P.d (P.d G)) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B) : False := by
  have := FlowCoeff.charZero P
  have L : ∀ x y : F, P.d (x * y) = x * P.d y + y * P.d x := fun x y => by
    rw [P.d.leibniz, smul_eq_mul, smul_eq_mul]
  have d2 : P.d (2 : F) = 0 := by rw [← map_ofNat (algebraMap C F) 2]; exact P.d_algebraMap _
  have d3 : P.d (3 : F) = 0 := by rw [← map_ofNat (algebraMap C F) 3]; exact P.d_algebraMap _
  have d8 : P.d (8 : F) = 0 := by rw [← map_ofNat (algebraMap C F) 8]; exact P.d_algebraMap _
  have d18 : P.d (18 : F) = 0 := by rw [← map_ofNat (algebraMap C F) 18]; exact P.d_algebraMap _
  have hcF : algebraMap C F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hlamF : algebraMap C F lam ≠ 0 := (_root_.map_ne_zero _).mpr hlam
  obtain ⟨s, x, y, hs, -, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  have hdk : P.d k = P.d p := by rw [hk, map_add, P.d_algebraMap, add_zero]
  have hp0 : p ≠ 0 := by rintro rfl; exact hp1 (map_zero _)
  have hk0 : k ≠ 0 := by rintro rfl; exact hp1 (by rw [← hdk, map_zero])
  have hB0 : B ≠ 0 := by rw [hB]; exact mul_ne_zero (mul_ne_zero hcF hp0) hk0
  have hβ0 : β ≠ 0 := by rintro rfl; exact hB0 (by rw [← hβ]; ring)
  -- derivatives of `B`
  have hB1 : P.d B = algebraMap C F c * (p + k) * P.d p := by
    rw [hB, L, L, P.d_algebraMap, hdk]; ring
  have hB2 : P.d (P.d B) = 2 * algebraMap C F c * P.d p ^ 2 := by
    rw [hB1, L, hp2, L, P.d_algebraMap, map_add, hdk]; ring
  have hB3 : P.d (P.d (P.d B)) = 0 := by
    rw [hB2]
    simp only [L, P.d.leibniz_pow, hp2, P.d_algebraMap, d2, smul_zero, mul_zero, add_zero]
  have hB2ne : P.d (P.d B) ≠ 0 := by
    rw [hB2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hcF) (pow_ne_zero 2 hp1)
  have hdB : P.d B ≠ 0 := by
    intro h
    rw [h, map_zero] at hB2ne
    exact hB2ne rfl
  have hBm : B ∈ IntermediateField.adjoin C {P.ξ} := by
    rw [hB, hpq, hkq, ← aeval_C (R := C) P.ξ c, ← map_mul, ← map_mul]
    exact aeval_mem_adjoin P _
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hB0 (by rw [← hGR]; ring)
  obtain ⟨a1, a0, hRq⟩ := P.affine_of_dd_eq_zero hR
  by_cases ha : a1 = 0
  · -- constant `R`
    subst ha
    have hRc : R = algebraMap C F a0 := by rw [hRq]; simp
    have hG0 : G ≠ 0 := by
      rintro rfl
      exact pow_ne_zero 3 hB0 (by rw [← hGR]; ring)
    have hg : (G / β ^ 3) ^ 2 = algebraMap C F a0⁻¹ := by
      have h6 : (β ^ 3) ^ 2 = G ^ 2 * R := by rw [hGR, ← hβ]; ring
      rw [map_inv₀, ← hRc, div_pow, h6]
      field_simp
    obtain ⟨e, he⟩ := P.const_of_sq hg
    have hGe : G = algebraMap C F e * β ^ 3 := by rw [← he]; field_simp
    have heF : algebraMap C F e ≠ 0 := by
      intro h
      rw [h, zero_mul] at hGe
      exact hG0 hGe
    obtain ⟨b1, hb1⟩ : ∃ b1, P.d β = b1 := ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ : ∃ b2, P.d b1 = b2 := ⟨_, rfl⟩
    obtain ⟨b3, hb3⟩ : ∃ b3, P.d b2 = b3 := ⟨_, rfl⟩
    have r1 : 2 * β * b1 = P.d B := by
      have h := congrArg P.d hβ
      simp only [P.d.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one, hb1] at h
      linear_combination h
    have r2 : 2 * b1 ^ 2 + 2 * β * b2 = P.d (P.d B) := by
      have h := congrArg P.d r1
      simp only [L, d2, hb1, hb2] at h
      linear_combination h
    have r3 : 6 * b1 * b2 + 2 * β * b3 = 0 := by
      have h := congrArg P.d r2
      simp only [map_add, L, P.d.leibniz_pow, d2, hb1, hb2, hb3, hB3, nsmul_eq_mul, smul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      linear_combination h
    have hT : P.d (P.d (P.d (β ^ 3))) = 6 * b1 ^ 3 + 18 * β * b1 * b2 + 3 * β ^ 2 * b3 := by
      simp only [map_add, L, P.d.leibniz_pow, d2, d3, hb1, hb2, hb3, nsmul_eq_mul, smul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, add_zero]
      ring
    have hE : 8 * β ^ 3 * P.d (P.d (P.d (β ^ 3))) =
        P.d B * (18 * β ^ 2 * P.d (P.d B) - 3 * P.d B ^ 2) := by
      rw [hT, ← r2, ← r1]
      linear_combination (12 * β ^ 4) * r3
    have hmain : algebraMap C F e * (18 * B * P.d (P.d B) - 3 * P.d B ^ 2) =
        8 * algebraMap C F lam := by
      have h3 : P.d (P.d (P.d G)) = algebraMap C F e * P.d (P.d (P.d (β ^ 3))) := by
        rw [hGe, L, P.d_algebraMap, mul_zero, add_zero, L, P.d_algebraMap, mul_zero, add_zero, L,
          P.d_algebraMap, mul_zero, add_zero]
      rw [h3] at hthird
      have hinv : β ^ 3 * β⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ0, one_pow]
      have : P.d B * (algebraMap C F e * (18 * B * P.d (P.d B) - 3 * P.d B ^ 2) -
          8 * algebraMap C F lam) = 0 := by
        linear_combination (-(algebraMap C F e)) * hE + 8 * β ^ 3 * hthird +
          8 * algebraMap C F lam * P.d B * hinv -
          18 * algebraMap C F e * P.d B * P.d (P.d B) * hβ
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdB)
    have hd := congrArg P.d hmain
    simp only [map_sub, L, P.d.leibniz_pow, P.d_algebraMap, d3, d8, d18, hB3, nsmul_eq_mul,
      smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
    have : algebraMap C F e * (12 * P.d B * P.d (P.d B)) = 0 := by linear_combination hd
    exact mul_ne_zero heF (mul_ne_zero (mul_ne_zero (by norm_num) hdB) hB2ne) this
  · -- nonconstant `R`: distinct square classes
    have hRm : R ∈ IntermediateField.adjoin C {P.ξ} := by rw [hRq]; exact aeval_mem_adjoin P _
    obtain ⟨N, D, hD0, hND⟩ := sqclass_core P hlam hBm hRm hR0 hβ hdB hGR hthird
    rw [hRq, ← map_pow, ← map_pow, ← map_mul] at hND
    have hpoly := P.aeval_xi_injective hND
    have hDne : D ≠ 0 := by rintro rfl; simp at hD0
    have hNne : N ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, zero_mul] at hpoly
      exact pow_ne_zero 2 hDne hpoly.symm
    have hlin : (Polynomial.C a1 * X + Polynomial.C a0 : C[X]) ≠ 0 := by
      intro h
      have := natDegree_linear (a := a1) (b := a0) ha
      rw [h] at this; simp at this
    have hdeg := congrArg natDegree hpoly
    rw [natDegree_mul (pow_ne_zero 2 hNne) hlin, natDegree_pow, natDegree_pow,
      natDegree_linear ha] at hdeg
    omega

/-! ## All three orders equal, `δ > 2s` -/

omit [CharZero C] in
private lemma lin_mult_self {s : C} (hs : s ≠ 0) (x : C) :
    (Polynomial.C s * (X - Polynomial.C x) : C[X]).rootMultiplicity x = 1 := by
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hs) (X_sub_C_ne_zero x)),
    rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C_self]

omit [CharZero C] in
private lemma lin_mult_ne {s : C} (hs : s ≠ 0) {x z : C} (h : z ≠ x) :
    (Polynomial.C s * (X - Polynomial.C x) : C[X]).rootMultiplicity z = 0 := by
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hs) (X_sub_C_ne_zero x)),
    rootMultiplicity_C, zero_add]
  exact rootMultiplicity_eq_zero (by simp [sub_eq_zero, h])

omit [CharZero C] in
private lemma affine_mult (a b : C) :
    (∀ x y : C, x ≠ y → (Polynomial.C a * X + Polynomial.C b : C[X]).rootMultiplicity x +
        (Polynomial.C a * X + Polynomial.C b : C[X]).rootMultiplicity y ≤ 1) ∧
    (∀ x : C, (Polynomial.C a * X + Polynomial.C b : C[X]).rootMultiplicity x = 1 →
        a ≠ 0 ∧ (Polynomial.C a * X + Polynomial.C b : C[X]) =
          Polynomial.C a * (X - Polynomial.C x)) := by
  by_cases ha : a = 0
  · subst ha
    have e : (Polynomial.C 0 * X + Polynomial.C b : C[X]) = Polynomial.C b := by simp
    rw [e]
    refine ⟨fun x y _ => ?_, fun x hx => ?_⟩
    · rw [rootMultiplicity_C, rootMultiplicity_C]; norm_num
    · rw [rootMultiplicity_C] at hx; exact absurd hx (by norm_num)
  · have e : (Polynomial.C a * X + Polynomial.C b : C[X]) =
        Polynomial.C a * (X - Polynomial.C (-b / a)) := by
      rw [mul_sub, ← Polynomial.C_mul]
      have : a * (-b / a) = -b := by field_simp
      rw [this, Polynomial.C_neg]; ring
    rw [e]
    refine ⟨fun x y hxy => ?_, fun x hx => ?_⟩
    · by_cases h1 : x = -b / a
      · subst h1
        rw [lin_mult_self ha, lin_mult_ne ha (Ne.symm hxy)]
      · rw [lin_mult_ne ha h1]
        by_cases h2 : y = -b / a
        · subst h2
          rw [lin_mult_self ha]
        · rw [lin_mult_ne ha h2]; norm_num
    · by_cases h : x = -b / a
      · exact ⟨ha, by rw [h]⟩
      · rw [lin_mult_ne ha h] at hx
        exact absurd hx (by norm_num)

private lemma parity_of_sq {P' Q T N : C[X]} (hP : P' ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (h : P' * Q * T ^ 2 = N ^ 2) (x : C) :
    (P'.rootMultiplicity x + Q.rootMultiplicity x) % 2 = 0 := by
  obtain ⟨m, hm⟩ := DimTwoTan.even_add_rootMultiplicity_of_mul_eq_sq (mul_ne_zero hP hQ)
    (pow_ne_zero 2 hT) h x
  rw [rootMultiplicity_mul (mul_ne_zero hP hQ), DimTwoTan.rootMultiplicity_pow_eq hT] at hm
  omega

/-- **Section `sec:d2-tangent-path`** (all three zero orders equal, `δ > 2s`). The three divided squares are
`p a`, `k c`, `h d` with `a, c, d` affine; a vanishing reciprocal sum of the three signed lengths
is impossible. Hence `δ = 2s`. -/
theorem path_equal_generic (P : FlowCoeff C F) {p k a c d β₁ β₂ β₃ : F} {h b : C}
    (hb : b ≠ 0) (hp1 : P.d p ≠ 0) (hp2 : P.d (P.d p) = 0) (hk : k = p + algebraMap C F b)
    (ha : P.d (P.d a) = 0) (hc : P.d (P.d c) = 0) (hd : P.d (P.d d) = 0)
    (h1 : β₁ ^ 2 = p * a) (h2 : β₂ ^ 2 = k * c) (h3 : β₃ ^ 2 = algebraMap C F h * d)
    (n1 : β₁ ≠ 0) (n2 : β₂ ≠ 0) (n3 : β₃ ≠ 0) (hsum : β₁⁻¹ + β₂⁻¹ + β₃⁻¹ = 0) : False := by
  have := FlowCoeff.charZero P
  obtain ⟨s, x, y, hs, hxy, hpq, hkq⟩ := P.exists_frame hb hp1 hp2 hk
  obtain ⟨a1, a0, haq⟩ := P.affine_of_dd_eq_zero ha
  obtain ⟨c1, c0, hcq⟩ := P.affine_of_dd_eq_zero hc
  obtain ⟨d1, d0, hdq⟩ := P.affine_of_dd_eq_zero hd
  have hsF : algebraMap C F s ≠ 0 := (_root_.map_ne_zero _).mpr hs
  have hp0 : p ≠ 0 := by rintro rfl; exact pow_ne_zero 2 n1 (by rw [h1, zero_mul])
  have hk0 : k ≠ 0 := by rintro rfl; exact pow_ne_zero 2 n2 (by rw [h2, zero_mul])
  have e : β₁ * β₂ + β₂ * β₃ + β₁ * β₃ = 0 := by
    have : β₁ * β₂ + β₂ * β₃ + β₁ * β₃ = β₁ * β₂ * β₃ * (β₁⁻¹ + β₂⁻¹ + β₃⁻¹) := by
      field_simp; ring
    rw [this, hsum, mul_zero]
  have I : ∀ u v w : F, u * v + v * w + u * w = 0 →
      u ^ 2 * v ^ 2 * (2 * w ^ 2) ^ 2 = (u ^ 2 * v ^ 2 - v ^ 2 * w ^ 2 - u ^ 2 * w ^ 2) ^ 2 := by
    intro u v w e
    have hN : u ^ 2 * v ^ 2 - v ^ 2 * w ^ 2 - u ^ 2 * w ^ 2 = 2 * u * v * w ^ 2 := by
      linear_combination (u * v - w * u - w * v) * e
    rw [hN]; ring
  have I12 := I β₁ β₂ β₃ e
  have I13 := I β₁ β₃ β₂ (by linear_combination e)
  have I23 := I β₂ β₃ β₁ (by linear_combination e)
  rw [h1, h2, h3] at I12 I13 I23
  obtain ⟨A1, hA1d, hA1⟩ : ∃ A1 : C[X], A1 = Polynomial.C s * (X - Polynomial.C x) *
      (Polynomial.C a1 * X + Polynomial.C a0) ∧ p * a = aeval P.ξ A1 :=
    ⟨_, rfl, by rw [map_mul, ← hpq, ← haq]⟩
  obtain ⟨A2, hA2d, hA2⟩ : ∃ A2 : C[X], A2 = Polynomial.C s * (X - Polynomial.C y) *
      (Polynomial.C c1 * X + Polynomial.C c0) ∧ k * c = aeval P.ξ A2 :=
    ⟨_, rfl, by rw [map_mul, ← hkq, ← hcq]⟩
  obtain ⟨A3, hA3d, hA3⟩ : ∃ A3 : C[X], A3 = Polynomial.C h *
      (Polynomial.C d1 * X + Polynomial.C d0) ∧ algebraMap C F h * d = aeval P.ξ A3 :=
    ⟨_, rfl, by rw [map_mul, aeval_C, ← hdq]⟩
  have P12 : A1 * A2 * (Polynomial.C 2 * A3) ^ 2 = (A1 * A2 - A2 * A3 - A1 * A3) ^ 2 := by
    apply P.aeval_xi_injective
    simp only [map_mul, map_pow, map_sub, map_ofNat, ← hA1, ← hA2, ← hA3]
    exact I12
  have P13 : A1 * A3 * (Polynomial.C 2 * A2) ^ 2 = (A1 * A3 - A3 * A2 - A1 * A2) ^ 2 := by
    apply P.aeval_xi_injective
    simp only [map_mul, map_pow, map_sub, map_ofNat, ← hA1, ← hA2, ← hA3]
    exact I13
  have P23 : A2 * A3 * (Polynomial.C 2 * A1) ^ 2 = (A2 * A3 - A3 * A1 - A2 * A1) ^ 2 := by
    apply P.aeval_xi_injective
    simp only [map_mul, map_pow, map_sub, map_ofNat, ← hA1, ← hA2, ← hA3]
    exact I23
  have hA1n : A1 ≠ 0 := by
    rintro rfl; exact pow_ne_zero 2 n1 (by rw [h1, hA1, map_zero])
  have hA2n : A2 ≠ 0 := by
    rintro rfl; exact pow_ne_zero 2 n2 (by rw [h2, hA2, map_zero])
  have hA3n : A3 ≠ 0 := by
    rintro rfl; exact pow_ne_zero 2 n3 (by rw [h3, hA3, map_zero])
  have two : (Polynomial.C 2 : C[X]) ≠ 0 := C_ne_zero.mpr two_ne_zero
  have e12x := parity_of_sq hA1n hA2n (mul_ne_zero two hA3n) P12 x
  have e13x := parity_of_sq hA1n hA3n (mul_ne_zero two hA2n) P13 x
  have e12y := parity_of_sq hA1n hA2n (mul_ne_zero two hA3n) P12 y
  have e23y := parity_of_sq hA2n hA3n (mul_ne_zero two hA1n) P23 y
  subst hA1d hA2d hA3d
  rw [rootMultiplicity_mul hA1n, rootMultiplicity_mul hA2n, lin_mult_self hs,
    lin_mult_ne hs hxy] at e12x
  rw [rootMultiplicity_mul hA1n, rootMultiplicity_mul hA3n, lin_mult_self hs,
    rootMultiplicity_C] at e13x
  rw [rootMultiplicity_mul hA1n, rootMultiplicity_mul hA2n, lin_mult_ne hs (Ne.symm hxy),
    lin_mult_self hs] at e12y
  rw [rootMultiplicity_mul hA2n, rootMultiplicity_mul hA3n, lin_mult_self hs,
    rootMultiplicity_C] at e23y
  obtain ⟨ha2, ha1'⟩ := affine_mult a1 a0
  obtain ⟨hc2, hc1'⟩ := affine_mult c1 c0
  obtain ⟨hd2, -⟩ := affine_mult d1 d0
  have fa := ha2 x y hxy
  have fc := hc2 x y hxy
  have fd := hd2 x y hxy
  obtain ⟨ha1ne, haqe⟩ := ha1' x (by omega)
  obtain ⟨hc1ne, hcqe⟩ := hc1' y (by omega)
  have hpa : a = algebraMap C F (a1 / s) * p := by
    rw [haq, haqe, hpq]
    simp only [map_mul, map_sub, aeval_C, aeval_X, map_div₀]
    field_simp
  have hkc : c = algebraMap C F (c1 / s) * k := by
    rw [hcq, hcqe, hkq]
    simp only [map_mul, map_sub, aeval_C, aeval_X, map_div₀]
    field_simp
  have hg1 : (β₁ / p) ^ 2 = algebraMap C F (a1 / s) := by
    rw [div_pow, h1, hpa]; field_simp
  have hg2 : (β₂ / k) ^ 2 = algebraMap C F (c1 / s) := by
    rw [div_pow, h2, hkc]; field_simp
  obtain ⟨e1, he1⟩ := P.const_of_sq hg1
  obtain ⟨e2, he2⟩ := P.const_of_sq hg2
  have hβ1 : β₁ = algebraMap C F e1 * p := by rw [← he1]; field_simp
  have hβ2 : β₂ = algebraMap C F e2 * k := by rw [← he2]; field_simp
  have he1n : e1 ≠ 0 := by
    rintro rfl; exact n1 (by rw [hβ1, map_zero, zero_mul])
  have he2n : e2 ≠ 0 := by
    rintro rfl; exact n2 (by rw [hβ2, map_zero, zero_mul])
  have e' : algebraMap C F e1 * algebraMap C F e2 * p * k +
      β₃ * (algebraMap C F e2 * k + algebraMap C F e1 * p) = 0 := by
    rw [hβ1, hβ2] at e; linear_combination e
  have key : (algebraMap C F e1 * algebraMap C F e2 * (p * k)) ^ 2 =
      algebraMap C F h * d * (algebraMap C F e2 * k + algebraMap C F e1 * p) ^ 2 := by
    linear_combination (algebraMap C F e1 * algebraMap C F e2 * p * k -
      β₃ * (algebraMap C F e2 * k + algebraMap C F e1 * p)) * e' +
      (algebraMap C F e2 * k + algebraMap C F e1 * p) ^ 2 * h3
  obtain ⟨pq, hpd, hpq'⟩ : ∃ pq : C[X], pq.natDegree = 1 ∧ p = aeval P.ξ pq :=
    ⟨_, by rw [natDegree_C_mul hs, natDegree_X_sub_C], hpq⟩
  obtain ⟨kq, hkd, hkq'⟩ : ∃ kq : C[X], kq.natDegree = 1 ∧ k = aeval P.ξ kq :=
    ⟨_, by rw [natDegree_C_mul hs, natDegree_X_sub_C], hkq⟩
  obtain ⟨dq, hdd, hdq'⟩ : ∃ dq : C[X], dq.natDegree ≤ 1 ∧ d = aeval P.ξ dq :=
    ⟨_, natDegree_linear_le, hdq⟩
  have hpn : pq ≠ 0 := by intro h; rw [h] at hpd; simp at hpd
  have hkn : kq ≠ 0 := by intro h; rw [h] at hkd; simp at hkd
  have hpoly : (Polynomial.C (e1 * e2) * (pq * kq)) ^ 2 =
      Polynomial.C h * dq * (Polynomial.C e2 * kq + Polynomial.C e1 * pq) ^ 2 := by
    apply P.aeval_xi_injective
    simp only [map_mul, map_pow, map_add, aeval_C, ← hpq', ← hkq', ← hdq']
    exact key
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow, natDegree_C_mul (mul_ne_zero he1n he2n), natDegree_mul hpn hkn, hpd,
    hkd] at hdeg
  have b0 := natDegree_mul_le (p := Polynomial.C h * dq)
    (q := (Polynomial.C e2 * kq + Polynomial.C e1 * pq) ^ 2)
  have b1 := natDegree_C_mul_le h dq
  have b2 := natDegree_pow_le (p := Polynomial.C e2 * kq + Polynomial.C e1 * pq) (n := 2)
  have b3 : (Polynomial.C e2 * kq + Polynomial.C e1 * pq).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hkd.le)
      ((natDegree_C_mul_le _ _).trans hpd.le)
  omega

/-! ## The combined statement (hypothesis `hD` of `no_complementary_pole`) -/

/-- The terminal cases of Section 4.14 that are excluded in this file, in leading-coefficient
form: (1) a nonzero self derivative below the potential order; (2) `13, 12` maximal, `j > ℓ`;
(3) both ends maximal, `δ = 0`; (4) both ends maximal, `j > 0`, `δ = ℓ`; (5) the same with
`δ > ℓ`; (6) all orders equal, `δ > 2s`. -/
def PathCase (P : FlowCoeff C F) : Prop :=
  (∃ (B β : F) (lam : C), lam ≠ 0 ∧ β ≠ 0 ∧ P.d B ≠ 0 ∧
      algebraMap C F lam * β⁻¹ ^ 3 * P.d B = 0) ∨
  (∃ (p k A G : F) (c b : C), c ≠ 0 ∧ b ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
      k = p + algebraMap C F b ∧ P.d (P.d A) = 0 ∧ P.d (P.d (P.d G)) = 0 ∧
      G ^ 2 * (k * A) = (algebraMap C F c * p) ^ 3) ∨
  (∃ p k Φ : F, Φ ≠ 0 ∧ p ≠ 0 ∧ P.d (P.d p) = -2 * p * Φ ∧ P.d (P.d k) = 2 * k * Φ ∧ k = -p) ∨
  (∃ (p k B β G R : F) (c b lam : C), c ≠ 0 ∧ b ≠ 0 ∧ lam ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
      k = p + algebraMap C F b ∧ B = algebraMap C F c * p * k ∧ β ^ 2 = B ∧ P.d (P.d R) = 0 ∧
      G ^ 2 * R = B ^ 3 ∧ P.d (P.d (P.d G)) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B) ∨
  (∃ (p k G R : F) (c b : C), c ≠ 0 ∧ b ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
      k = p + algebraMap C F b ∧ P.d (P.d R) = 0 ∧ P.d (P.d (P.d G)) = 0 ∧
      G ^ 2 * R = (algebraMap C F c * p * k) ^ 3) ∨
  (∃ (p k a c d β₁ β₂ β₃ : F) (h b : C), b ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
      k = p + algebraMap C F b ∧ P.d (P.d a) = 0 ∧ P.d (P.d c) = 0 ∧ P.d (P.d d) = 0 ∧
      β₁ ^ 2 = p * a ∧ β₂ ^ 2 = k * c ∧ β₃ ^ 2 = algebraMap C F h * d ∧
      β₁ ≠ 0 ∧ β₂ ≠ 0 ∧ β₃ ≠ 0 ∧ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ = 0)

/-- Every case of `PathCase` is contradictory. -/
theorem pathCase_false (P : FlowCoeff C F) (H : PathCase P) : False := by
  rcases H with ⟨B, β, lam, h1, h2, h3, h4⟩ |
    ⟨p, k, A, G, c, b, hc, hb, h1, h2, hk, hA, hG, hGR⟩ |
    ⟨p, k, Φ, hΦ, hp, h1, h2, hkp⟩ |
    ⟨p, k, B, β, G, R, c, b, lam, hc, hb, hl, h1, h2, hk, hB, hβ, hR, hGR, h3⟩ |
    ⟨p, k, G, R, c, b, hc, hb, h1, h2, hk, hR, hG, hGR⟩ |
    ⟨p, k, a, c, d, β₁, β₂, β₃, h, b, hb, hp1, hp2, hk, ha, hc, hd, h1, h2, h3, n1, n2, n3, hs⟩
  · exact path_ends_low P h1 h2 h3 h4
  · exact path_adjacent_high P hc hb h1 h2 hk hA hG hGR
  · have := FlowCoeff.charZero P
    exact hp (DimTwoTan.path_end_maxima_delta_zero hΦ h1 h2 hkp (by rw [hkp, map_neg, map_neg]))
  · exact path_ends_crit P hc hb hl h1 h2 hk hB hβ hR hGR h3
  · exact path_ends_high P hc hb h1 h2 hk hR hG hGR
  · exact path_equal_generic P hb hp1 hp2 hk ha hc hd h1 h2 h3 n1 n2 n3 hs

/-- Terminal case kept as a named hypothesis in this file (Section `sec:d2-tangent-path`): `13, 12` maximal, `j = ℓ`. `B = c p`, `R = k A` with
`A` affine, `G = B^{3/2}/√R`, and the third derivative of `G` is `λ B' B^{-3/2}`, `λ ≠ 0`. -/
def PathAdjacentCrit (P : FlowCoeff C F) : Prop :=
  ∃ (p k B β A G : F) (c b lam : C), c ≠ 0 ∧ b ≠ 0 ∧ lam ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
    k = p + algebraMap C F b ∧ B = algebraMap C F c * p ∧ β ^ 2 = B ∧ P.d (P.d A) = 0 ∧
    G ^ 2 * (k * A) = B ^ 3 ∧ P.d (P.d (P.d G)) = algebraMap C F lam * β⁻¹ ^ 3 * P.d B

/-- Terminal case kept as a named hypothesis in this file (Section `sec:d2-tangent-path`): both ends maximal, `j = 0`. `B = c p k`, the divided
middle square `R` is algebraic over `C(p)` and `R'' = μ (p + k) B^{-3/2}` with `μ ≠ 0`
(logarithmic residue of `dξ/√B` at infinity). -/
def PathEndsLog (P : FlowCoeff C F) : Prop :=
  ∃ (p k B β R : F) (c b mu : C), c ≠ 0 ∧ b ≠ 0 ∧ mu ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
    k = p + algebraMap C F b ∧ B = algebraMap C F c * p * k ∧ β ^ 2 = B ∧
    P.d (P.d R) = algebraMap C F mu * (p + k) * β⁻¹ ^ 3 ∧
    IsAlgebraic (IntermediateField.adjoin C {p}) R

/-- Terminal case kept as a named hypothesis in this file (Section 4.15): the critical path system. `β₁, β₂, β₃`
are the leading signed lengths of `12, 34, 13`; `a, c, d` the divided small components. The last
clause is the algebraicity used in the case `a + c ≢ 0` (Section `sec:d2-critical-path`). -/
def PathCritical (P : FlowCoeff C F) : Prop :=
  ∃ (p k a c d β₁ β₂ β₃ : F) (h b : C), h ≠ 0 ∧ b ≠ 0 ∧ P.d p ≠ 0 ∧ P.d (P.d p) = 0 ∧
    k = p + algebraMap C F b ∧
    P.d (P.d a) = -(algebraMap C F h * β₃⁻¹ ^ 3) ∧ P.d (P.d c) = algebraMap C F h * β₃⁻¹ ^ 3 ∧
    P.d (P.d d) = k * β₂⁻¹ ^ 3 - p * β₁⁻¹ ^ 3 ∧
    β₁ ^ 2 = p * a ∧ β₂ ^ 2 = k * c ∧ β₃ ^ 2 = algebraMap C F h * d ∧
    β₁ ≠ 0 ∧ β₂ ≠ 0 ∧ β₃ ≠ 0 ∧ β₁⁻¹ + β₂⁻¹ + β₃⁻¹ = 0 ∧
    (a + c ≠ 0 → IsAlgebraic (IntermediateField.adjoin C {p}) (a / (a + c)))

/-- **Sections 4.14-4.15: a path of three zeros is not tangential** — exactly the hypothesis `hD`
of `no_complementary_pole` (take `mP = eqMask P`, `mM = eqMask M`). `hred` is the series-level
reduction of Section 4.14 (orders, `δ`, `j`, `ℓ`) to leading-coefficient cases; the three cases
not excluded in this file enter as the named hypotheses `hadj`, `hlog`, `hcrit`. -/
theorem path_pattern_excluded (P : FlowCoeff C F) (mP mM : Fin 6 → Bool)
    (hred : PatternD mP mM →
      PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCritical P)
    (hadj : PathAdjacentCrit P → False) (hlog : PathEndsLog P → False)
    (hcrit : PathCritical P → False) : PatternD mP mM → False := by
  intro hD
  rcases hred hD with h | h | h | h
  · exact pathCase_false P h
  · exact hadj h
  · exact hlog h
  · exact hcrit h

end Path

end DimTwoTangent
end Saari.EqualMass
