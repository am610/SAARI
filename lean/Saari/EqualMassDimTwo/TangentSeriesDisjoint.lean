import Saari.EqualMassDimTwo.TangentSeries
import Saari.EqualMassDimTwo.TangentDisjoint

/-!
# Equal-Mass (`no_dim_two`): series-level derivation of Section 4.3 (`0 sorry`)

`saari_equal_mass.tex` Sections 4.2-4.3 (`sec:d2-coefficient-continuation`).  From the inertial Newton system in a
tangential flow box (`X = z^{-m} D`, coefficientwise `D`) with two disjoint nontrue binaries
`{0,1}`, `{2,3}`, this file derives coefficientwise the leading-coefficient identities which
`Saari.EqualMassDimTwo.TangentDisjoint` takes as hypotheses:

* opposite leading lengths `b₂ = -b₁` (potential pole cancellation);
* oscillator (`δ = 0`) / affine (`δ > 0`) equations for the large and divided small components;
* constant frame `W`, exterior squares `1 ± (h ± k)/2`, `(1 ± h/2)(1 ± k/2)`;
* `∂B = 0` for `δ < n` and the third-derivative identity `hthird` for `δ ≥ n` (`λ = 2`, `0`);

and concludes `False` (`DisjointCore.false_same_axis`, `DisjointCore.false_opposite_axes`), given only
"not both `h, k` constant" and (for `δ = 0`) algebraicity of `k` over `C(h)`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

/-- Third derivative of a product of two solutions of `y'' = A y + error` (Section 4.3,
`sec:d2-tangent-binaries`, with the exterior-force errors kept). -/
theorem product_third_error {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) {f g A ef eg : R}
    (hf : D (D f) = A * f + ef) (hg : D (D g) = A * g + eg) :
    D (D (D (f * g))) = 4 * A * D (f * g) + 2 * D A * (f * g) +
      (D ef * g + 3 * ef * D g + 3 * D f * eg + f * D eg) := by
  have hf3 : D (D (D f)) = D A * f + A * D f + D ef := by
    rw [hf]; simp only [map_add, D.leibniz, smul_eq_mul]; ring
  have hg3 : D (D (D g)) = D A * g + A * D g + D eg := by
    rw [hg]; simp only [map_add, D.leibniz, smul_eq_mul]; ring
  have e1 : D (f * g) = f * D g + g * D f := by rw [D.leibniz]; simp only [smul_eq_mul]
  have e3 : D (D (D (f * g))) =
      D (D (D f)) * g + 3 * D (D f) * D g + 3 * D f * D (D g) + f * D (D (D g)) := by
    simp only [D.leibniz, map_add, smul_eq_mul]; ring
  rw [e3, hf3, hg3, hf, hg, e1]; ring

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
theorem psD_neg_two_mul_cube (d : Derivation C F F) (s : PowerSeries F) :
    psD d (-2 * s ^ 3) = -6 * s ^ 2 * psD d s := by
  have h : (-2 : PowerSeries F) * s ^ 3 = -(s * s * s + s * s * s) := by ring
  rw [h]; simp only [map_neg, map_add, Derivation.leibniz, smul_eq_mul]; ring

omit [CharZero C] in
/-- `D³ S = A · D S + O(z^{δ+n})` for the squared length `S = H G` of a binary
(Section 4.3, `sec:d2-tangent-binaries`). -/
theorem binary_third (d : Derivation C F F) {H G s EH EG : PowerSeries F} (δ n : ℕ)
    (hH : psD d (psD d H) = z ^ δ * (-2 * s ^ 3) * H + z ^ (δ + n) * EH)
    (hG : psD d (psD d G) = z ^ δ * (-2 * s ^ 3) * G + z ^ (δ + n) * EG)
    (hprod : H * G * s ^ 2 = 1) :
    ∃ Err : PowerSeries F, psD d (psD d (psD d (H * G))) =
      z ^ δ * (-2 * s ^ 3) * psD d (H * G) + z ^ (δ + n) * Err := by
  have h3 := product_third_error (psD d) hH hG
  have hDA : psD d (z ^ δ * (-2 * s ^ 3)) = z ^ δ * (-6 * s ^ 2 * psD d s) := by
    rw [psD_X_pow_mul, psD_neg_two_mul_cube]
  have hds : psD d (H * G) * s ^ 2 + H * G * (2 * s * psD d s) = 0 := by
    have h := congrArg (psD d) hprod
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    have h2 : psD d (s ^ 2) = 2 * s * psD d s := by
      rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [h2] at h
    linear_combination h
  refine ⟨psD d EH * G + 3 * EH * psD d G + 3 * psD d H * EG + H * psD d EG, ?_⟩
  rw [h3, hDA, psD_X_pow_mul, psD_X_pow_mul]
  linear_combination (-6 * z ^ δ * s) * hds

omit [CharZero C] in
/-- Division of the small component of a nontrue binary by `z^{2n}` (Section 4.3, `sec:d2-tangent-binaries`):
the divided component satisfies the same oscillator equation with error `O(z^{δ+n})`. -/
theorem binary_reduce (d : Derivation C F F) {u ub s E Eb : PowerSeries F} (δ n : ℕ)
    (hs : s ^ 2 * (u * ub) = z ^ (2 * n)) (hu0 : ev u ≠ 0) (hs0 : ev s ≠ 0)
    (hu : psD d (psD d u) = z ^ δ * (-2 * s ^ 3) * u + z ^ (δ + 3 * n) * E)
    (hub : psD d (psD d ub) = z ^ δ * (-2 * s ^ 3) * ub + z ^ (δ + 3 * n) * Eb) :
    ∃ G EH EG : PowerSeries F, ub = z ^ (2 * n) * G ∧ u * G * s ^ 2 = 1 ∧
      psD d (psD d u) = z ^ δ * (-2 * s ^ 3) * u + z ^ (δ + n) * EH ∧
      psD d (psD d G) = z ^ δ * (-2 * s ^ 3) * G + z ^ (δ + n) * EG := by
  have hc : ev (s ^ 2 * u) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hs0) hu0
  have hinv : s ^ 2 * u * (s ^ 2 * u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  set G := (s ^ 2 * u)⁻¹ with hG
  have hub' : ub = z ^ (2 * n) * G := by linear_combination (-ub) * hinv + G * hs
  refine ⟨G, z ^ (2 * n) * E, Eb, hub', by linear_combination hinv, ?_, ?_⟩
  · rw [hu]; ring
  · have hz : (z ^ (2 * n) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hz
    have h1 : psD d (psD d ub) = z ^ (2 * n) * psD d (psD d G) := by
      rw [hub', psD_X_pow_mul, psD_X_pow_mul]
    rw [← h1, hub, hub']; ring

/-- the leading multiplier `-2 z^δ b^{-3}` at `z = 0`. -/
def Amul (δ : ℕ) (σ : F) : F := if δ = 0 then -2 * σ ^ 3 else 0

omit [CharZero C] in
/-- **Oscillator / affine equation of a leading coefficient** (Section 4.3, `sec:d2-tangent-binaries`, 439). -/
theorem lead_osc (d : Derivation C F F) {H s EH : PowerSeries F} {δ n : ℕ} (hn : 0 < n)
    (hH : psD d (psD d H) = z ^ δ * (-2 * s ^ 3) * H + z ^ (δ + n) * EH) :
    d (d (ev H)) = Amul δ (ev s) * ev H := by
  have h := congrArg ev hH
  rw [constantCoeff_psD, constantCoeff_psD] at h
  rw [h]
  simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, map_neg, map_ofNat]
  rw [zero_pow (by omega : δ + n ≠ 0), zero_mul, add_zero]
  unfold Amul
  split_ifs with h0
  · subst h0; simp
  · rw [zero_pow h0]; ring

omit [CharZero C] in
theorem d_mul_of_const (d : Derivation C F F) {c : F} (hc : d c = 0) (x : F) :
    d (c * x) = c * d x := by
  rw [d.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

omit [CharZero C] in
theorem d_div_of_const (d : Derivation C F F) {c : F} (hc : d c = 0) (x : F) :
    d (x / c) = d x / c := by
  rw [div_eq_mul_inv, d.leibniz, d.leibniz_inv, hc, smul_zero, smul_zero, zero_add, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

omit [CharZero C] in
theorem Amul_neg (δ : ℕ) (σ : F) : Amul δ (-σ) = -Amul δ σ := by
  unfold Amul; split_ifs <;> ring

omit [CharZero C] in
/-- Facts for one nontrue binary: the small component vanishes on the divisor, the large and the
divided small leading components satisfy the oscillator/affine equation, and the divided squared
length `S = s⁻²` satisfies `D³ S = A · D S + O(z^{δ+n})`. -/
theorem bin_facts (d : Derivation C F F) {u ub s E Eb : PowerSeries F} (δ n : ℕ) (hn : 0 < n)
    (hs : s ^ 2 * (u * ub) = z ^ (2 * n)) (hu0 : ev u ≠ 0) (hs0 : ev s ≠ 0)
    (hu : psD d (psD d u) = z ^ δ * (-2 * s ^ 3) * u + z ^ (δ + 3 * n) * E)
    (hub : psD d (psD d ub) = z ^ δ * (-2 * s ^ 3) * ub + z ^ (δ + 3 * n) * Eb) :
    ev ub = 0 ∧ d (d (ev u)) = Amul δ (ev s) * ev u ∧
      d (d ((ev s)⁻¹ ^ 2 / ev u)) = Amul δ (ev s) * ((ev s)⁻¹ ^ 2 / ev u) ∧
      ∃ S Err : PowerSeries F, S * s ^ 2 = 1 ∧ psD d (psD d (psD d S)) =
        z ^ δ * (-2 * s ^ 3) * psD d S + z ^ (δ + n) * Err := by
  obtain ⟨G, EH, EG, hG, hprod, hH', hG'⟩ := binary_reduce d δ n hs hu0 hs0 hu hub
  have hevG : ev G = (ev s)⁻¹ ^ 2 / ev u := by
    have h := congrArg ev hprod
    simp only [map_mul, map_pow, map_one] at h
    field_simp
    linear_combination h
  refine ⟨?_, lead_osc d hn hH', ?_, ?_⟩
  · rw [hG, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  · rw [← hevG]; exact lead_osc d hn hG'
  · obtain ⟨Err, hErr⟩ := binary_third d δ n hH' hG' hprod
    exact ⟨u * G, Err, hprod, hErr⟩

omit [CharZero C] in
/-- **The two divided squared lengths** (Section 4.3, `sec:d2-tangent-binaries`): opposite leading
lengths, `∂B = 0` for `δ < n`, and the third derivative of `z^{-n}(S₁ - S₂)|_{z=0}` for `δ ≥ n`. -/
theorem pair_third (d : Derivation C F F) {S1 S2 s1 s2 V E1 E2 : PowerSeries F} {δ n : ℕ}
    (hn : 0 < n) (hS1 : S1 * s1 ^ 2 = 1) (hS2 : S2 * s2 ^ 2 = 1) (hV : s1 + s2 = z ^ n * V)
    (h1 : psD d (psD d (psD d S1)) = z ^ δ * (-2 * s1 ^ 3) * psD d S1 + z ^ (δ + n) * E1)
    (h2 : psD d (psD d (psD d S2)) = z ^ δ * (-2 * s2 ^ 3) * psD d S2 + z ^ (δ + n) * E2) :
    ev s2 = -ev s1 ∧
    (δ < n → 2 * ev s1 ^ 3 * (d (ev S1) + d (ev S2)) = 0) ∧
    (n ≤ δ → d (d (d (ev (V * (s2 - s1) * S1 * S2)))) =
      if δ = n then -2 * ev s1 ^ 3 * (d (ev S1) + d (ev S2)) else 0) := by
  have hσ : ev s2 = -ev s1 := by
    have h := congrArg ev hV
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow (by omega), zero_mul] at h
    linear_combination h
  set T := V * (s2 - s1) * S1 * S2 with hT
  have hST : S1 - S2 = z ^ n * T := by
    rw [hT]; linear_combination (-S1) * hS2 + S2 * hS1 + (S1 * S2 * (s2 - s1)) * hV
  have h3 : z ^ n * psD d (psD d (psD d T)) =
      z ^ δ * (-2 * s1 ^ 3) * psD d S1 + z ^ (δ + n) * E1 -
        (z ^ δ * (-2 * s2 ^ 3) * psD d S2 + z ^ (δ + n) * E2) := by
    rw [← h1, ← h2, ← map_sub, ← map_sub, ← map_sub, hST, psD_X_pow_mul, psD_X_pow_mul,
      psD_X_pow_mul]
  refine ⟨hσ, ?_, ?_⟩
  · intro hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hz : (z ^ δ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hc : z ^ (k + 1) * psD d (psD d (psD d T)) =
        (-2 * s1 ^ 3) * psD d S1 - (-2 * s2 ^ 3) * psD d S2 + z ^ (δ + k + 1) * (E1 - E2) := by
      apply mul_left_cancel₀ hz
      linear_combination h3
    have h := congrArg ev hc
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, constantCoeff_psD] at h
    rw [zero_pow (by omega), zero_pow (by omega), zero_mul, zero_mul, add_zero, hσ] at h
    linear_combination h
  · intro hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hz : (z ^ n : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hc : psD d (psD d (psD d T)) =
        z ^ k * ((-2 * s1 ^ 3) * psD d S1 - (-2 * s2 ^ 3) * psD d S2) +
          z ^ (n + k) * (E1 - E2) := by
      apply mul_left_cancel₀ hz
      linear_combination h3
    have h := congrArg ev hc
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, constantCoeff_psD] at h
    rw [zero_pow (by omega : n + k ≠ 0), zero_mul, add_zero, hσ] at h
    rw [h]
    by_cases hk : k = 0
    · subst hk; simp only [add_zero, ↓reduceIte, pow_zero, one_mul]; ring
    · have hne : ¬(n + k = n) := by omega
      simp only [hne, ↓reduceIte, zero_pow hk, zero_mul]

/-- **Leading-coefficient identities for two disjoint nontrue binaries** (Section 4.3), independent
of the orientation: `u₁, u₂` are the large components, `ub₁, ub₂` the small ones, `s₁, s₂` the
reciprocal lengths multiplied by `z^n`, `V = U - U_ext`. -/
theorem two_binaries (d : Derivation C F F) {u1 ub1 u2 ub2 s1 s2 V E1 Eb1 E2 Eb2 : PowerSeries F}
    (δ n : ℕ) (hn : 0 < n)
    (hs1 : s1 ^ 2 * (u1 * ub1) = z ^ (2 * n)) (hs2 : s2 ^ 2 * (u2 * ub2) = z ^ (2 * n))
    (hu1 : ev u1 ≠ 0) (hu2 : ev u2 ≠ 0) (hσ : ev s1 ≠ 0) (hV : s1 + s2 = z ^ n * V)
    (h1 : psD d (psD d u1) = z ^ δ * (-2 * s1 ^ 3) * u1 + z ^ (δ + 3 * n) * E1)
    (hb1 : psD d (psD d ub1) = z ^ δ * (-2 * s1 ^ 3) * ub1 + z ^ (δ + 3 * n) * Eb1)
    (h2 : psD d (psD d u2) = z ^ δ * (-2 * s2 ^ 3) * u2 + z ^ (δ + 3 * n) * E2)
    (hb2 : psD d (psD d ub2) = z ^ δ * (-2 * s2 ^ 3) * ub2 + z ^ (δ + 3 * n) * Eb2) :
    ev ub1 = 0 ∧ ev ub2 = 0 ∧ ev s2 = -ev s1 ∧
    d (d (ev u1)) = Amul δ (ev s1) * ev u1 ∧
    d (d ((ev s1)⁻¹ ^ 2 / ev u1)) = Amul δ (ev s1) * ((ev s1)⁻¹ ^ 2 / ev u1) ∧
    d (d (ev u2)) = -Amul δ (ev s1) * ev u2 ∧
    d (d ((ev s1)⁻¹ ^ 2 / ev u2)) = -Amul δ (ev s1) * ((ev s1)⁻¹ ^ 2 / ev u2) ∧
    (δ < n → d ((ev s1)⁻¹ ^ 2) = 0) ∧
    (n ≤ δ → d (d (d ((ev s1)⁻¹ ^ 3 * ev V))) =
      (if δ = n then 2 else 0) * ((ev s1)⁻¹)⁻¹ ^ 3 * d ((ev s1)⁻¹ ^ 2)) := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hσ2 : ev s2 = -ev s1 := by
    have h := congrArg ev hV
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow (by omega), zero_mul] at h
    linear_combination h
  have hσ2ne : ev s2 ≠ 0 := by rw [hσ2]; exact neg_ne_zero.mpr hσ
  obtain ⟨f1, f2, f3, S1, Er1, hS1, hT1⟩ := bin_facts d δ n hn hs1 hu1 hσ h1 hb1
  obtain ⟨g1, g2, g3, S2, Er2, hS2, hT2⟩ := bin_facts d δ n hn hs2 hu2 hσ2ne h2 hb2
  rw [hσ2, Amul_neg] at g2 g3
  have hinv : (-ev s1)⁻¹ ^ 2 = (ev s1)⁻¹ ^ 2 := by rw [inv_neg, neg_sq]
  rw [hinv] at g3
  obtain ⟨-, p2, p3⟩ := pair_third d hn hS1 hS2 hV hT1 hT2
  set σ := ev s1 with hσdef
  have hB1 : ev S1 = σ⁻¹ ^ 2 := by
    have h := congrArg ev hS1
    simp only [map_mul, map_pow, map_one] at h
    rw [← hσdef] at h
    field_simp
    linear_combination h
  have hB2 : ev S2 = σ⁻¹ ^ 2 := by
    have h := congrArg ev hS2
    simp only [map_mul, map_pow, map_one] at h
    rw [hσ2] at h
    field_simp
    linear_combination h
  rw [hB1, hB2] at p2 p3
  refine ⟨f1, g1, hσ2, f2, f3, g2, g3, ?_, ?_⟩
  · intro hlt
    have h := p2 hlt
    have h' : (2 * (2 * σ ^ 3)) * d (σ⁻¹ ^ 2) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left
      (mul_ne_zero h2F (mul_ne_zero h2F (pow_ne_zero 3 hσ)))
  · intro hle
    have h := p3 hle
    have hT : ev (V * (s2 - s1) * S1 * S2) = -(σ⁻¹ ^ 3 * ev V + σ⁻¹ ^ 3 * ev V) := by
      simp only [map_mul, map_sub]
      rw [hB1, hB2, hσ2]
      field_simp
      ring
    rw [hT] at h
    simp only [map_neg, map_add] at h
    rw [inv_inv]
    apply mul_left_cancel₀ h2F
    split_ifs at h ⊢ with hδ
    · linear_combination -h
    · linear_combination -h

/-! ## Pure algebra of the limiting exterior squares -/

omit [CharZero C] [Algebra C F] in
/-- Exterior squares, same axis (Section 4.3, `sec:d2-tangent-binaries`): `1 ± (h + k)/2`, `1 ± (h - k)/2`. -/
theorem ext_sq_same [CharZero F] {x0 x1 x2 x3 y0 y1 y2 y3 : F}
    (hx : x0 + x1 + x2 + x3 = 0) (hy : y0 + y1 + y2 + y3 = 0) (hb1 : y1 - y0 = 0)
    (hb2 : y3 - y2 = 0) (hcc : (x0 + x1) * (y0 + y1) = 1) :
    (x2 - x0) * (y2 - y0) = 1 + (-(x1 - x0) / (x0 + x1) + (x3 - x2) / (x0 + x1)) / 2 ∧
    (x3 - x0) * (y3 - y0) = 1 + (-(x1 - x0) / (x0 + x1) - (x3 - x2) / (x0 + x1)) / 2 ∧
    (x2 - x1) * (y2 - y1) = 1 - (-(x1 - x0) / (x0 + x1) - (x3 - x2) / (x0 + x1)) / 2 ∧
    (x3 - x1) * (y3 - y1) = 1 - (-(x1 - x0) / (x0 + x1) + (x3 - x2) / (x0 + x1)) / 2 := by
  have hc : x0 + x1 ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have e0 : y1 = y0 := by linear_combination hb1
  have e1 : y3 = y2 := by linear_combination hb2
  have e2 : y2 = -y0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := F)); linear_combination hy - hb1 - hb2
  have e3 : x3 = -x0 - x1 - x2 := by linear_combination hx
  have e4 : y0 = 1 / (2 * (x0 + x1)) := by
    field_simp; linear_combination hcc - (x0 + x1) * hb1
  rw [e0, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

omit [CharZero C] [Algebra C F] in
/-- Exterior squares, opposite axes (Section 4.3, `sec:d2-tangent-binaries`): `(1 ± h/2)(1 ± k/2)`. -/
theorem ext_sq_opp [CharZero F] {x0 x1 x2 x3 y0 y1 y2 y3 : F}
    (hx : x0 + x1 + x2 + x3 = 0) (hy : y0 + y1 + y2 + y3 = 0) (hb1 : y1 - y0 = 0)
    (hb2 : x3 - x2 = 0) (hcc : (x0 + x1) * (y0 + y1) = 1) :
    (x2 - x0) * (y2 - y0) =
      (1 + -(x1 - x0) / (x0 + x1) / 2) * (1 + (y3 - y2) / (y0 + y1) / 2) ∧
    (x3 - x0) * (y3 - y0) =
      (1 + -(x1 - x0) / (x0 + x1) / 2) * (1 - (y3 - y2) / (y0 + y1) / 2) ∧
    (x2 - x1) * (y2 - y1) =
      (1 - -(x1 - x0) / (x0 + x1) / 2) * (1 + (y3 - y2) / (y0 + y1) / 2) ∧
    (x3 - x1) * (y3 - y1) =
      (1 - -(x1 - x0) / (x0 + x1) / 2) * (1 - (y3 - y2) / (y0 + y1) / 2) := by
  have hc : x0 + x1 ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have e0 : y1 = y0 := by linear_combination hb1
  have e1 : x3 = x2 := by linear_combination hb2
  have e2 : x2 = -(x0 + x1) / 2 := by field_simp; linear_combination hx - hb2
  have e3 : y3 = -y0 - y0 - y2 := by linear_combination hy - hb1
  have e4 : y0 = 1 / (2 * (x0 + x1)) := by
    field_simp; linear_combination hcc - (x0 + x1) * hb1
  rw [e0, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

omit [CharZero C] [Algebra C F] in
theorem inv_sq_of_mul {e q : F} (h : e ^ 2 * q = 1) : e⁻¹ ≠ 0 ∧ e⁻¹ ^ 2 = q := by
  have he : e ≠ 0 := by rintro rfl; simp at h
  refine ⟨inv_ne_zero he, ?_⟩
  field_simp
  linear_combination -h

/-! ## The divided inertial system of two disjoint nontrue binaries -/

/-- **Divided flow-box system** for two disjoint binaries `{0,1}`, `{2,3}` whose signed lengths are
`z^n b_j` (Section 4.3, `sec:d2-tangent-binaries`): regular inertial circular components `pp, qq`, the
reciprocal binary lengths multiplied by `z^n` (`s 0`, `s 1`), the four regular exterior reciprocals
`ex a b` (bodies `a` and `2 + b`), and Newton's equations multiplied by `z^{2m}`, `2m = δ + 3n`. -/
structure DisjointCore (P : FlowCoeff C F) (n δ : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  s : Fin 2 → PowerSeries F
  ex : Fin 2 → Fin 2 → PowerSeries F
  U : C
  hn : 0 < n
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  hs0 : s 0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * n)
  hs1 : s 1 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = z ^ (2 * n)
  hs0_unit : ev (s 0) ≠ 0
  hex00 : ex 0 0 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = 1
  hex01 : ex 0 1 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = 1
  hex10 : ex 1 0 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = 1
  hex11 : ex 1 1 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1)) = 1
  hU : s 0 + s 1 = z ^ n *
    (PowerSeries.C (algebraMap C F U) - (ex 0 0 + ex 0 1 + ex 1 0 + ex 1 1))
  hNp0 : psD P.d (psD P.d (pp 0)) = z ^ δ * (s 0 ^ 3 * (pp 1 - pp 0)) +
    z ^ (δ + 3 * n) * (ex 0 0 ^ 3 * (pp 2 - pp 0) + ex 0 1 ^ 3 * (pp 3 - pp 0))
  hNp1 : psD P.d (psD P.d (pp 1)) = z ^ δ * (s 0 ^ 3 * (pp 0 - pp 1)) +
    z ^ (δ + 3 * n) * (ex 1 0 ^ 3 * (pp 2 - pp 1) + ex 1 1 ^ 3 * (pp 3 - pp 1))
  hNp2 : psD P.d (psD P.d (pp 2)) = z ^ δ * (s 1 ^ 3 * (pp 3 - pp 2)) +
    z ^ (δ + 3 * n) * (ex 0 0 ^ 3 * (pp 0 - pp 2) + ex 1 0 ^ 3 * (pp 1 - pp 2))
  hNp3 : psD P.d (psD P.d (pp 3)) = z ^ δ * (s 1 ^ 3 * (pp 2 - pp 3)) +
    z ^ (δ + 3 * n) * (ex 0 1 ^ 3 * (pp 0 - pp 3) + ex 1 1 ^ 3 * (pp 1 - pp 3))
  hNq0 : psD P.d (psD P.d (qq 0)) = z ^ δ * (s 0 ^ 3 * (qq 1 - qq 0)) +
    z ^ (δ + 3 * n) * (ex 0 0 ^ 3 * (qq 2 - qq 0) + ex 0 1 ^ 3 * (qq 3 - qq 0))
  hNq1 : psD P.d (psD P.d (qq 1)) = z ^ δ * (s 0 ^ 3 * (qq 0 - qq 1)) +
    z ^ (δ + 3 * n) * (ex 1 0 ^ 3 * (qq 2 - qq 1) + ex 1 1 ^ 3 * (qq 3 - qq 1))
  hNq2 : psD P.d (psD P.d (qq 2)) = z ^ δ * (s 1 ^ 3 * (qq 3 - qq 2)) +
    z ^ (δ + 3 * n) * (ex 0 0 ^ 3 * (qq 0 - qq 2) + ex 1 0 ^ 3 * (qq 1 - qq 2))
  hNq3 : psD P.d (psD P.d (qq 3)) = z ^ δ * (s 1 ^ 3 * (qq 2 - qq 3)) +
    z ^ (δ + 3 * n) * (ex 0 1 ^ 3 * (qq 0 - qq 3) + ex 1 1 ^ 3 * (qq 1 - qq 3))

namespace DisjointCore

variable {P : FlowCoeff C F} {n δ : ℕ} (K : DisjointCore P n δ)

/-- plus component of the center separation on the divisor (up to the factor `-1`). -/
noncomputable def cp : F := ev (K.pp 0 + K.pp 1)
/-- minus component of the center separation on the divisor (up to the factor `-1`). -/
noncomputable def cq : F := ev (K.qq 0 + K.qq 1)
/-- limiting large component of the first binary in the frame `W = (1, 1)`. -/
noncomputable def h : F := -ev (K.pp 1 - K.pp 0) / K.cp
/-- limiting large component of the second binary, same axis. -/
noncomputable def kS : F := ev (K.pp 3 - K.pp 2) / K.cp
/-- limiting large component of the second binary, opposite axis. -/
noncomputable def kO : F := ev (K.qq 3 - K.qq 2) / K.cq
/-- leading length coefficient `β = b₁(0)`. -/
noncomputable def β : F := (ev (K.s 0))⁻¹
/-- the four limiting exterior reciprocals. -/
noncomputable def e (a b : Fin 2) : F := ev (K.ex a b)

omit [CharZero C] in
/-- **Opposite leading lengths** `b₂ = -b₁` (Section 4.3, `sec:d2-tangent-binaries`). -/
theorem ev_s1 : ev (K.s 1) = -ev (K.s 0) := by
  have h := congrArg ev K.hU
  simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
  rw [zero_pow (by have := K.hn; omega), zero_mul] at h
  linear_combination h

omit [CharZero C] in
theorem relp0 : ∃ E : PowerSeries F, psD P.d (psD P.d (K.pp 1 - K.pp 0)) =
    z ^ δ * (-2 * K.s 0 ^ 3) * (K.pp 1 - K.pp 0) + z ^ (δ + 3 * n) * E :=
  ⟨(K.ex 1 0 ^ 3 * (K.pp 2 - K.pp 1) + K.ex 1 1 ^ 3 * (K.pp 3 - K.pp 1)) - (K.ex 0 0 ^ 3 * (K.pp 2 - K.pp 0) + K.ex 0 1 ^ 3 * (K.pp 3 - K.pp 0)), by
    rw [map_sub, map_sub, K.hNp1, K.hNp0]; ring⟩

omit [CharZero C] in
theorem relq0 : ∃ E : PowerSeries F, psD P.d (psD P.d (K.qq 1 - K.qq 0)) =
    z ^ δ * (-2 * K.s 0 ^ 3) * (K.qq 1 - K.qq 0) + z ^ (δ + 3 * n) * E :=
  ⟨(K.ex 1 0 ^ 3 * (K.qq 2 - K.qq 1) + K.ex 1 1 ^ 3 * (K.qq 3 - K.qq 1)) - (K.ex 0 0 ^ 3 * (K.qq 2 - K.qq 0) + K.ex 0 1 ^ 3 * (K.qq 3 - K.qq 0)), by
    rw [map_sub, map_sub, K.hNq1, K.hNq0]; ring⟩

omit [CharZero C] in
theorem relp1 : ∃ E : PowerSeries F, psD P.d (psD P.d (K.pp 3 - K.pp 2)) =
    z ^ δ * (-2 * K.s 1 ^ 3) * (K.pp 3 - K.pp 2) + z ^ (δ + 3 * n) * E :=
  ⟨(K.ex 0 1 ^ 3 * (K.pp 0 - K.pp 3) + K.ex 1 1 ^ 3 * (K.pp 1 - K.pp 3)) - (K.ex 0 0 ^ 3 * (K.pp 0 - K.pp 2) + K.ex 1 0 ^ 3 * (K.pp 1 - K.pp 2)), by
    rw [map_sub, map_sub, K.hNp3, K.hNp2]; ring⟩

omit [CharZero C] in
theorem relq1 : ∃ E : PowerSeries F, psD P.d (psD P.d (K.qq 3 - K.qq 2)) =
    z ^ δ * (-2 * K.s 1 ^ 3) * (K.qq 3 - K.qq 2) + z ^ (δ + 3 * n) * E :=
  ⟨(K.ex 0 1 ^ 3 * (K.qq 0 - K.qq 3) + K.ex 1 1 ^ 3 * (K.qq 1 - K.qq 3)) - (K.ex 0 0 ^ 3 * (K.qq 0 - K.qq 2) + K.ex 1 0 ^ 3 * (K.qq 1 - K.qq 2)), by
    rw [map_sub, map_sub, K.hNq3, K.hNq2]; ring⟩

/-- **The frame `W`** (Section 4.3, `sec:d2-tangent-binaries`): the center separation has affine components
with product one on the divisor, hence constant components. -/
theorem frame : K.cp * K.cq = 1 ∧ P.d K.cp = 0 ∧ P.d K.cq = 0 := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hpos : 2 * n ≠ 0 := by have := K.hn; omega
  have hs1ne : ev (K.s 1) ≠ 0 := by rw [K.ev_s1]; exact neg_ne_zero.mpr K.hs0_unit
  have hprod0 : ev (K.pp 1 - K.pp 0) * ev (K.qq 1 - K.qq 0) = 0 := by
    have h := congrArg ev K.hs0
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow hpos] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 K.hs0_unit)
  have hprod1 : ev (K.pp 3 - K.pp 2) * ev (K.qq 3 - K.qq 2) = 0 := by
    have h := congrArg ev K.hs1
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow hpos] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hs1ne)
  have hx := congrArg ev K.hp_sum
  have hy := congrArg ev K.hq_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_sub, map_zero, map_one] at hx hy hI hprod0 hprod1
  have hcc : K.cp * K.cq = 1 := by
    simp only [cp, cq, map_add]
    apply mul_left_cancel₀ h2F
    linear_combination 2 * hI - hprod0 - hprod1 - (ev (K.pp 2) + ev (K.pp 3)) * hy +
      (ev (K.qq 0) + ev (K.qq 1)) * hx
  have hz : (0 : F) ^ (δ + 3 * n) = 0 := zero_pow (by have := K.hn; omega)
  have hcp2 : P.d (P.d K.cp) = 0 := by
    have hc : psD P.d (psD P.d (K.pp 0 + K.pp 1)) = z ^ (δ + 3 * n) *
        ((K.ex 0 0 ^ 3 * (K.pp 2 - K.pp 0) + K.ex 0 1 ^ 3 * (K.pp 3 - K.pp 0)) +
          (K.ex 1 0 ^ 3 * (K.pp 2 - K.pp 1) + K.ex 1 1 ^ 3 * (K.pp 3 - K.pp 1))) := by
      rw [map_add, map_add, K.hNp0, K.hNp1]; ring
    have h := congrArg ev hc
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X, hz,
      zero_mul] at h
    exact h
  have hcq2 : P.d (P.d K.cq) = 0 := by
    have hc : psD P.d (psD P.d (K.qq 0 + K.qq 1)) = z ^ (δ + 3 * n) *
        ((K.ex 0 0 ^ 3 * (K.qq 2 - K.qq 0) + K.ex 0 1 ^ 3 * (K.qq 3 - K.qq 0)) +
          (K.ex 1 0 ^ 3 * (K.qq 2 - K.qq 1) + K.ex 1 1 ^ 3 * (K.qq 3 - K.qq 1))) := by
      rw [map_add, map_add, K.hNq0, K.hNq1]; ring
    have h := congrArg ev hc
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X, hz,
      zero_mul] at h
    exact h
  have hcq0 : K.cq ≠ 0 := right_ne_zero_of_mul_eq_one hcc
  have hcp0 : K.cp ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hfg : P.d (K.cp * K.cq) = 0 := by rw [hcc]; exact P.d.map_one_eq_zero
  exact ⟨hcc, const_of_affine_mul_const P.d hcq0 hcp2 hcq2 hfg,
    const_of_affine_mul_const P.d hcp0 hcq2 hcp2 (by rw [mul_comm]; exact hfg)⟩

/-- **Section 4.3 at the series level, same axis**: a divided flow-box system of two disjoint
nontrue binaries, both large in the plus component, is contradictory, given only that the limiting
large components `h, k` (in the frame of `W`) are not both constant and, for `δ = 0`, that `k` is
algebraic over `C(h)` (both live on the divisor curve). All leading-coefficient identities used by
`disjoint_delta_zero`, `disjoint_delta_small`, `disjoint_same_axis` are derived here. -/
theorem false_same_axis (h1 : ev (K.pp 1 - K.pp 0) ≠ 0) (h2 : ev (K.pp 3 - K.pp 2) ≠ 0)
    (hvar : ¬(P.d K.h = 0 ∧ P.d K.kS = 0))
    (halg : δ = 0 → IsAlgebraic (IntermediateField.adjoin C {K.h}) K.kS) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨hcc, hdcp, hdcq⟩ := K.frame
  have hcp0 : K.cp ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hcq0 : K.cq ≠ 0 := right_ne_zero_of_mul_eq_one hcc
  obtain ⟨E1, e1⟩ := K.relp0
  obtain ⟨Eb1, eb1⟩ := K.relq0
  obtain ⟨E2, e2⟩ := K.relp1
  obtain ⟨Eb2, eb2⟩ := K.relq1
  obtain ⟨hub1, hub2, -, o1, o2, o3, o4, hB, h3⟩ :=
    two_binaries P.d δ n K.hn K.hs0 K.hs1 h1 h2 K.hs0_unit K.hU e1 eb1 e2 eb2
  have hβ0 : (ev (K.s 0))⁻¹ ≠ 0 := inv_ne_zero K.hs0_unit
  set β := (ev (K.s 0))⁻¹ with hβdef
  have hh0 : K.h ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) hcp0
  have hk0 : K.kS ≠ 0 := div_ne_zero h2 hcp0
  have hh : P.d (P.d K.h) = Amul δ (ev (K.s 0)) * K.h := by
    unfold DisjointCore.h
    rw [d_div_of_const P.d hdcp, d_div_of_const P.d hdcp, map_neg, map_neg, o1]; ring
  have hp : P.d (P.d (β ^ 2 / K.h)) = Amul δ (ev (K.s 0)) * (β ^ 2 / K.h) := by
    have e : β ^ 2 / K.h = (-K.cp) * (β ^ 2 / ev (K.pp 1 - K.pp 0)) := by
      unfold DisjointCore.h; field_simp
    have hc : P.d (-K.cp) = 0 := by rw [map_neg, hdcp, neg_zero]
    rw [e, d_mul_of_const P.d hc, d_mul_of_const P.d hc, o2]; ring
  have hk : P.d (P.d K.kS) = -Amul δ (ev (K.s 0)) * K.kS := by
    unfold DisjointCore.kS
    rw [d_div_of_const P.d hdcp, d_div_of_const P.d hdcp, o3]; ring
  have hq : P.d (P.d (β ^ 2 / K.kS)) = -Amul δ (ev (K.s 0)) * (β ^ 2 / K.kS) := by
    have e : β ^ 2 / K.kS = K.cp * (β ^ 2 / ev (K.pp 3 - K.pp 2)) := by
      unfold DisjointCore.kS; field_simp
    rw [e, d_mul_of_const P.d hdcp, d_mul_of_const P.d hdcp, o4]; ring
  rcases Nat.eq_zero_or_pos δ with hδ | hδ
  · have hBz := hB (by have := K.hn; omega)
    exact disjoint_delta_zero P hh0 hk0 hβ0 hBz hh hp hk hq hvar (halg hδ)
  · have hA : Amul δ (ev (K.s 0)) = 0 := by
      unfold Amul; simp only [Nat.pos_iff_ne_zero.mp hδ, ↓reduceIte]
    rw [hA] at hh hp hk hq
    rw [zero_mul] at hh hp
    rw [neg_zero, zero_mul] at hk hq
    rcases Nat.lt_or_ge δ n with hlt | hge
    · exact disjoint_delta_small P.d hh0 hk0 hβ0 (hB hlt) hh hp hk hq hvar
    · have hx := congrArg ev K.hp_sum
      have hy := congrArg ev K.hq_sum
      simp only [map_add, map_zero] at hx hy
      rw [map_sub] at hub1 hub2
      have hcc' : (ev (K.pp 0) + ev (K.pp 1)) * (ev (K.qq 0) + ev (K.qq 1)) = 1 := by
        have := hcc; simp only [cp, cq, map_add] at this; exact this
      obtain ⟨q00, q01, q10, q11⟩ := ext_sq_same hx hy hub1 hub2 hcc'
      have f00 := congrArg ev K.hex00
      have f01 := congrArg ev K.hex01
      have f10 := congrArg ev K.hex10
      have f11 := congrArg ev K.hex11
      simp only [map_mul, map_pow, map_sub, map_one] at f00 f01 f10 f11
      obtain ⟨n00, r00⟩ := inv_sq_of_mul f00
      obtain ⟨n01, r01⟩ := inv_sq_of_mul f01
      obtain ⟨n10, r10⟩ := inv_sq_of_mul f10
      obtain ⟨n11, r11⟩ := inv_sq_of_mul f11
      let ρ : Fin 2 → Fin 2 → F := ![![(K.e 0 0)⁻¹, (K.e 0 1)⁻¹], ![(K.e 1 1)⁻¹, (K.e 1 0)⁻¹]]
      have hsg0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
      have hsg1 : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
      have hρ0 : ∀ i j, ρ i j ≠ 0 := by
        intro i j
        fin_cases i <;> fin_cases j <;> [exact n00; exact n01; exact n11; exact n10]
      have hρ : ∀ i j, ρ i j ^ 2 = 1 + algebraMap C F (sg i) * (K.h + algebraMap C F (sg j) * K.kS) / 2 := by
        intro i j
        fin_cases i <;> fin_cases j
        · show (ev (K.ex 0 0))⁻¹ ^ 2 = 1 + algebraMap C F (sg 0) * (K.h + algebraMap C F (sg 0) * K.kS) / 2
          rw [r00, q00]
          simp only [DisjointCore.h, DisjointCore.kS, DisjointCore.cp, map_add,
            map_sub, map_one, hsg0]
          ring
        · show (ev (K.ex 0 1))⁻¹ ^ 2 = 1 + algebraMap C F (sg 0) * (K.h + algebraMap C F (sg 1) * K.kS) / 2
          rw [r01, q01]
          simp only [DisjointCore.h, DisjointCore.kS, DisjointCore.cp, map_add,
            map_sub, map_neg, map_one, hsg0, hsg1]
          ring
        · show (ev (K.ex 1 1))⁻¹ ^ 2 = 1 + algebraMap C F (sg 1) * (K.h + algebraMap C F (sg 0) * K.kS) / 2
          rw [r11, q11]
          simp only [DisjointCore.h, DisjointCore.kS, DisjointCore.cp, map_add,
            map_sub, map_neg, map_one, hsg0, hsg1]
          ring
        · show (ev (K.ex 1 0))⁻¹ ^ 2 = 1 + algebraMap C F (sg 1) * (K.h + algebraMap C F (sg 1) * K.kS) / 2
          rw [r10, q10]
          simp only [DisjointCore.h, DisjointCore.kS, DisjointCore.cp, map_add,
            map_sub, map_neg, map_one, hsg1]
          ring
      have hsum : ∑ i, ∑ j, (ρ i j)⁻¹ = K.e 0 0 + K.e 0 1 + K.e 1 0 + K.e 1 1 := by
        simp only [Fin.sum_univ_two]
        show ((K.e 0 0)⁻¹)⁻¹ + ((K.e 0 1)⁻¹)⁻¹ + (((K.e 1 1)⁻¹)⁻¹ + ((K.e 1 0)⁻¹)⁻¹) = _
        simp only [inv_inv]; ring
      have h3' := h3 hge
      have hV : ev (PowerSeries.C (algebraMap C F K.U) -
          (K.ex 0 0 + K.ex 0 1 + K.ex 1 0 + K.ex 1 1)) =
          algebraMap C F K.U - (K.e 0 0 + K.e 0 1 + K.e 1 0 + K.e 1 1) := by
        simp only [map_sub, map_add, PowerSeries.constantCoeff_C, DisjointCore.e]
      rw [hV, ← hsum] at h3'
      have hlam : algebraMap C F (if δ = n then 2 else 0) = (if δ = n then (2 : F) else 0) := by
        by_cases hd : δ = n
        · simp only [hd, ↓reduceIte]; exact map_ofNat (algebraMap C F) 2
        · simp only [hd, ↓reduceIte]; exact map_zero _
      refine disjoint_same_axis P hh0 hk0 hβ0 hh hp hk hq hvar ρ hρ0 hρ K.U
        (if δ = n then 2 else 0) ?_
      rw [hlam]; exact h3'

/-- **Section 4.3 at the series level, opposite axes**: as `false_same_axis`, the second binary
being large in the minus component. -/
theorem false_opposite_axes (h1 : ev (K.pp 1 - K.pp 0) ≠ 0) (h2 : ev (K.qq 3 - K.qq 2) ≠ 0)
    (hvar : ¬(P.d K.h = 0 ∧ P.d K.kO = 0))
    (halg : δ = 0 → IsAlgebraic (IntermediateField.adjoin C {K.h}) K.kO) : False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨hcc, hdcp, hdcq⟩ := K.frame
  have hcp0 : K.cp ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hcq0 : K.cq ≠ 0 := right_ne_zero_of_mul_eq_one hcc
  obtain ⟨E1, e1⟩ := K.relp0
  obtain ⟨Eb1, eb1⟩ := K.relq0
  obtain ⟨E2, e2⟩ := K.relp1
  obtain ⟨Eb2, eb2⟩ := K.relq1
  have hs1' : K.s 1 ^ 2 * ((K.qq 3 - K.qq 2) * (K.pp 3 - K.pp 2)) = z ^ (2 * n) := by
    rw [mul_comm (K.qq 3 - K.qq 2)]; exact K.hs1
  obtain ⟨hub1, hub2, -, o1, o2, o3, o4, hB, h3⟩ :=
    two_binaries P.d δ n K.hn K.hs0 hs1' h1 h2 K.hs0_unit K.hU e1 eb1 eb2 e2
  have hβ0 : (ev (K.s 0))⁻¹ ≠ 0 := inv_ne_zero K.hs0_unit
  set β := (ev (K.s 0))⁻¹ with hβdef
  have hh0 : K.h ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) hcp0
  have hk0 : K.kO ≠ 0 := div_ne_zero h2 hcq0
  have hh : P.d (P.d K.h) = Amul δ (ev (K.s 0)) * K.h := by
    unfold DisjointCore.h
    rw [d_div_of_const P.d hdcp, d_div_of_const P.d hdcp, map_neg, map_neg, o1]; ring
  have hp : P.d (P.d (β ^ 2 / K.h)) = Amul δ (ev (K.s 0)) * (β ^ 2 / K.h) := by
    have e : β ^ 2 / K.h = (-K.cp) * (β ^ 2 / ev (K.pp 1 - K.pp 0)) := by
      unfold DisjointCore.h; field_simp
    have hc : P.d (-K.cp) = 0 := by rw [map_neg, hdcp, neg_zero]
    rw [e, d_mul_of_const P.d hc, d_mul_of_const P.d hc, o2]; ring
  have hk : P.d (P.d K.kO) = -Amul δ (ev (K.s 0)) * K.kO := by
    unfold DisjointCore.kO
    rw [d_div_of_const P.d hdcq, d_div_of_const P.d hdcq, o3]; ring
  have hq : P.d (P.d (β ^ 2 / K.kO)) = -Amul δ (ev (K.s 0)) * (β ^ 2 / K.kO) := by
    have e : β ^ 2 / K.kO = K.cq * (β ^ 2 / ev (K.qq 3 - K.qq 2)) := by
      unfold DisjointCore.kO; field_simp
    rw [e, d_mul_of_const P.d hdcq, d_mul_of_const P.d hdcq, o4]; ring
  rcases Nat.eq_zero_or_pos δ with hδ | hδ
  · have hBz := hB (by have := K.hn; omega)
    exact disjoint_delta_zero P hh0 hk0 hβ0 hBz hh hp hk hq hvar (halg hδ)
  · have hA : Amul δ (ev (K.s 0)) = 0 := by
      unfold Amul; simp only [Nat.pos_iff_ne_zero.mp hδ, ↓reduceIte]
    rw [hA] at hh hp hk hq
    rw [zero_mul] at hh hp
    rw [neg_zero, zero_mul] at hk hq
    rcases Nat.lt_or_ge δ n with hlt | hge
    · exact disjoint_delta_small P.d hh0 hk0 hβ0 (hB hlt) hh hp hk hq hvar
    · have hx := congrArg ev K.hp_sum
      have hy := congrArg ev K.hq_sum
      simp only [map_add, map_zero] at hx hy
      rw [map_sub] at hub1 hub2
      have hcc' : (ev (K.pp 0) + ev (K.pp 1)) * (ev (K.qq 0) + ev (K.qq 1)) = 1 := by
        have := hcc; simp only [cp, cq, map_add] at this; exact this
      obtain ⟨q00, q01, q10, q11⟩ := ext_sq_opp hx hy hub1 hub2 hcc'
      have f00 := congrArg ev K.hex00
      have f01 := congrArg ev K.hex01
      have f10 := congrArg ev K.hex10
      have f11 := congrArg ev K.hex11
      simp only [map_mul, map_pow, map_sub, map_one] at f00 f01 f10 f11
      obtain ⟨n00, r00⟩ := inv_sq_of_mul f00
      obtain ⟨n01, r01⟩ := inv_sq_of_mul f01
      obtain ⟨n10, r10⟩ := inv_sq_of_mul f10
      obtain ⟨n11, r11⟩ := inv_sq_of_mul f11
      let ρ : Fin 2 → Fin 2 → F := ![![(K.e 0 0)⁻¹, (K.e 0 1)⁻¹], ![(K.e 1 0)⁻¹, (K.e 1 1)⁻¹]]
      have hsg0 : (sg (0 : Fin 2) : C) = 1 := by simp [sg]
      have hsg1 : (sg (1 : Fin 2) : C) = -1 := by simp [sg]
      have hρ0 : ∀ i j, ρ i j ≠ 0 := by
        intro i j
        fin_cases i <;> fin_cases j <;> [exact n00; exact n01; exact n10; exact n11]
      have hρ : ∀ i j, ρ i j ^ 2 = (1 + algebraMap C F (sg i) * K.h / 2) * (1 + algebraMap C F (sg j) * K.kO / 2) := by
        intro i j
        fin_cases i <;> fin_cases j
        · show (ev (K.ex 0 0))⁻¹ ^ 2 = (1 + algebraMap C F (sg 0) * K.h / 2) * (1 + algebraMap C F (sg 0) * K.kO / 2)
          rw [r00, q00]
          simp only [DisjointCore.h, DisjointCore.kO, DisjointCore.cp, DisjointCore.cq, map_add,
            map_sub, map_one, hsg0]
          ring
        · show (ev (K.ex 0 1))⁻¹ ^ 2 = (1 + algebraMap C F (sg 0) * K.h / 2) * (1 + algebraMap C F (sg 1) * K.kO / 2)
          rw [r01, q01]
          simp only [DisjointCore.h, DisjointCore.kO, DisjointCore.cp, DisjointCore.cq, map_add,
            map_sub, map_neg, map_one, hsg0, hsg1]
          ring
        · show (ev (K.ex 1 0))⁻¹ ^ 2 = (1 + algebraMap C F (sg 1) * K.h / 2) * (1 + algebraMap C F (sg 0) * K.kO / 2)
          rw [r10, q10]
          simp only [DisjointCore.h, DisjointCore.kO, DisjointCore.cp, DisjointCore.cq, map_add,
            map_sub, map_neg, map_one, hsg0, hsg1]
          ring
        · show (ev (K.ex 1 1))⁻¹ ^ 2 = (1 + algebraMap C F (sg 1) * K.h / 2) * (1 + algebraMap C F (sg 1) * K.kO / 2)
          rw [r11, q11]
          simp only [DisjointCore.h, DisjointCore.kO, DisjointCore.cp, DisjointCore.cq, map_add,
            map_sub, map_neg, map_one, hsg1]
          ring
      have hsum : ∑ i, ∑ j, (ρ i j)⁻¹ = K.e 0 0 + K.e 0 1 + K.e 1 0 + K.e 1 1 := by
        simp only [Fin.sum_univ_two]
        show ((K.e 0 0)⁻¹)⁻¹ + ((K.e 0 1)⁻¹)⁻¹ + (((K.e 1 0)⁻¹)⁻¹ + ((K.e 1 1)⁻¹)⁻¹) = _
        simp only [inv_inv]; ring
      have h3' := h3 hge
      have hV : ev (PowerSeries.C (algebraMap C F K.U) -
          (K.ex 0 0 + K.ex 0 1 + K.ex 1 0 + K.ex 1 1)) =
          algebraMap C F K.U - (K.e 0 0 + K.e 0 1 + K.e 1 0 + K.e 1 1) := by
        simp only [map_sub, map_add, PowerSeries.constantCoeff_C, DisjointCore.e]
      rw [hV, ← hsum] at h3'
      have hlam : algebraMap C F (if δ = n then 2 else 0) = (if δ = n then (2 : F) else 0) := by
        by_cases hd : δ = n
        · simp only [hd, ↓reduceIte]; exact map_ofNat (algebraMap C F) 2
        · simp only [hd, ↓reduceIte]; exact map_zero _
      refine disjoint_opposite_axes P hh0 hk0 hβ0 hh hp hk hq hvar ρ hρ0 hρ K.U
        (if δ = n then 2 else 0) ?_
      rw [hlam]; exact h3'

end DisjointCore

end Core

end DimTwoTangent
end Saari.EqualMass
