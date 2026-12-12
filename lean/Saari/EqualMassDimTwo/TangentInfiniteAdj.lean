import Saari.EqualMassDimTwo.TangentInfiniteCompl

/-!
# Equal-Mass (`no_dim_two`): four maximal poles with adjacent zeros (`0 sorry`)

`saari_equal_mass.tex` Section 4.8 (`sec:d2-tangent-four-adjacent`), at the level of the leading flow-box
coefficients.  Notation of the TeX: `h, k` the leading large relative components of the two vanishing
edges `12, 13` in the rescaled system, `B = β²` their common divided squared length, `B/h`, `B/k` the
divided small components, `(x, y)` the rescaled position of body four relative to body one,
`T = h k`, `j = δ - r`.  The four leading pole squares are `adjSq = (-hk, xy, (x-h)y, x(y-k))` and the
leading inertia equation is `3xy - hy - kx - hk = 0`, i.e. `(3x-h)(3y-k) = 4hk`.

* `adjacent_critical_inf` (`δ = r`, Section `sec:d2-tangent-four-adjacent`; the critical-order exclusion of Section 4.5,
  `sec:d2-tangent-adjacent`): `(B/h)'' = k B^{-3/2}`, `(B/k)'' = -h B^{-3/2}` with affine `h, k` is impossible.
  (Proved without the "simple root" comparison: the identities `3 T B' = 4 T' B`,
  `3 T³ B^{-3/2} = W₀ T' B` give `3 T T'' + T'² = 0`, hence `T' = 0` and `W₀ = 0`.)
* `four_pole_adj_small` (`0 < j < s`, Section `sec:d2-tangent-four-adjacent`): `4 T' B = 3 T B'` makes `h, k, B, x, y`
  constant.
* `four_pole_adj_large` (`j ≥ s`, Section `sec:d2-tangent-four-adjacent`): the order-`s` comparison
  `-2 (U β³)''' = λ (4 T' β⁻³ - 3 T β⁻⁵ B')` and the order-`s+n` comparison `hY`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Polynomial

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The four leading pole squares `-hk, xy, (x-h)y, x(y-k)` (Section 4.8, `sec:d2-tangent-four-adjacent`). -/
def adjSq (h k x y : F) : Fin 4 → F := ![-(h * k), x * y, (x - h) * y, x * (y - k)]

omit [CharZero C] in
lemma ofNat_ne_zero_F [CharZero C] (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ≠ 0 := by
  rw [← map_ofNat (algebraMap C F) n]
  exact (_root_.map_ne_zero _).mpr (OfNat.ofNat_ne_zero n)

/-! ## The critical order `δ = r` -/

private lemma adjacent_critical_jet (D : Derivation C F F) {h h1 k k1 B B1 B2 E E1 : F}
    (dh : D h = h1) (dh1 : D h1 = 0) (dk : D k = k1) (dk1 : D k1 = 0)
    (dB : D B = B1) (dB1 : D B1 = B2) (dE : D E = E1)
    (hE : 2 * (B * E1) = -3 * (B1 * E))
    (I : h ^ 3 * (k * E) = h ^ 2 * B2 - 2 * h * h1 * B1 + 2 * h1 ^ 2 * B)
    (II : -(k ^ 3 * (h * E)) = k ^ 2 * B2 - 2 * k * k1 * B1 + 2 * k1 ^ 2 * B)
    (hh0 : h ≠ 0) (hk0 : k ≠ 0) (hB0 : B ≠ 0) (hE0 : E ≠ 0) : False := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have h5 : (5 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 5
  have d2 : D (2 : F) = 0 := d_ofNat_inf D 2
  have d3 : D (3 : F) = 0 := d_ofNat_inf D 3
  have d4 : D (4 : F) = 0 := d_ofNat_inf D 4
  have hT0 : h * k ≠ 0 := mul_ne_zero hh0 hk0
  by_cases hW : k1 * h - h1 * k = 0
  · have : 2 * ((h * k) ^ 3 * E) = 0 := by
      linear_combination k ^ 2 * I - h ^ 2 * II
        + 2 * ((h * k) * B1 - (h1 * k + h * k1) * B) * hW
    exact mul_ne_zero h2 (mul_ne_zero (pow_ne_zero 3 hT0) hE0) this
  have Bc : (h * k) ^ 3 * E = (k1 * h - h1 * k) * ((h * k) * B1 - (h1 * k + h * k1) * B) :=
    mul_left_cancel₀ h2 (by linear_combination k ^ 2 * I - h ^ 2 * II)
  have A : 2 * ((h * k) ^ 2 * B2 - (h * k) * (h1 * k + h * k1) * B1
      + (h1 ^ 2 * k ^ 2 + k1 ^ 2 * h ^ 2) * B) = 0 := by
    linear_combination -(k ^ 2) * I - h ^ 2 * II
  have dBc := congrArg D Bc
  simp only [D.leibniz, D.leibniz_pow, map_add, map_sub, smul_eq_mul, nsmul_eq_mul, dh, dh1, dk,
    dk1, dB, dB1, dE, mul_zero, add_zero, zero_add] at dBc
  push_cast at dBc
  have key : (h * k) ^ 3 * E * (4 * B * (h1 * k + h * k1) - 3 * (h * k) * B1) = 0 := by
    linear_combination 2 * B * (h * k) * dBc - (h * k) ^ 4 * hE + B * (k1 * h - h1 * k) * A
      - 2 * B * (h1 * k + h * k1) * Bc
  have Cc : 3 * (h * k) * B1 = 4 * (h1 * k + h * k1) * B := by
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero (pow_ne_zero 3 hT0) hE0)
    linear_combination -this
  have R : 3 * ((h * k) ^ 3 * E) = (k1 * h - h1 * k) * (h1 * k + h * k1) * B := by
    linear_combination 3 * Bc + (k1 * h - h1 * k) * Cc
  have dR := congrArg D R
  simp only [D.leibniz, D.leibniz_pow, map_add, map_sub, smul_eq_mul, nsmul_eq_mul, dh, dh1, dk,
    dk1, dB, dE, d3, mul_zero, add_zero, zero_add] at dR
  push_cast at dR
  have Qk : 2 * B ^ 2 * (k1 * h - h1 * k) *
      (3 * (h * k) * (2 * h1 * k1) + (h1 * k + h * k1) ^ 2) = 0 := by
    linear_combination -3 * (2 * B * (h * k)) * dR + 9 * (h * k) ^ 4 * hE
      - (9 * (h * k) ^ 3 * E + 2 * B * (k1 * h - h1 * k) * (h1 * k + h * k1)) * Cc
      + 6 * B * (h1 * k + h * k1) * R
  have Qc : 3 * (h * k) * (2 * h1 * k1) + (h1 * k + h * k1) ^ 2 = 0 :=
    (mul_eq_zero.mp Qk).resolve_left (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hB0)) hW)
  have dQ := congrArg D Qc
  simp only [D.leibniz, D.leibniz_pow, map_add, map_zero, smul_eq_mul, nsmul_eq_mul, dh,
    dh1, dk, dk1, d2, d3, mul_zero, add_zero, zero_add] at dQ
  push_cast at dQ
  have Q5 : 5 * ((h1 * k + h * k1) * (2 * (h1 * k1))) = 0 := by linear_combination dQ
  have T1z : h1 * k + h * k1 = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp Q5).resolve_left h5) with h0 | h0
    · exact h0
    · have : (h1 * k + h * k1) ^ 2 = 0 := by linear_combination Qc - 3 * (h * k) * h0
      exact pow_eq_zero_iff two_ne_zero |>.mp this
  have dT := congrArg D T1z
  simp only [D.leibniz, map_add, map_zero, smul_eq_mul, dh, dh1, dk, dk1, mul_zero, 
    add_zero, zero_add] at dT
  have hk1 : h1 * k1 = 0 := by
    have : 2 * (h1 * k1) = 0 := by linear_combination dT
    exact (mul_eq_zero.mp this).resolve_left h2
  rcases mul_eq_zero.mp hk1 with h0 | h0
  · have : h * k1 = 0 := by rw [h0] at T1z; linear_combination T1z
    have hk10 := (mul_eq_zero.mp this).resolve_left hh0
    exact hW (by rw [h0, hk10]; ring)
  · have : h1 * k = 0 := by rw [h0] at T1z; linear_combination T1z
    have hh10 := (mul_eq_zero.mp this).resolve_right hk0
    exact hW (by rw [h0, hh10]; ring)

omit [CharZero C] in
/-- product relations of a pair `h`, `p = B/h`. -/
private lemma pair_second (D : Derivation C F F) {h p B R : F} (hpB : h * p = B)
    (hh : D (D h) = 0) (hp : D (D p) = R) :
    h ^ 3 * R = h ^ 2 * D (D B) - 2 * h * D h * D B + 2 * D h ^ 2 * B := by
  have e1 : h * D p + p * D h = D B := by
    rw [← hpB, D.leibniz, smul_eq_mul, smul_eq_mul]
  have e2 : 2 * (D h * D p) + h * R = D (D B) := by
    rw [← e1, map_add, D.leibniz, D.leibniz, hh, hp]
    simp only [smul_eq_mul]; ring
  linear_combination h ^ 2 * e2 - 2 * h * D h * e1 + 2 * D h ^ 2 * hpB

/-- **Section 4.8 at the critical order `δ = r`** (Section `sec:d2-tangent-four-adjacent`; Section 4.5, `sec:d2-tangent-adjacent`).
The divided small components satisfy `(B/h)'' = k B^{-3/2}`, `(B/k)'' = -h B^{-3/2}` (`β⁻³` is the
signed branch of `B^{-3/2}`) and `h, k` are affine: impossible, for proportional factors (including
two constants) by the opposite force signs, and for nonproportional ones by differentiating the
resulting identities. -/
theorem adjacent_critical_inf (D : Derivation C F F) {h k β : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hh : D (D h) = 0) (hk : D (D k) = 0)
    (hp : D (D (β ^ 2 / h)) = k * β⁻¹ ^ 3) (hq : D (D (β ^ 2 / k)) = -(h * β⁻¹ ^ 3)) : False := by
  have hpB : h * (β ^ 2 / h) = β ^ 2 := by field_simp
  have hqB : k * (β ^ 2 / k) = β ^ 2 := by field_simp
  have hE : 2 * (β ^ 2 * D (β⁻¹ ^ 3)) = -3 * (D (β ^ 2) * β⁻¹ ^ 3) := by
    simp only [D.leibniz_pow, D.leibniz_inv, smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  refine adjacent_critical_jet D (h := h) (h1 := D h) (k := k) (k1 := D k) (B := β ^ 2)
    (B1 := D (β ^ 2)) (B2 := D (D (β ^ 2))) (E := β⁻¹ ^ 3) (E1 := D (β⁻¹ ^ 3))
    rfl hh rfl hk rfl rfl rfl hE ?_ ?_ hh0 hk0 (pow_ne_zero 2 hβ0)
    (pow_ne_zero 3 (inv_ne_zero hβ0))
  · exact pair_second D hpB hh hp
  · have := pair_second D hqB hk hq
    linear_combination this

/-! ## Constant ratios -/

omit [CharZero C] in
lemma d_div_eq_zero (D : Derivation C F F) {a b : F} (ha : D a = 0) (hb : D b = 0) :
    D (a / b) = 0 := by
  rw [D.leibniz_div, ha, hb]; simp

omit [CharZero C] in
lemma d_mul_zero (D : Derivation C F F) {a b : F} (ha : D a = 0) (hb : D b = 0) :
    D (a * b) = 0 := by
  rw [D.leibniz, ha, hb]; simp

/-- affine `x` from `3x - h` constant-type data: `D (x + x + x - h) = 0` and `D h = 0`. -/
private lemma d_eq_zero_of_triple (D : Derivation C F F) {x h : F} (h1 : D (x + x + x - h) = 0)
    (hh : D h = 0) : D x = 0 := by
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  rw [map_sub, map_add, map_add, hh, sub_zero] at h1
  have : 3 * D x = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left h3

/-- If `h, k` are constant, the inertia equation makes `x, y` constant, hence all ratios of the
four leading pole squares (Section 4.8, `sec:d2-tangent-four-adjacent`). -/
theorem adj_ratios_const_of_const (D : Derivation C F F) {h k x y : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (dh : D h = 0) (dk : D k = 0) (hx : D (D x) = 0) (hy : D (D y) = 0)
    (hin : 3 * x * y - h * y - k * x - h * k = 0) (i j : Fin 4) :
    D (adjSq h k x y i / adjSq h k x y j) = 0 := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have hfg : (x + x + x - h) * (y + y + y - k) = (h * k) + (h * k) + (h * k) + (h * k) := by
    linear_combination 3 * hin
  have hne : (x + x + x - h) * (y + y + y - k) ≠ 0 := by
    rw [hfg]
    have : (h * k) + (h * k) + (h * k) + (h * k) = 2 * 2 * (h * k) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero hh0 hk0)
  have hf2 : D (D (x + x + x - h)) = 0 := by
    simp only [map_add, map_sub, hx, dh, add_zero, sub_zero]
  have hg2 : D (D (y + y + y - k)) = 0 := by
    simp only [map_add, map_sub, hy, dk, add_zero, sub_zero]
  have hprod : D ((x + x + x - h) * (y + y + y - k)) = 0 := by
    rw [hfg]; simp only [map_add, D.leibniz, dh, dk, smul_zero, add_zero]
  have hprod' : D ((y + y + y - k) * (x + x + x - h)) = 0 := by rw [mul_comm]; exact hprod
  have dx : D x = 0 := d_eq_zero_of_triple D
    (const_of_affine_mul_const D (right_ne_zero_of_mul hne) hf2 hg2 hprod) dh
  have dy : D y = 0 := d_eq_zero_of_triple D
    (const_of_affine_mul_const D (left_ne_zero_of_mul hne) hg2 hf2 hprod') dk
  have hall : ∀ i, D (adjSq h k x y i) = 0 := by
    intro i
    fin_cases i <;>
      simp [adjSq, D.leibniz, dh, dk, dx, dy]
  exact d_div_eq_zero D (hall i) (hall j)

/-! ## `0 < j < s` -/

private lemma const_of_four_three (D : Derivation C F F) {T T1 T2 B B1 B2 : F}
    (dT : D T = T1) (dT1 : D T1 = T2) (dT2 : D T2 = 0)
    (dB : D B = B1) (dB1 : D B1 = B2) (dB2 : D B2 = 0) (hT0 : T ≠ 0) (hB0 : B ≠ 0)
    (u : 4 * T1 * B = 3 * T * B1) : T1 = 0 ∧ B1 = 0 := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  have h4 : (4 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 4
  have h5 : (5 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 5
  have d3 : D (3 : F) = 0 := d_ofNat_inf D 3
  have d4 : D (4 : F) = 0 := d_ofNat_inf D 4
  have u1 := congrArg D u
  simp only [D.leibniz, smul_eq_mul, dT, dT1, dB, dB1, d3, d4, mul_zero,
    add_zero] at u1
  have u2 := congrArg D u1
  simp only [D.leibniz, smul_eq_mul, dT, dT1, dT2, dB, dB1, dB2, d3, d4, map_add, mul_zero,
    add_zero, zero_add] at u2
  have u3 := congrArg D u2
  simp only [D.leibniz, smul_eq_mul, dT1, dT2, dB1, dB2, d3, d4, map_add, mul_zero,
    add_zero, zero_add] at u3
  have e1 : 4 * T2 * B + T1 * B1 - 3 * T * B2 = 0 := by linear_combination u1
  have e2 : 5 * T2 * B1 - 2 * T1 * B2 = 0 := by linear_combination u2
  have e3 : 3 * (T2 * B2) = 0 := by linear_combination u3
  have fin : T1 = 0 → T1 = 0 ∧ B1 = 0 := by
    intro hT1
    refine ⟨hT1, ?_⟩
    have : 3 * T * B1 = 0 := by rw [hT1] at u; linear_combination -u
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h3 hT0)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left h3) with hT2 | hB2
  · have : 2 * (T1 * B2) = 0 := by rw [hT2] at e2; linear_combination -e2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2) with hT1 | hB2
    · exact fin hT1
    · have : T1 * B1 = 0 := by rw [hT2, hB2] at e1; linear_combination e1
      rcases mul_eq_zero.mp this with hT1 | hB1
      · exact fin hT1
      · refine ⟨?_, hB1⟩
        have : 4 * T1 * B = 0 := by rw [hB1] at u; linear_combination u
        rcases mul_eq_zero.mp this with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_left h4
        · exact absurd h0 hB0
  · by_cases hT2 : T2 = 0
    · have : T1 * B1 = 0 := by rw [hT2, hB2] at e1; linear_combination e1
      rcases mul_eq_zero.mp this with hT1 | hB1
      · exact fin hT1
      · refine ⟨?_, hB1⟩
        have : 4 * T1 * B = 0 := by rw [hB1] at u; linear_combination u
        rcases mul_eq_zero.mp this with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_left h4
        · exact absurd h0 hB0
    · exfalso
      have : 5 * T2 * B1 = 0 := by rw [hB2] at e2; linear_combination e2
      have hB1 : B1 = 0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero h5 hT2)
      have : 4 * T2 * B = 0 := by rw [hB1, hB2] at e1; linear_combination e1
      exact mul_ne_zero (mul_ne_zero h4 hT2) hB0 this

omit [CharZero C] in
/-- jets of a product of two affine functions. -/
private lemma affine_mul_jets (D : Derivation C F F) {f g : F} (hf : D (D f) = 0)
    (hg : D (D g) = 0) :
    D (D (f * g)) = D f * D g + D f * D g ∧ D (D f * D g + D f * D g) = 0 := by
  constructor
  · simp only [D.leibniz, map_add, hf, hg, smul_eq_mul, mul_zero]
    ring
  · simp only [D.leibniz, map_add, hf, hg, smul_eq_mul, mul_zero, add_zero]

/-- **Section 4.8, `0 < j < s`** (Section `sec:d2-tangent-four-adjacent`). The four limiting components are affine, the
leading comparison is `4 T' B = 3 T B'` (`B³ ∝ T⁴`), `x, y` are affine with the inertia equation:
then `h, k, B, x, y` are constant and no ratio of the leading pole squares varies. -/
theorem four_pole_adj_small (D : Derivation C F F) {h k β x y : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : D (D h) = 0) (hp : D (D (β ^ 2 / h)) = 0)
    (hk : D (D k) = 0)
    (hx : D (D x) = 0) (hy : D (D y) = 0)
    (hin : 3 * x * y - h * y - k * x - h * k = 0)
    (hTB : 4 * D (h * k) * β ^ 2 = 3 * (h * k) * D (β ^ 2))
    (hvar : ∃ i j, D (adjSq h k x y i / adjSq h k x y j) ≠ 0) : False := by
  have hpB : β ^ 2 = h * (β ^ 2 / h) := by field_simp
  obtain ⟨t1, t2⟩ := affine_mul_jets D hh hk
  have b12 := affine_mul_jets D hh hp
  rw [← hpB] at b12
  obtain ⟨hT1, -⟩ := const_of_four_three D (T := h * k) rfl t1 t2 (B := β ^ 2) rfl b12.1 b12.2
    (mul_ne_zero hh0 hk0) (pow_ne_zero 2 hβ0) hTB
  have dh : D h = 0 := const_of_affine_mul_const D hk0 hh hk hT1
  have dk : D k = 0 := const_of_affine_mul_const D hh0 hk hh (by rw [mul_comm]; exact hT1)
  obtain ⟨i, j, hij⟩ := hvar
  exact hij (adj_ratios_const_of_const D hh0 hk0 dh dk hx hy hin i j)

/-! ## `j ≥ s` -/

private lemma quad_jet (D : Derivation C F F) {T T1 T2 B B1 B2 u l : F}
    (dT : D T = T1) (dT1 : D T1 = T2) (dT2 : D T2 = 0)
    (dB : D B = B1) (dB1 : D B1 = B2) (dB2 : D B2 = 0) (du : D u = 0) (dl : D l = 0)
    (hu0 : u ≠ 0) (hB1 : B1 ≠ 0)
    (M : u * (B * (3 * B1 ^ 3 - 18 * B * B1 * B2)) = 4 * l * (4 * T1 * B - 3 * T * B1)) :
    B2 = 0 := by
  have d3 : D (3 : F) = 0 := d_ofNat_inf D 3
  have d4 : D (4 : F) = 0 := d_ofNat_inf D 4
  have d18 : D (18 : F) = 0 := d_ofNat_inf D 18
  have d2 : D (2 : F) = 0 := d_ofNat_inf D 2
  have d1 : D (1 : F) = 0 := D.map_one_eq_zero
  have m1 := congrArg D M
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, dT, dT1, dB, dB1, dB2, du,
    dl, d3, d4, d18, map_sub, mul_zero, add_zero, zero_add] at m1
  push_cast at m1
  have m2 := congrArg D m1
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, dT, dT1, dT2, dB, dB1, dB2, du,
    dl, d3, d4, d18, map_add, map_sub, mul_zero, add_zero, zero_add] at m2
  push_cast at m2
  have m3 := congrArg D m2
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, dT1, dT2, dB, dB1, dB2, du,
    dl, d3, d4, d18, map_add, map_sub, mul_zero, add_zero, zero_add, 
    d2] at m3
  push_cast at m3
  have m4 := congrArg D m3
  simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, dT2, dB, dB1, dB2, du,
    dl, d3, d4, d18, map_add, map_sub, mul_zero, add_zero, zero_add, sub_zero,
    d1, d2] at m4
  push_cast at m4
  have e4 : 360 * (u * B1 * B2 ^ 3) = 0 := by linear_combination -m4
  have h360 : (360 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 360
  have := (mul_eq_zero.mp e4).resolve_left h360
  exact pow_eq_zero_iff three_ne_zero |>.mp
    ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hu0 hB1))

/-- **Final step of Section 4.8** (Section `sec:d2-tangent-four-adjacent`): `h` varies and is proportional to `B`
(`B/h` constant), `k` is constant. Either `3y - k` is constant and all four leading pole squares are
proportional to `h`, or `3x - h = c` is constant and at the point `h = -c` the squares `xy`,
`x(y-k)` have uncancelled reciprocal poles. -/
private theorem adj_final_core (P : FlowCoeff C F) {h k β x y : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0) (hh : P.d (P.d h) = 0) (dh : P.d h ≠ 0) (dk : P.d k = 0)
    (dp : P.d (β ^ 2 / h) = 0) (hx : P.d (P.d x) = 0) (hy : P.d (P.d y) = 0)
    (hin : 3 * x * y - h * y - k * x - h * k = 0)
    (hvar : ∃ i j, P.d (adjSq h k x y i / adjSq h k x y j) ≠ 0)
    (γ : C) (ρ : Fin 4 → F) (hρ0 : ∀ i, ρ i ≠ 0)
    (hρ : ∀ i, ρ i ^ 2 = algebraMap C F γ * adjSq h k x y i)
    (hY : ∀ (BP : C[X]) (x₀ : C), β ^ 2 = aeval P.ξ BP → BP.eval x₀ ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1) : False := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  set f := x + x + x - h with hf
  set g := y + y + y - k with hg
  have hfg : f * g = 4 * (h * k) := by rw [hf, hg]; linear_combination 3 * hin
  have hfg0 : f * g ≠ 0 := by
    rw [hfg]; exact mul_ne_zero (ofNat_ne_zero_F (C := C) 4) (mul_ne_zero hh0 hk0)
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
  have hf2 : P.d (P.d f) = 0 := by
    simp only [hf, map_add, map_sub, hx, hh, add_zero, sub_zero]
  have hg2 : P.d (P.d g) = 0 := by
    simp only [hg, map_add, map_sub, hy, dk, add_zero, sub_zero]
  have hfg1 : P.d f * P.d g = 0 := by
    have e := congrArg (fun z => P.d (P.d z)) hfg
    simp only [DimTwoTan.derivation_two_mul, hf2, hg2, hh, dk, map_zero, d_ofNat_inf P.d 4, mul_zero,
      zero_mul, add_zero, zero_add] at e
    have : 2 * (P.d f * P.d g) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h2
  obtain ⟨i, j, hij⟩ := hvar
  by_cases hdf : P.d f = 0
  swap
  · -- `3y - k` constant: all four squares are proportional to `h`
    have hdg : P.d g = 0 := (mul_eq_zero.mp hfg1).resolve_left hdf
    have dy : P.d y = 0 := d_eq_zero_of_triple P.d hdg dk
    set μ := (1 + 4 * k / g) / 3 with hμ
    have dμ : P.d μ = 0 := by
      rw [hμ]
      refine d_div_eq_zero P.d ?_ (d_ofNat_inf P.d 3)
      rw [map_add, P.d.map_one_eq_zero, zero_add]
      refine d_div_eq_zero P.d ?_ hdg
      rw [P.d.leibniz, dk, d_ofNat_inf]; simp
    have hxμ : x = μ * h := by
      rw [hμ]; field_simp; linear_combination hfg
    have hsq : ∀ i, ∃ c : F, P.d c = 0 ∧ adjSq h k x y i = c * h := by
      intro i
      fin_cases i
      · exact ⟨-k, by rw [map_neg, dk, neg_zero], by simp [adjSq]; ring⟩
      · exact ⟨μ * y, by rw [P.d.leibniz, dμ, dy]; simp, by simp [adjSq]; rw [hxμ]; ring⟩
      · exact ⟨(μ - 1) * y, by
          rw [P.d.leibniz, map_sub, dμ, dy, P.d.map_one_eq_zero]; simp,
          by simp [adjSq]; rw [hxμ]; ring⟩
      · exact ⟨μ * (y - k), by
          rw [P.d.leibniz, map_sub, dμ, dy, dk]; simp, by simp [adjSq]; rw [hxμ]; ring⟩
    obtain ⟨ci, dci, hi⟩ := hsq i
    obtain ⟨cj, dcj, hj⟩ := hsq j
    apply hij
    rw [hi, hj, mul_div_mul_right _ _ hh0]
    exact d_div_eq_zero P.d dci dcj
  · -- `3x - h = c` constant: poles at `h = -c`
    obtain ⟨a, b, e1⟩ := P.affine_of_dd_eq_zero hh
    change h = aeval P.ξ (aff a b) at e1
    obtain ⟨y1, y0, e2⟩ := P.affine_of_dd_eq_zero hy
    change y = aeval P.ξ (aff y1 y0) at e2
    obtain ⟨k0, ek⟩ := P.const k dk
    obtain ⟨c0, ec⟩ := P.const f hdf
    obtain ⟨p0, ep⟩ := P.const _ dp
    have hk0' : k0 ≠ 0 := by rintro rfl; exact hk0 (by rw [← ek, map_zero])
    have hc0 : c0 ≠ 0 := by rintro rfl; exact hf0 (by rw [← ec, map_zero])
    have hp0 : p0 ≠ 0 := by
      rintro rfl
      have : β ^ 2 / h = 0 := by rw [← ep, map_zero]
      exact div_ne_zero (pow_ne_zero 2 hβ0) hh0 this
    have ha : a ≠ 0 := by
      rintro rfl
      apply dh; rw [e1, aeval_aff]; simp
    have hγ : γ ≠ 0 := by
      rintro rfl
      have := hρ 0
      rw [map_zero, zero_mul] at this
      exact hρ0 0 (pow_eq_zero_iff two_ne_zero |>.mp this)
    have hCinj := P.aeval_xi_injective
    -- polynomial forms
    set hP : C[X] := aff a b with hhP
    set yP : C[X] := aff y1 y0 with hyP
    set xP : C[X] := aff (a / 3) ((b + c0) / 3) with hxP
    have ex : x = aeval P.ξ xP := by
      have : 3 * x = h + f := by rw [hf]; ring
      have h3x : x = (h + f) / 3 := by field_simp; linear_combination this
      rw [h3x, e1, ← ec, hxP, aeval_aff, aeval_aff]
      simp only [map_add, map_div₀, map_ofNat]; ring
    have ekP : k = aeval P.ξ (Polynomial.C k0) := by rw [aeval_C]; exact ek.symm
    have fB : β ^ 2 = aeval P.ξ (Polynomial.C p0 * hP) := by
      rw [map_mul, aeval_C, ep, ← e1]; field_simp
    have hinP : 3 * xP * yP - hP * yP - Polynomial.C k0 * xP - hP * Polynomial.C k0 = 0 := by
      apply hCinj
      rw [map_zero]
      simp only [map_sub, map_mul, map_ofNat, ← ex, ← e2, ← e1, ← ekP]
      exact hin
    set x₀ : C := (-c0 - b) / a with hx₀
    have hhx : a * x₀ + b = -c0 := by rw [hx₀]; field_simp; ring
    have hxroot : (a / 3) * x₀ + (b + c0) / 3 = 0 := by linear_combination (1 / 3 : C) * hhx
    have hxPf : xP = (X - Polynomial.C x₀) * Polynomial.C (a / 3) := aff_eq_mul_of_root hxroot
    have hyx : y1 * x₀ + y0 = -k0 := by
      have e := congrArg (eval x₀) hinP
      simp only [eval_sub, eval_mul, eval_ofNat, eval_C, eval_zero, hhP, hyP, hxP, eval_aff, hxroot,
        hhx] at e
      have : c0 * (y1 * x₀ + y0 + k0) = 0 := by linear_combination e
      have := (mul_eq_zero.mp this).resolve_left hc0
      linear_combination this
    have hB₀ : (Polynomial.C p0 * hP).eval x₀ ≠ 0 := by
      rw [eval_mul, eval_C, hhP, eval_aff, hhx]
      exact mul_ne_zero hp0 (neg_ne_zero.mpr hc0)
    obtain ⟨pt, hpt⟩ := hY _ x₀ fB hB₀
    have ha3 : a / 3 ≠ 0 := div_ne_zero ha three_ne_zero
    refine pt.two_simple_poles fB hB₀ hρ0
      ![Polynomial.C γ * (-(hP * Polynomial.C k0)), Polynomial.C γ * (xP * yP),
        Polynomial.C γ * ((xP - hP) * yP), Polynomial.C γ * (xP * (yP - Polynomial.C k0))]
      ?_ hpt 1 3 (by decide) (Polynomial.C γ * Polynomial.C (a / 3) * yP)
      (Polynomial.C γ * Polynomial.C (a / 3) * (yP - Polynomial.C k0)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      rw [hρ i]
      fin_cases i <;>
        simp [adjSq, ← ex, ← e2, ← e1, ← ekP]
    · show Polynomial.C γ * (xP * yP) = _
      rw [hxPf]; ring
    · show Polynomial.C γ * (xP * (yP - Polynomial.C k0)) = _
      rw [hxPf]; ring
    · simp only [eval_mul, eval_C, hyP, eval_aff, hyx]
      exact mul_ne_zero (mul_ne_zero hγ ha3) (neg_ne_zero.mpr hk0')
    · simp only [eval_mul, eval_C, eval_sub, hyP, eval_aff, hyx]
      refine mul_ne_zero (mul_ne_zero hγ ha3) ?_
      intro h0
      exact hk0' (by linear_combination (-1 / 2 : C) * h0)
    · simp only [eval_mul, eval_C, eval_sub, hyP, eval_aff, hyx]
      intro h0
      have : γ * (a / 3) * k0 = 0 := by linear_combination h0
      exact mul_ne_zero (mul_ne_zero hγ ha3) hk0' this
    · intro i hi1 hi3
      have hi : i = 0 ∨ i = 2 := by
        revert hi1 hi3; fin_cases i <;> simp
      rcases hi with rfl | rfl
      · show (Polynomial.C γ * (-(hP * Polynomial.C k0))).eval x₀ ≠ 0
        simp only [eval_mul, eval_C, eval_neg, hhP, eval_aff, hhx]
        intro h0
        exact mul_ne_zero (mul_ne_zero hγ hc0) hk0' (by linear_combination h0)
      · show (Polynomial.C γ * ((xP - hP) * yP)).eval x₀ ≠ 0
        simp only [eval_mul, eval_C, eval_sub, hhP, hyP, hxP, eval_aff, hhx, hyx, hxroot]
        intro h0
        exact mul_ne_zero (mul_ne_zero hγ hc0) hk0' (by linear_combination -h0)

omit [CharZero C] in
private lemma adjSq_swap (h k x y : F) :
    adjSq k h y x = ![adjSq h k x y 0, adjSq h k x y 1, adjSq h k x y 3, adjSq h k x y 2] := by
  simp only [adjSq]
  funext i
  fin_cases i <;> simp <;> ring

/-- **Section 4.8, `j ≥ s`** (Section `sec:d2-tangent-four-adjacent`). All four limiting divided components
`h, k, B/h, B/k` and the rescaled position `(x, y)` of body four are affine in `ξ`, with the leading
inertia equation; some ratio of the four leading pole squares varies; `U ≠ 0`; the order-`s`
comparison is `-2 (U β³)''' = λ (4 T' β⁻³ - 3 T β⁻⁵ B')` (`λ = 1` if `j = s`, `λ = 0` if `j > s`);
and the order-`s+n` comparison is holomorphic at finite points with `B ≠ 0` (`hY`). Impossible. -/
theorem four_pole_adj_large (P : FlowCoeff C F) {h k β x y : F} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hβ0 : β ≠ 0)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d (β ^ 2 / h)) = 0)
    (hk : P.d (P.d k) = 0) (hq : P.d (P.d (β ^ 2 / k)) = 0)
    (hx : P.d (P.d x) = 0) (hy : P.d (P.d y) = 0)
    (hin : 3 * x * y - h * y - k * x - h * k = 0)
    (hvar : ∃ i j, P.d (adjSq h k x y i / adjSq h k x y j) ≠ 0)
    (γ : C) (ρ : Fin 4 → F) (hρ0 : ∀ i, ρ i ≠ 0)
    (hρ : ∀ i, ρ i ^ 2 = algebraMap C F γ * adjSq h k x y i)
    (U lam : C) (hU : U ≠ 0)
    (hthird : -2 * P.d (P.d (P.d (β ^ 3 * algebraMap C F U))) =
      algebraMap C F lam * (4 * P.d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * P.d (β ^ 2)))
    (hY : ∀ (BP : C[X]) (x₀ : C), β ^ 2 = aeval P.ξ BP → BP.eval x₀ ≠ 0 →
      ∃ pt : FlowPoint P x₀, pt.v (∑ i, P.d (P.d (P.d (β ^ 3 * (ρ i)⁻¹)))) ≤ 1) : False := by
  have h2 : (2 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 2
  have h3 : (3 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 3
  have h5 : (5 : F) ≠ 0 := ofNat_ne_zero_F (C := C) 5
  have hB0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
  have hpB : β ^ 2 = h * (β ^ 2 / h) := by field_simp
  have hqB : β ^ 2 = k * (β ^ 2 / k) := by field_simp
  have hp0 : β ^ 2 / h ≠ 0 := div_ne_zero hB0 hh0
  have hq0 : β ^ 2 / k ≠ 0 := div_ne_zero hB0 hk0
  -- not both constant
  have hnc : ¬(P.d h = 0 ∧ P.d k = 0) := by
    rintro ⟨dh, dk⟩
    obtain ⟨i, j, hij⟩ := hvar
    exact hij (adj_ratios_const_of_const P.d hh0 hk0 dh dk hx hy hin i j)
  -- `B` is not constant
  have hB1 : P.d (β ^ 2) ≠ 0 := by
    intro h0
    apply hnc
    constructor
    · exact const_of_affine_mul_const P.d hp0 hh hp (by rw [← hpB]; exact h0)
    · exact const_of_affine_mul_const P.d hq0 hk hq (by rw [← hqB]; exact h0)
  obtain ⟨t1, t2⟩ := affine_mul_jets P.d hh hk
  have b12 := affine_mul_jets P.d hh hp
  rw [← hpB] at b12
  have hu0 : algebraMap C F U ≠ 0 := (_root_.map_ne_zero _).mpr hU
  have hdu : P.d (algebraMap C F U) = 0 := P.d.map_algebraMap U
  have hdl : P.d (algebraMap C F lam) = 0 := P.d.map_algebraMap lam
  have hpull : P.d (P.d (P.d (β ^ 3 * algebraMap C F U))) =
      algebraMap C F U * P.d (P.d (P.d (β ^ 3))) := by
    rw [mul_comm (β ^ 3)]
    simp only [P.d.leibniz, smul_eq_mul, hdu, mul_zero, add_zero]
  rw [hpull] at hthird
  have hb53 : β ^ 5 * β⁻¹ ^ 3 = β ^ 2 := by field_simp
  have hb55 : β ^ 5 * β⁻¹ ^ 5 = 1 := by field_simp
  have hB3 : P.d (P.d (P.d (β ^ 2))) = 0 := by rw [b12.1]; exact b12.2
  have M : algebraMap C F U * (β ^ 2 * (3 * P.d (β ^ 2) ^ 3
      - 18 * β ^ 2 * P.d (β ^ 2) * (P.d (β ^ 2 / h) * P.d h + P.d (β ^ 2 / h) * P.d h)))
      = 4 * algebraMap C F lam * (4 * P.d (h * k) * β ^ 2 - 3 * (h * k) * P.d (β ^ 2)) := by
    have sq := sqrt_cube_third P.d β
    rw [hB3, b12.1] at sq
    linear_combination (β ^ 2) * algebraMap C F U * sq + 4 * β ^ 5 * hthird
      + 16 * algebraMap C F lam * P.d (h * k) * hb53
      - 12 * algebraMap C F lam * (h * k) * P.d (β ^ 2) * hb55
  have hB2z : P.d h * P.d (β ^ 2 / h) + P.d h * P.d (β ^ 2 / h) = 0 :=
    quad_jet P.d (T := h * k) rfl t1 t2 (B := β ^ 2) rfl b12.1 b12.2 hdu hdl hu0 hB1
      (by linear_combination M)
  have hh1p1 : P.d h * P.d (β ^ 2 / h) = 0 := by
    have : 2 * (P.d h * P.d (β ^ 2 / h)) = 0 := by linear_combination hB2z
    exact (mul_eq_zero.mp this).resolve_left h2
  have hk1q1 : P.d k * P.d (β ^ 2 / k) = 0 := by
    have b12' := affine_mul_jets P.d hk hq
    rw [← hqB, b12.1, hB2z] at b12'
    have : 2 * (P.d k * P.d (β ^ 2 / k)) = 0 := by linear_combination -b12'.1
    exact (mul_eq_zero.mp this).resolve_left h2
  have M' : 3 * (algebraMap C F U * (β ^ 2 * P.d (β ^ 2) ^ 3))
      = 4 * algebraMap C F lam * (4 * P.d (h * k) * β ^ 2 - 3 * (h * k) * P.d (β ^ 2)) := by
    rw [← M]
    linear_combination 36 * algebraMap C F U * (β ^ 2) ^ 2 * P.d (β ^ 2) * hh1p1
  by_cases dh : P.d h = 0
  · have dk : P.d k ≠ 0 := fun dk => hnc ⟨dh, dk⟩
    have dq : P.d (β ^ 2 / k) = 0 := (mul_eq_zero.mp hk1q1).resolve_left dk
    -- mirrored final step
    refine adj_final_core P (h := k) (k := h) (x := y) (y := x) hk0 hh0 hβ0 hk dk dh dq hy hx
      (by linear_combination hin) ?_ γ ![ρ 0, ρ 1, ρ 3, ρ 2] ?_ ?_ ?_
    · obtain ⟨i, j, hij⟩ := hvar
      rw [adjSq_swap]
      have hperm : ∀ i : Fin 4, ∃ i' : Fin 4,
          adjSq h k x y i = ![adjSq h k x y 0, adjSq h k x y 1, adjSq h k x y 3, adjSq h k x y 2] i' := by
        intro i
        fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨i', hi'⟩ := hperm i
      obtain ⟨j', hj'⟩ := hperm j
      exact ⟨i', j', by rw [← hi', ← hj']; exact hij⟩
    · intro i; fin_cases i <;> simp [hρ0]
    · intro i
      rw [adjSq_swap]
      fin_cases i <;> simp [hρ]
    · intro BP x₀ hBP hx₀
      obtain ⟨pt, hpt⟩ := hY BP x₀ hBP hx₀
      refine ⟨pt, ?_⟩
      rw [Fin.sum_univ_four] at hpt ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hpt ⊢
      rw [add_right_comm (P.d (P.d (P.d (β ^ 3 * (ρ 0)⁻¹))) + P.d (P.d (P.d (β ^ 3 * (ρ 1)⁻¹))))]
      exact hpt
  · have dp : P.d (β ^ 2 / h) = 0 := (mul_eq_zero.mp hh1p1).resolve_left dh
    by_cases dk : P.d k = 0
    · exact adj_final_core P hh0 hk0 hβ0 hh dh dk dp hx hy hin hvar γ ρ hρ0 hρ hY
    · -- both vary: `T ∝ B²`
      exfalso
      have dq : P.d (β ^ 2 / k) = 0 := (mul_eq_zero.mp hk1q1).resolve_left dk
      set p := β ^ 2 / h with hpdef
      set q := β ^ 2 / k with hqdef
      have hT : (h * k) * (p * q) = β ^ 2 * β ^ 2 := by
        rw [hpdef, hqdef]; field_simp
      clear_value p q
      have hT1 : P.d (h * k) * (p * q) = β ^ 2 * P.d (β ^ 2) + β ^ 2 * P.d (β ^ 2) := by
        have e := congrArg P.d hT
        rw [P.d.leibniz, P.d.leibniz (β ^ 2), P.d.leibniz p, dp, dq] at e
        simp only [smul_eq_mul, mul_zero, add_zero] at e
        linear_combination e
      have Z0 : β ^ 2 * P.d (β ^ 2) * (3 * (algebraMap C F U * P.d (β ^ 2) ^ 2 * (p * q))
          - 20 * (algebraMap C F lam * β ^ 2)) = 0 := by
        linear_combination (p * q) * M' + 16 * algebraMap C F lam * β ^ 2 * hT1
          - 12 * algebraMap C F lam * P.d (β ^ 2) * hT
      have Z : 3 * (algebraMap C F U * P.d (β ^ 2) ^ 2 * (p * q))
          = 20 * (algebraMap C F lam * β ^ 2) := by
        have := (mul_eq_zero.mp Z0).resolve_left (mul_ne_zero hB0 hB1)
        linear_combination this
      have hB2' : P.d (P.d (β ^ 2)) = 0 := by rw [b12.1]; linear_combination hB2z
      have hcst : P.d (3 * (algebraMap C F U * P.d (β ^ 2) ^ 2 * (p * q))) = 0 := by
        rw [pow_two]
        exact d_mul_zero P.d (d_ofNat_inf P.d 3)
          (d_mul_zero P.d (d_mul_zero P.d hdu (d_mul_zero P.d hB2' hB2')) (d_mul_zero P.d dp dq))
      have dZ : (20 : F) * (algebraMap C F lam * P.d (β ^ 2)) = 0 := by
        have e := congrArg P.d Z
        rw [hcst, P.d.leibniz, P.d.leibniz (algebraMap C F lam), hdl, d_ofNat_inf P.d 20] at e
        simp only [smul_eq_mul, mul_zero, add_zero] at e
        exact e.symm
      have hl : algebraMap C F lam = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp dZ).resolve_left
          (ofNat_ne_zero_F (C := C) 20))).resolve_right hB1
      rw [hl] at Z
      have : 3 * (algebraMap C F U * P.d (β ^ 2) ^ 2 * (p * q)) = 0 := by linear_combination Z
      exact mul_ne_zero h3 (mul_ne_zero (mul_ne_zero hu0 (pow_ne_zero 2 hB1))
        (mul_ne_zero hp0 hq0)) this

end

end DimTwoTangent
end Saari.EqualMass
