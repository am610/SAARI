import Saari.EqualMassDimTwo.TangentSeriesRelabel
import Saari.EqualMassDimTwo.TangentAttached

/-!
# Equal-Mass (`no_dim_two`): series-level derivation of Section 4.16, divided core (`0 sorry`)

`saari_equal_mass.tex` Section 4.16 (`sec:d2-tangent-attached`), attached nontrue triangle, in the labelling
triangle `{0,1,2}` (equal minus coordinates on the divisor, large plus differences
`p = P₁ - P₀`, `q = P₂ - P₀`) and attached edge `{0,3}` (equal plus coordinates, large minus
difference `w = M₃ - M₀`).

`AttachedCore P t l a b` is the divided flow-box system for the order pattern "all three triangle
edges of order `s = t + l`, attached edge of order `t`" (`l = 0`: all four orders equal, TeX
Section `sec:d2-tangent-attached`; `l > 0`: smaller attached order, TeX Section `sec:d2-tangent-attached`).  Newton's equations are multiplied by
`z^a`, with `a - b = 3 s - 2 m = -δ` and `a = 0 ∨ b = 0`.

Derived here, coefficientwise:

* `AttachedCore.a_eq_zero`, `two_t_le` (`l = 0`): `δ ≥ 0` and `δ ≥ 2 s`;
* `AttachedCore.frame` (`δ > 0`): `P₃` and `w` constant, `P₃ w = 1`, `p + q = -4 P₃`, `p` affine;
* `AttachedCore.dd_A`, `dd_B`, `dd_Z`: second derivatives of the leading divided small differences;
* `AttachedCore.force_zero` (`δ < 2 t`): the leading internal plus force on body `0` vanishes;
* `AttachedCore.reduce`: `AttachedCase ∨ AttachedAffineTriangle ∨ AttachedEqualGeneric ∨ AttachedCritical`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section Tools

variable {F : Type*} [Field F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

theorem ev_shift_pos {d : ℕ} (h : 0 < d) (f : PowerSeries F) : ev (z ^ d * f) = 0 := by
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]

theorem ev_shift_zero {d : ℕ} (h : d = 0) (f : PowerSeries F) : ev (z ^ d * f) = ev f := by
  subst h; rw [pow_zero, one_mul]

theorem coeff_shift_lt {d n : ℕ} (h : n < d) (f : PowerSeries F) :
    PowerSeries.coeff n (z ^ d * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem coeff_shift_eq {d n : ℕ} (h : d = n) (f : PowerSeries F) :
    PowerSeries.coeff n (z ^ d * f) = ev f := by
  subst h
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Division of the small factor of a nontrue edge of order `N/2` by `z^N`. -/
theorem div_small {s u ub : PowerSeries F} {N : ℕ} (hs : s ^ 2 * (u * ub) = z ^ N)
    (hu0 : ev u ≠ 0) (hs0 : ev s ≠ 0) :
    ub = z ^ N * (s ^ 2 * u)⁻¹ ∧ (s ^ 2 * u)⁻¹ * (s ^ 2 * u) = 1 := by
  have hc : ev (s ^ 2 * u) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hs0) hu0
  have hinv : s ^ 2 * u * (s ^ 2 * u)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  exact ⟨by linear_combination (-ub) * hinv + (s ^ 2 * u)⁻¹ * hs, by rw [mul_comm]; exact hinv⟩

/-- Consistency of the oriented divided small differences of the triangle (TeX Section `sec:d2-tangent-attached`). -/
theorem attached_cons {p q u v A B : F} (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hqp : q - p ≠ 0) (huv : u + v ≠ 0) (h1 : u⁻¹ ^ 2 = p * A) (h2 : v⁻¹ ^ 2 = q * B)
    (h3 : (u + v)⁻¹ ^ 2 = (q - p) * (B - A)) :
    1 / (q * (v / u) ^ 2) - 1 / p = 1 / ((q - p) * (1 + v / u) ^ 2) := by
  have hA : A = 1 / (u ^ 2 * p) := by
    field_simp
    have : u ^ 2 * (p * A) = 1 := by rw [← h1, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hu)]
    linear_combination this
  have hB : B = 1 / (v ^ 2 * q) := by
    field_simp
    have : v ^ 2 * (q * B) = 1 := by rw [← h2, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hv)]
    linear_combination this
  have h3' : (u + v) ^ 2 * ((q - p) * (B - A)) = 1 := by
    rw [← h3, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 huv)]
  have e1 : 1 / (q * (v / u) ^ 2) - 1 / p = u ^ 2 * (B - A) := by
    rw [hA, hB]; field_simp
  have hBA : B - A = 1 / ((u + v) ^ 2 * (q - p)) := by
    field_simp
    linear_combination h3'
  have e2 : 1 / ((q - p) * (1 + v / u) ^ 2) = u ^ 2 * (B - A) := by
    have h1u : 1 + v / u = (u + v) / u := by field_simp
    rw [h1u, hBA]; field_simp
  rw [e1, e2]

end Tools

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
theorem dd_zero_of (d : Derivation C F F) {f X1 X2 : PowerSeries F} {a b c : ℕ} (ha : a = 0)
    (hb : 0 < b) (hc : 0 < c) (h : z ^ a * psD d (psD d f) = z ^ b * X1 + z ^ c * X2) :
    d (d (ev f)) = 0 := by
  have h' := congrArg ev h
  rw [map_add, ev_shift_zero ha, ev_shift_pos hb, ev_shift_pos hc, add_zero, constantCoeff_psD,
    constantCoeff_psD] at h'
  exact h'

omit [CharZero C] in
theorem dp_ne_of_ratio (d : Derivation C F F) {p q : F} (hvar : d (p / q) ≠ 0)
    (hsum : d (p + q) = 0) : d p ≠ 0 := by
  intro hp
  apply hvar
  have hq : d q = 0 := by rw [map_add, hp, zero_add] at hsum; exact hsum
  rw [d_div_of_const d hq, hp, zero_div]

/-- **Divided flow-box system of an attached nontrue triangle** (Section 4.16): triangle `{0,1,2}`
with the three reciprocal lengths of order `t + l` (`s01, s02, s12` are `z^{t+l}` times the
reciprocals), attached edge `{0,3}` of order `t` (`s03`), regular reciprocals `x13, x23`, and
Newton's equations multiplied by `z^a` (`2 m + a = b + 3 (t + l)`). -/
structure AttachedCore (P : FlowCoeff C F) (t l a b : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  s01 : PowerSeries F
  s02 : PowerSeries F
  s12 : PowerSeries F
  s03 : PowerSeries F
  x13 : PowerSeries F
  x23 : PowerSeries F
  U : C
  ht : 0 < t
  hab : a = 0 ∨ b = 0
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  h01 : s01 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * (t + l))
  h02 : s02 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * (t + l))
  h12 : s12 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = z ^ (2 * (t + l))
  h03 : s03 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = z ^ (2 * t)
  h13 : x13 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1)) = 1
  h23 : x23 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = 1
  hu01 : ev s01 ≠ 0
  hu02 : ev s02 ≠ 0
  hu12 : ev s12 ≠ 0
  hu03 : ev s03 ≠ 0
  hp1 : ev (pp 1 - pp 0) ≠ 0
  hp2 : ev (pp 2 - pp 0) ≠ 0
  hp12 : ev (pp 2 - pp 1) ≠ 0
  hw : ev (qq 3 - qq 0) ≠ 0
  hU : s01 + s02 + s12 + z ^ l * s03 =
    z ^ (t + l) * (PowerSeries.C (algebraMap C F U) - (x13 + x23))
  hNp0 : z ^ a * psD P.d (psD P.d (pp 0)) =
    z ^ b * (s01 ^ 3 * (pp 1 - pp 0) + s02 ^ 3 * (pp 2 - pp 0)) +
      z ^ (b + 3 * l) * (s03 ^ 3 * (pp 3 - pp 0))
  hNp1 : z ^ a * psD P.d (psD P.d (pp 1)) =
    z ^ b * (s01 ^ 3 * (pp 0 - pp 1) + s12 ^ 3 * (pp 2 - pp 1)) +
      z ^ (b + 3 * (t + l)) * (x13 ^ 3 * (pp 3 - pp 1))
  hNp2 : z ^ a * psD P.d (psD P.d (pp 2)) =
    z ^ b * (s02 ^ 3 * (pp 0 - pp 2) + s12 ^ 3 * (pp 1 - pp 2)) +
      z ^ (b + 3 * (t + l)) * (x23 ^ 3 * (pp 3 - pp 2))
  hNp3 : z ^ a * psD P.d (psD P.d (pp 3)) =
    z ^ (b + 3 * l) * (s03 ^ 3 * (pp 0 - pp 3)) +
      z ^ (b + 3 * (t + l)) * (x13 ^ 3 * (pp 1 - pp 3) + x23 ^ 3 * (pp 2 - pp 3))
  hNq0 : z ^ a * psD P.d (psD P.d (qq 0)) =
    z ^ b * (s01 ^ 3 * (qq 1 - qq 0) + s02 ^ 3 * (qq 2 - qq 0)) +
      z ^ (b + 3 * l) * (s03 ^ 3 * (qq 3 - qq 0))
  hNq1 : z ^ a * psD P.d (psD P.d (qq 1)) =
    z ^ b * (s01 ^ 3 * (qq 0 - qq 1) + s12 ^ 3 * (qq 2 - qq 1)) +
      z ^ (b + 3 * (t + l)) * (x13 ^ 3 * (qq 3 - qq 1))
  hNq2 : z ^ a * psD P.d (psD P.d (qq 2)) =
    z ^ b * (s02 ^ 3 * (qq 0 - qq 2) + s12 ^ 3 * (qq 1 - qq 2)) +
      z ^ (b + 3 * (t + l)) * (x23 ^ 3 * (qq 3 - qq 2))
  hNq3 : z ^ a * psD P.d (psD P.d (qq 3)) =
    z ^ (b + 3 * l) * (s03 ^ 3 * (qq 0 - qq 3)) +
      z ^ (b + 3 * (t + l)) * (x13 ^ 3 * (qq 1 - qq 3) + x23 ^ 3 * (qq 2 - qq 3))

namespace AttachedCore

variable {P : FlowCoeff C F} {t l a b : ℕ} (K : AttachedCore P t l a b)

/-- divided small minus difference of the edge `{0,1}`: `q₁ - q₀ = z^{2(t+l)} G01`. -/
noncomputable def G01 : PowerSeries F := (K.s01 ^ 2 * (K.pp 1 - K.pp 0))⁻¹
/-- divided small minus difference of the edge `{0,2}`. -/
noncomputable def G02 : PowerSeries F := (K.s02 ^ 2 * (K.pp 2 - K.pp 0))⁻¹
/-- divided small plus difference of the attached edge `{0,3}`: `p₃ - p₀ = z^{2t} H03`. -/
noncomputable def H03 : PowerSeries F := (K.s03 ^ 2 * (K.qq 3 - K.qq 0))⁻¹
/-- limiting large plus difference of `{0,1}` (TeX `p`). -/
noncomputable def p : F := ev (K.pp 1 - K.pp 0)
/-- limiting large plus difference of `{0,2}` (TeX `q`). -/
noncomputable def q : F := ev (K.pp 2 - K.pp 0)
/-- limiting large minus difference of `{0,3}` (TeX `w`). -/
noncomputable def w : F := ev (K.qq 3 - K.qq 0)
/-- leading divided small difference of `{0,1}` (TeX `A`). -/
noncomputable def A : F := ev K.G01
/-- leading divided small difference of `{0,2}` (TeX `B`). -/
noncomputable def B : F := ev K.G02
/-- leading divided small plus difference of `{0,3}` (TeX `Z`). -/
noncomputable def Z : F := ev K.H03

omit [CharZero C] in
theorem small01 : K.qq 1 - K.qq 0 = z ^ (2 * (t + l)) * K.G01 ∧
    K.G01 * (K.s01 ^ 2 * (K.pp 1 - K.pp 0)) = 1 := div_small K.h01 K.hp1 K.hu01

omit [CharZero C] in
theorem small02 : K.qq 2 - K.qq 0 = z ^ (2 * (t + l)) * K.G02 ∧
    K.G02 * (K.s02 ^ 2 * (K.pp 2 - K.pp 0)) = 1 := div_small K.h02 K.hp2 K.hu02

omit [CharZero C] in
theorem small03 : K.pp 3 - K.pp 0 = z ^ (2 * t) * K.H03 ∧
    K.H03 * (K.s03 ^ 2 * (K.qq 3 - K.qq 0)) = 1 :=
  div_small (by rw [mul_comm (K.qq 3 - K.qq 0)]; exact K.h03) K.hw K.hu03

omit [CharZero C] in
theorem A_eq_coeff : K.A = PowerSeries.coeff (2 * (t + l)) (K.qq 1 - K.qq 0) := by
  rw [K.small01.1, coeff_shift_eq rfl]; rfl

omit [CharZero C] in
theorem B_eq_coeff : K.B = PowerSeries.coeff (2 * (t + l)) (K.qq 2 - K.qq 0) := by
  rw [K.small02.1, coeff_shift_eq rfl]; rfl

omit [CharZero C] in
theorem Z_eq_coeff : K.Z = PowerSeries.coeff (2 * t) (K.pp 3 - K.pp 0) := by
  rw [K.small03.1, coeff_shift_eq rfl]; rfl

omit [CharZero C] in
/-- divided relative minus equation of the edge `{0,1}`. -/
theorem eqA : z ^ (a + 2 * (t + l)) * psD P.d (psD P.d K.G01) =
    z ^ (b + 2 * (t + l)) *
        (-2 * K.s01 ^ 3 * K.G01 + K.s12 ^ 3 * (K.G02 - K.G01) - K.s02 ^ 3 * K.G02)
      - z ^ (b + 3 * l) * (K.s03 ^ 3 * (K.qq 3 - K.qq 0))
      + z ^ (b + 3 * (t + l)) * (K.x13 ^ 3 * (K.qq 3 - K.qq 1)) := by
  obtain ⟨e1, -⟩ := K.small01
  obtain ⟨e2, -⟩ := K.small02
  have hD : psD P.d (psD P.d (K.qq 1)) - psD P.d (psD P.d (K.qq 0)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d K.G01) := by
    rw [← map_sub, ← map_sub, e1, psD_X_pow_mul, psD_X_pow_mul]
  linear_combination K.hNq1 - K.hNq0 - z ^ a * hD +
    z ^ b * (-2 * K.s01 ^ 3 - K.s12 ^ 3) * e1 + z ^ b * (K.s12 ^ 3 - K.s02 ^ 3) * e2

omit [CharZero C] in
/-- divided relative minus equation of the edge `{0,2}`. -/
theorem eqB : z ^ (a + 2 * (t + l)) * psD P.d (psD P.d K.G02) =
    z ^ (b + 2 * (t + l)) *
        (-2 * K.s02 ^ 3 * K.G02 - K.s12 ^ 3 * (K.G02 - K.G01) - K.s01 ^ 3 * K.G01)
      - z ^ (b + 3 * l) * (K.s03 ^ 3 * (K.qq 3 - K.qq 0))
      + z ^ (b + 3 * (t + l)) * (K.x23 ^ 3 * (K.qq 3 - K.qq 2)) := by
  obtain ⟨e1, -⟩ := K.small01
  obtain ⟨e2, -⟩ := K.small02
  have hD : psD P.d (psD P.d (K.qq 2)) - psD P.d (psD P.d (K.qq 0)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d K.G02) := by
    rw [← map_sub, ← map_sub, e2, psD_X_pow_mul, psD_X_pow_mul]
  linear_combination K.hNq2 - K.hNq0 - z ^ a * hD +
    z ^ b * (K.s12 ^ 3 - K.s01 ^ 3) * e1 + z ^ b * (-2 * K.s02 ^ 3 - K.s12 ^ 3) * e2

omit [CharZero C] in
/-- divided relative plus equation of the attached edge `{0,3}`. -/
theorem eqZ : z ^ (a + 2 * t) * psD P.d (psD P.d K.H03) =
    -(z ^ b * (K.s01 ^ 3 * (K.pp 1 - K.pp 0) + K.s02 ^ 3 * (K.pp 2 - K.pp 0)))
      - z ^ (b + 3 * l + 2 * t) * (2 * K.s03 ^ 3 * K.H03)
      + z ^ (b + 3 * (t + l)) *
        (K.x13 ^ 3 * (K.pp 1 - K.pp 3) + K.x23 ^ 3 * (K.pp 2 - K.pp 3)) := by
  obtain ⟨e3, -⟩ := K.small03
  have hD : psD P.d (psD P.d (K.pp 3)) - psD P.d (psD P.d (K.pp 0)) =
      z ^ (2 * t) * psD P.d (psD P.d K.H03) := by
    rw [← map_sub, ← map_sub, e3, psD_X_pow_mul, psD_X_pow_mul]
  linear_combination K.hNp3 - K.hNp0 - z ^ a * hD + z ^ (b + 3 * l) * (-2 * K.s03 ^ 3) * e3

omit [CharZero C] in
theorem p_ne : K.p ≠ 0 := K.hp1
omit [CharZero C] in
theorem q_ne : K.q ≠ 0 := K.hp2
omit [CharZero C] in
theorem w_ne : K.w ≠ 0 := K.hw
omit [CharZero C] in
theorem qp_ne : K.q - K.p ≠ 0 := by
  have h := K.hp12
  simp only [p, q, map_sub] at h ⊢
  intro h0; apply h; linear_combination h0

omit [CharZero C] in
theorem sq01 : (ev K.s01)⁻¹ ^ 2 = K.p * K.A := by
  have h := congrArg ev K.small01.2
  simp only [map_mul, map_pow, map_one] at h
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by unfold p A; linear_combination h)

omit [CharZero C] in
theorem sq02 : (ev K.s02)⁻¹ ^ 2 = K.q * K.B := by
  have h := congrArg ev K.small02.2
  simp only [map_mul, map_pow, map_one] at h
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by unfold q B; linear_combination h)

omit [CharZero C] in
theorem sq03 : (ev K.s03)⁻¹ ^ 2 = K.w * K.Z := by
  have h := congrArg ev K.small03.2
  simp only [map_mul, map_pow, map_one] at h
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by unfold w Z; linear_combination h)

omit [CharZero C] in
theorem sq12 : (ev K.s12)⁻¹ ^ 2 = (K.q - K.p) * (K.B - K.A) := by
  obtain ⟨e1, -⟩ := K.small01
  obtain ⟨e2, -⟩ := K.small02
  have hz : (z ^ (2 * (t + l)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hc : K.s12 ^ 2 * ((K.pp 2 - K.pp 1) * (K.G02 - K.G01)) = 1 := by
    apply mul_left_cancel₀ hz
    linear_combination K.h12 + (K.s12 ^ 2 * (K.pp 2 - K.pp 1)) * (e1 - e2)
  have h := congrArg ev hc
  simp only [map_mul, map_pow, map_one, map_sub] at h
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by simp only [p, q, A, B, map_sub]; linear_combination h)

omit [CharZero C] in
/-- **Potential cancellation**: the leading reciprocals of maximal order sum to zero. -/
theorem sum_lead : ev K.s01 + ev K.s02 + ev K.s12 + (if l = 0 then ev K.s03 else 0) = 0 := by
  have ht := K.ht
  have h := congrArg ev K.hU
  rw [ev_shift_pos (by omega : 0 < t + l)] at h
  simp only [map_add] at h
  split_ifs with hl
  · rw [ev_shift_zero hl] at h; exact h
  · rw [ev_shift_pos (Nat.pos_of_ne_zero hl), add_zero] at h; rw [add_zero]; exact h

omit [CharZero C] in
/-- All four orders equal: `δ ≥ 0` (TeX Section `sec:d2-tangent-attached`; the attached minus force on body `3`). -/
theorem a_eq_zero (K : AttachedCore P t l a b) (hl : l = 0) : a = 0 := by
  have ht := K.ht
  rcases K.hab with h | hb
  · exact h
  · by_contra ha
    have h := congrArg ev K.hNq3
    rw [map_add, ev_shift_pos (Nat.pos_of_ne_zero ha), ev_shift_zero (by omega : b + 3 * l = 0),
      ev_shift_pos (by omega : 0 < b + 3 * (t + l)), add_zero] at h
    simp only [map_mul, map_pow, map_sub] at h
    have hw := K.hw
    rw [map_sub] at hw
    refine mul_ne_zero (pow_ne_zero 3 K.hu03) hw ?_
    linear_combination h

omit [CharZero C] in
/-- All four orders equal: `δ ≥ 2 s` (TeX Section `sec:d2-tangent-attached`). -/
theorem two_t_le (K : AttachedCore P t l a b) (hl : l = 0) : 2 * t ≤ b := by
  have ht := K.ht
  have ha := K.a_eq_zero hl
  by_contra hlt
  have h := congrArg (PowerSeries.coeff b) K.eqA
  rw [map_add, map_sub, coeff_shift_lt (by omega : b < a + 2 * (t + l)),
    coeff_shift_lt (by omega : b < b + 2 * (t + l)), coeff_shift_eq (by omega : b + 3 * l = b),
    coeff_shift_lt (by omega : b < b + 3 * (t + l))] at h
  simp only [map_mul, map_pow] at h
  refine mul_ne_zero (pow_ne_zero 3 K.hu03) K.hw ?_
  linear_combination h

omit [CharZero C] in
/-- second derivative of the leading divided small difference `A` (`δ ≥ 2t`). -/
theorem dd_A (ha : a = 0) (hb : 2 * t ≤ b) :
    P.d (P.d K.A) = if b + l = 2 * t then -(ev K.s03 ^ 3 * K.w) else 0 := by
  have ht := K.ht
  have h := congrArg (PowerSeries.coeff (2 * (t + l))) K.eqA
  rw [map_add, map_sub, coeff_shift_eq (by omega : a + 2 * (t + l) = 2 * (t + l)),
    coeff_shift_lt (by omega : 2 * (t + l) < b + 2 * (t + l)),
    coeff_shift_lt (by omega : 2 * (t + l) < b + 3 * (t + l)), constantCoeff_psD,
    constantCoeff_psD] at h
  change P.d (P.d (ev K.G01)) = _
  by_cases hc : b + l = 2 * t
  · rw [coeff_shift_eq (by omega : b + 3 * l = 2 * (t + l))] at h
    rw [ite_eq_left hc, h]
    simp only [map_mul, map_pow, w]; ring
  · rw [coeff_shift_lt (by omega : 2 * (t + l) < b + 3 * l)] at h
    rw [ite_eq_right hc, h]; ring

omit [CharZero C] in
/-- second derivative of the leading divided small difference `B` (`δ ≥ 2t`). -/
theorem dd_B (ha : a = 0) (hb : 2 * t ≤ b) :
    P.d (P.d K.B) = if b + l = 2 * t then -(ev K.s03 ^ 3 * K.w) else 0 := by
  have ht := K.ht
  have h := congrArg (PowerSeries.coeff (2 * (t + l))) K.eqB
  rw [map_add, map_sub, coeff_shift_eq (by omega : a + 2 * (t + l) = 2 * (t + l)),
    coeff_shift_lt (by omega : 2 * (t + l) < b + 2 * (t + l)),
    coeff_shift_lt (by omega : 2 * (t + l) < b + 3 * (t + l)), constantCoeff_psD,
    constantCoeff_psD] at h
  change P.d (P.d (ev K.G02)) = _
  by_cases hc : b + l = 2 * t
  · rw [coeff_shift_eq (by omega : b + 3 * l = 2 * (t + l))] at h
    rw [ite_eq_left hc, h]
    simp only [map_mul, map_pow, w]; ring
  · rw [coeff_shift_lt (by omega : 2 * (t + l) < b + 3 * l)] at h
    rw [ite_eq_right hc, h]; ring

omit [CharZero C] in
/-- second derivative of the leading divided small plus difference `Z` (`δ ≥ 2t`). -/
theorem dd_Z (ha : a = 0) (hb : 2 * t ≤ b) :
    P.d (P.d K.Z) = if b = 2 * t then -(ev K.s01 ^ 3 * K.p + ev K.s02 ^ 3 * K.q) else 0 := by
  have ht := K.ht
  have h := congrArg (PowerSeries.coeff (2 * t)) K.eqZ
  rw [map_add, map_sub, map_neg, coeff_shift_eq (by omega : a + 2 * t = 2 * t),
    coeff_shift_lt (by omega : 2 * t < b + 3 * l + 2 * t),
    coeff_shift_lt (by omega : 2 * t < b + 3 * (t + l)), constantCoeff_psD,
    constantCoeff_psD] at h
  change P.d (P.d (ev K.H03)) = _
  by_cases hc : b = 2 * t
  · rw [coeff_shift_eq hc] at h
    rw [ite_eq_left hc, h]
    simp only [map_mul, map_pow, map_add, p, q]; ring
  · rw [coeff_shift_lt (by omega : 2 * t < b)] at h
    rw [ite_eq_right hc, h]; ring

omit [CharZero C] in
/-- **`δ < 2t`: the leading internal plus force on body `0` vanishes** (TeX Section `sec:d2-tangent-attached`),
from the small plus equation of the attached edge. -/
theorem force_zero (h : b < a + 2 * t) : ev K.s01 ^ 3 * K.p + ev K.s02 ^ 3 * K.q = 0 := by
  have ht := K.ht
  have h' := congrArg (PowerSeries.coeff b) K.eqZ
  rw [map_add, map_sub, map_neg, coeff_shift_lt h, coeff_shift_eq rfl,
    coeff_shift_lt (by omega : b < b + 3 * l + 2 * t),
    coeff_shift_lt (by omega : b < b + 3 * (t + l))] at h'
  simp only [map_mul, map_pow, map_add] at h'
  unfold p q
  linear_combination h'

/-- **The frame** (`δ > 0`; TeX Section `sec:d2-tangent-attached`): `P₃` and `w` are constant with product
one, `p + q = -4 P₃`, and `p` is affine. -/
theorem frame (ha : a = 0) (hb : 0 < b) :
    P.d (ev (K.pp 3)) = 0 ∧ P.d K.w = 0 ∧ ev (K.pp 3) * K.w = 1 ∧
      K.p + K.q = -4 * ev (K.pp 3) ∧ P.d (P.d K.p) = 0 := by
  have ht := K.ht
  have p0 := dd_zero_of P.d ha hb (by omega) K.hNp0
  have p1 := dd_zero_of P.d ha hb (by omega) K.hNp1
  have p3 := dd_zero_of P.d ha (by omega) (by omega) K.hNp3
  have q0 := dd_zero_of P.d ha hb (by omega) K.hNq0
  have q3 := dd_zero_of P.d ha (by omega) (by omega) K.hNq3
  have e1 : ev (K.qq 1 - K.qq 0) = 0 := by
    rw [K.small01.1, ev_shift_pos (by omega : 0 < 2 * (t + l))]
  have e2 : ev (K.qq 2 - K.qq 0) = 0 := by
    rw [K.small02.1, ev_shift_pos (by omega : 0 < 2 * (t + l))]
  have e3 : ev (K.pp 3 - K.pp 0) = 0 := by
    rw [K.small03.1, ev_shift_pos (by omega : 0 < 2 * t)]
  have hx := congrArg ev K.hp_sum
  have hy := congrArg ev K.hq_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_sub, map_zero, map_one] at hx hy hI e1 e2 e3
  have hxw : ev (K.pp 3) * K.w = 1 := by
    simp only [w, map_sub]
    linear_combination hI - ev (K.qq 0) * hx - ev (K.pp 1) * e1 - ev (K.pp 2) * e2
  have hddw : P.d (P.d K.w) = 0 := by
    simp only [w, map_sub]; rw [q3, q0, sub_zero]
  have hx0 : ev (K.pp 3) ≠ 0 := left_ne_zero_of_mul_eq_one hxw
  have hfg : P.d (ev (K.pp 3) * K.w) = 0 := by rw [hxw]; exact P.d.map_one_eq_zero
  refine ⟨const_of_affine_mul_const P.d K.hw p3 hddw hfg,
    const_of_affine_mul_const P.d hx0 hddw p3 (by rw [mul_comm]; exact hfg), hxw, ?_, ?_⟩
  · simp only [p, q, map_sub]; linear_combination hx + 3 * e3
  · simp only [p, map_sub]; rw [p1, p0, sub_zero]

/-- **Section 4.16 for the divided system** (triangle orders `t + l`, attached order `t`).
Named hypotheses: `hvar` (the shape varies) and the two algebraicity clauses of the critical
system (`l = 0`, `δ = 2 t`). Everything else is derived. -/
theorem reduce' (hvar : P.d (K.p / K.q) ≠ 0)
    (halgA : l = 0 → b = 2 * t → P.d K.w = 0 → P.d K.p ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.A / (K.B - K.A)))
    (halgB : l = 0 → b = 2 * t → P.d K.w = 0 → P.d K.p ≠ 0 →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.B / (K.B - K.A))) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P := by
  have ht := K.ht
  have hu := K.hu01
  have hv := K.hu02
  have hr := K.hu12
  have hg := K.hu03
  have hsum := K.sum_lead
  by_cases hf : b < a + 2 * t ∧ 0 < l
  · -- smaller attached order, `δ < 2t`: vanishing force
    left
    obtain ⟨hlt, hl⟩ := hf
    rw [ite_eq_right (by omega)] at hsum
    have hr' : ev K.s12 = -(ev K.s01 + ev K.s02) := by linear_combination hsum
    have huv : ev K.s01 + ev K.s02 ≠ 0 := by
      intro h0; apply hr; rw [hr', h0, neg_zero]
    have h12 := K.sq12
    rw [hr', inv_neg, neg_sq] at h12
    refine ⟨K.p, K.q, ev K.s01, ev K.s02, K.q_ne, hu, hv, K.qp_ne, huv, ?_,
      attached_cons K.p_ne K.q_ne hu hv K.qp_ne huv K.sq01 K.sq02 h12, hvar⟩
    linear_combination K.force_zero hlt
  · have hab : a = 0 ∧ 2 * t ≤ b := by
      by_cases hl : l = 0
      · exact ⟨K.a_eq_zero hl, K.two_t_le hl⟩
      · have h1 : ¬ b < a + 2 * t := fun h => hf ⟨h, Nat.pos_of_ne_zero hl⟩
        rcases K.hab with h | h <;> omega
    obtain ⟨ha, hb⟩ := hab
    obtain ⟨hdx, hdw, hxw, hpq, hddp⟩ := K.frame ha (by omega)
    obtain ⟨c, hc⟩ := P.const _ hdx
    obtain ⟨w₀, hw₀⟩ := P.const _ hdw
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      rw [← hc, zero_mul] at hxw
      exact zero_ne_one hxw
    have hw0 : w₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hw₀
      exact K.w_ne hw₀.symm
    have hp₀ : (-4 * c : C) ≠ 0 := mul_ne_zero (by norm_num) hc0
    have hq : K.q = algebraMap C F (-4 * c) - K.p := by
      rw [map_mul, map_neg, map_ofNat, hc]; linear_combination hpq
    have hdp : P.d K.p ≠ 0 := by
      refine dp_ne_of_ratio P.d hvar ?_
      rw [hpq, ← hc, ← map_ofNat (algebraMap C F) 4, ← map_neg, ← map_mul]
      exact P.d.map_algebraMap _
    have i1 : ((ev K.s01)⁻¹ : F) ≠ 0 := inv_ne_zero hu
    have i2 : ((ev K.s02)⁻¹ : F) ≠ 0 := inv_ne_zero hv
    have i3 : ((ev K.s12)⁻¹ : F) ≠ 0 := inv_ne_zero hr
    have i4 : ((ev K.s03)⁻¹ : F) ≠ 0 := inv_ne_zero hg
    have s4 : (ev K.s03)⁻¹ ^ 2 = algebraMap C F w₀ * K.Z := by rw [hw₀]; exact K.sq03
    by_cases hl : l = 0
    · rw [ite_eq_left hl] at hsum
      by_cases hcrit : b = 2 * t
      · -- critical system, `δ = 2s`
        right; right; right
        refine ⟨K.p, K.q, K.A, K.B, K.Z, (ev K.s01)⁻¹, (ev K.s02)⁻¹, (ev K.s12)⁻¹, (ev K.s03)⁻¹,
          -4 * c, w₀, hp₀, hw0, hdp, hddp, hq, ?_, ?_, ?_, K.sq01, K.sq02, K.sq12, s4, i1, i2, i3,
          i4, ?_, halgA hl hcrit hdw hdp, halgB hl hcrit hdw hdp⟩
        · rw [K.dd_A ha hb, ite_eq_left (by omega), hw₀, inv_inv]; ring
        · rw [K.dd_B ha hb, ite_eq_left (by omega), hw₀, inv_inv]; ring
        · rw [K.dd_Z ha hb, ite_eq_left hcrit, inv_inv, inv_inv]; ring
        · simp only [inv_inv]; exact hsum
      · -- generic equal orders, `δ > 2s`
        right; right; left
        refine ⟨K.p, K.q, K.A, K.B, K.Z, (ev K.s01)⁻¹, (ev K.s02)⁻¹, (ev K.s12)⁻¹, (ev K.s03)⁻¹,
          -4 * c, w₀, hp₀, hw0, hdp, hddp, hq, ?_, ?_, ?_, K.sq01, K.sq02, K.sq12, s4, i1, i2, i3,
          i4, ?_⟩
        · rw [K.dd_A ha hb, ite_eq_right (by omega)]
        · rw [K.dd_B ha hb, ite_eq_right (by omega)]
        · rw [K.dd_Z ha hb, ite_eq_right hcrit]
        · simp only [inv_inv]; exact hsum
    · -- smaller attached order, `δ ≥ 2t`: affine triangle
      right; left
      rw [ite_eq_right hl, add_zero] at hsum
      refine ⟨K.p, K.q, K.A, K.B, (ev K.s01)⁻¹, (ev K.s02)⁻¹, (ev K.s12)⁻¹, -4 * c, hp₀, hdp, hddp,
        hq, ?_, ?_, K.sq01, K.sq02, K.sq12, i1, i2, i3, ?_⟩
      · rw [K.dd_A ha hb, ite_eq_right (by omega)]
      · rw [K.dd_B ha hb, ite_eq_right (by omega)]
      · simp only [inv_inv]; exact hsum

/-- **Section 4.16 for the divided system**, unconditional algebraicity hypotheses. -/
theorem reduce (hvar : P.d (K.p / K.q) ≠ 0)
    (halgA : l = 0 → b = 2 * t →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.A / (K.B - K.A)))
    (halgB : l = 0 → b = 2 * t →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.B / (K.B - K.A))) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P :=
  K.reduce' hvar (fun h1 h2 _ _ => halgA h1 h2) (fun h1 h2 _ _ => halgB h1 h2)

end AttachedCore

end Core

end DimTwoTangent
end Saari.EqualMass
