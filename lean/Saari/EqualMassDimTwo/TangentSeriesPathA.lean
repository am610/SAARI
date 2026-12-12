import Saari.EqualMassDimTwo.TangentSeriesRelabel
import Saari.EqualMassDimTwo.TangentCriticalSpec
import Saari.EqualMassDimTwo.TangentAdjacent

/-!
# Equal-Mass (`no_dim_two`): series level of Section 4.14, common core (`0 sorry`)

`saari_equal_mass.tex` Section 4.14 (`sec:d2-tangent-path`): a path of three zero edges. Canonical
labelling (bodies `0..3` = TeX bodies `1..4`): end edges `{0,1}` (edge `0`), `{2,3}` (edge `5`)
with small plus differences and large minus differences `p = M₁ - M₀`, `k = M₃ - M₂`; middle edge
`{0,2}` (edge `1`) with small minus difference and large plus difference `h = P₂ - P₀`.

* `PathCore`: the divided power-series system (pole orders `s0, s1, s5` of the three zero edges,
  Newton with explicit powers `z^{d_e}`, `d_e + 3 s_e = 2m`);
* `TangentInertialModel.exists_pathCore_aux`: existence from an inertial model, including
  `δ = 2m - 3 max(s_e) ≥ 0` (hence `m > 0`, TeX Section `sec:d2-tangent-path`);
* relative Newton equations, the inertia relation `h (k - p) = 2`, the frame facts
  (`h`, `k - p` constant, `p` nonconstant affine), and generic third-derivative identities with
  explicit errors.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-! ## Generic series steps -/

omit [CharZero C] [Algebra C F] in
/-- Division of the small component of a zero edge by `z^{2n}`. -/
theorem small_div {r u v : PowerSeries F} {n : ℕ} (hr : r ^ 2 * (u * v) = z ^ (2 * n))
    (hr0 : ev r ≠ 0) (hv0 : ev v ≠ 0) :
    u = z ^ (2 * n) * (r ^ 2 * v)⁻¹ ∧ v * (r ^ 2 * v)⁻¹ * r ^ 2 = 1 := by
  have hc : ev (r ^ 2 * v) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hr0) hv0
  have hinv : r ^ 2 * v * (r ^ 2 * v)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
  exact ⟨by linear_combination (-u) * hinv + (r ^ 2 * v)⁻¹ * hr, by linear_combination hinv⟩

omit [CharZero C] [Algebra C F] in
theorem ev_small {r u v : PowerSeries F} {n : ℕ} (hn : 0 < n) (hr : r ^ 2 * (u * v) = z ^ (2 * n))
    (hr0 : ev r ≠ 0) (hv0 : ev v ≠ 0) : ev u = 0 := by
  have h := congrArg ev hr
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_X] at h
  rw [zero_pow (by omega)] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h1) hr0
  · exact (mul_eq_zero.mp h1).resolve_right hv0

omit [CharZero C] [Algebra C F] in
/-- leading divided small component: `β² = (large) · (divided small)`. -/
theorem ev_div_sq {r v a : PowerSeries F} (h : v * a * r ^ 2 = 1) :
    ev r ≠ 0 ∧ (ev r)⁻¹ ^ 2 = ev v * ev a := by
  have h' := congrArg ev h
  simp only [map_mul, map_pow, map_one] at h'
  have hr : ev r ≠ 0 := by
    intro h0; rw [h0] at h'; simp at h'
  refine ⟨hr, ?_⟩
  field_simp
  linear_combination -h'

omit [CharZero C] in
/-- Third derivative of the divided squared length `S = H G` of a zero edge, with the explicit
error of the two component equations (generalizes `binary_third`). -/
theorem binary_third_err (d : Derivation C F F) {H G s EH EG : PowerSeries F} (δ e : ℕ)
    (hH : psD d (psD d H) = z ^ δ * (-2 * s ^ 3) * H + z ^ e * EH)
    (hG : psD d (psD d G) = z ^ δ * (-2 * s ^ 3) * G + z ^ e * EG)
    (hprod : H * G * s ^ 2 = 1) :
    psD d (psD d (psD d (H * G))) = z ^ δ * (-2 * s ^ 3) * psD d (H * G) +
      z ^ e * (psD d EH * G + 3 * EH * psD d G + 3 * psD d H * EG + H * psD d EG) := by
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
  rw [h3, hDA, psD_X_pow_mul, psD_X_pow_mul]
  linear_combination (-6 * z ^ δ * s) * hds

omit [CharZero C] in
/-- leading value of the error of `binary_third_err`. -/
theorem ev_third_err (d : Derivation C F F) (H G EH EG : PowerSeries F) :
    ev (psD d EH * G + 3 * EH * psD d G + 3 * psD d H * EG + H * psD d EG) =
      d (ev EH) * ev G + 3 * ev EH * d (ev G) + 3 * d (ev H) * ev EG + ev H * d (ev EG) := by
  simp only [map_add, map_mul, constantCoeff_psD, map_ofNat]

omit [CharZero C] in
/-- Difference of two divided squared lengths whose reciprocal lengths cancel to order `n`
(generalizes the identity inside `pair_third`). -/
theorem pair_diff (d : Derivation C F F) {S1 S2 s1 s2 V E1 E2 : PowerSeries F} {δ n e : ℕ}
    (hS1 : S1 * s1 ^ 2 = 1) (hS2 : S2 * s2 ^ 2 = 1) (hV : s1 + s2 = z ^ n * V)
    (h1 : psD d (psD d (psD d S1)) = z ^ δ * (-2 * s1 ^ 3) * psD d S1 + z ^ e * E1)
    (h2 : psD d (psD d (psD d S2)) = z ^ δ * (-2 * s2 ^ 3) * psD d S2 + z ^ e * E2) :
    z ^ n * psD d (psD d (psD d (V * (s2 - s1) * S1 * S2))) =
      z ^ δ * ((-2 * s1 ^ 3) * psD d S1 - (-2 * s2 ^ 3) * psD d S2) + z ^ e * (E1 - E2) := by
  have hST : S1 - S2 = z ^ n * (V * (s2 - s1) * S1 * S2) := by
    linear_combination (-S1) * hS2 + S2 * hS1 + (S1 * S2 * (s2 - s1)) * hV
  rw [← psD_X_pow_mul, ← psD_X_pow_mul, ← psD_X_pow_mul, ← hST, map_sub, map_sub, map_sub, h1, h2]
  ring

omit [CharZero C] [Algebra C F] in
/-- leading value of the product difference: `2 β³ / β_small`. -/
theorem ev_pair_T {S1 S2 s1 s2 V : PowerSeries F} (hS1 : S1 * s1 ^ 2 = 1) (hS2 : S2 * s2 ^ 2 = 1)
    (h12 : ev s2 = -ev s1) :
    ev (V * (s2 - s1) * S1 * S2) = -(2 * (ev s1)⁻¹ ^ 3 * ev V) := by
  have h1 := congrArg ev hS1
  have h2 := congrArg ev hS2
  simp only [map_mul, map_pow, map_one] at h1 h2
  rw [h12] at h2
  have hs : ev s1 ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
  have e1 : ev S1 = (ev s1)⁻¹ ^ 2 := by field_simp; linear_combination h1
  have e2 : ev S2 = (ev s1)⁻¹ ^ 2 := by field_simp; linear_combination h2
  simp only [map_mul, map_sub]
  rw [e1, e2, h12]
  field_simp
  ring

omit [CharZero C] [Algebra C F] in
/-- The maximal pole order of the potential is attained at least twice. -/
theorem pot_unique_max {a b c V : PowerSeries F} {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ha : ev a ≠ 0) (h : a + z ^ i * b + z ^ j * c = z ^ k * V) : False := by
  have h' := congrArg ev h
  simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h'
  rw [zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)] at h'
  apply ha; linear_combination h'

omit [CharZero C] in
/-- transfer of a cube of a reciprocal distance into divided form. -/
theorem cube_transfer (m : ℤ) {s t se : ℕ} (hse : se + t = s) {rr : LaurentSeries F}
    {r : PowerSeries F} (h : HahnSeries.single (se : ℤ) (1 : F) * rr = ofPS r) :
    HahnSeries.single (2 * m) (1 : F) * rr ^ 3 =
      HahnSeries.single (2 * m - 3 * s) (1 : F) * ofPS (z ^ (3 * t) * r ^ 3) := by
  have hk : (HahnSeries.single (2 * m) (1 : F) : LaurentSeries F) =
      HahnSeries.single (2 * m - 3 * s) (1 : F) *
        (ofPS (z ^ (3 * t)) * (HahnSeries.single (se : ℤ) (1 : F)) ^ 3) := by
    rw [HahnSeries.ofPowerSeries_X_pow, pow_three', HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      mul_one, mul_one, mul_one, mul_one]
    congr 1
    subst hse; push_cast; congr 1; omega
  have h3 : ofPS (r ^ 3) = (HahnSeries.single (se : ℤ) (1 : F) * rr) ^ 3 := by rw [map_pow, h]
  rw [map_mul, h3, hk]; ring

omit [CharZero C] in
/-- Newton's equations of the raw model with the six cubes in divided form. -/
theorem path_newton_transfer (d : Derivation C F F) (m e : ℤ) (rr : Fin 6 → LaurentSeries F)
    (c0 c1 c2 c3 c4 c5 : PowerSeries F)
    (h0 : HahnSeries.single (2 * m) (1 : F) * rr 0 ^ 3 = HahnSeries.single e (1 : F) * ofPS c0)
    (h1 : HahnSeries.single (2 * m) (1 : F) * rr 1 ^ 3 = HahnSeries.single e (1 : F) * ofPS c1)
    (h2 : HahnSeries.single (2 * m) (1 : F) * rr 2 ^ 3 = HahnSeries.single e (1 : F) * ofPS c2)
    (h3 : HahnSeries.single (2 * m) (1 : F) * rr 3 ^ 3 = HahnSeries.single e (1 : F) * ofPS c3)
    (h4 : HahnSeries.single (2 * m) (1 : F) * rr 4 ^ 3 = HahnSeries.single e (1 : F) * ofPS c4)
    (h5 : HahnSeries.single (2 * m) (1 : F) * rr 5 ^ 3 = HahnSeries.single e (1 : F) * ofPS c5)
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, f i = ofPS (ff i))
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    ofPS (psD d (psD d (ff 0))) = HahnSeries.single e (1 : F) *
      ofPS (c0 * (ff 1 - ff 0) + c1 * (ff 2 - ff 0) + c2 * (ff 3 - ff 0)) ∧
    ofPS (psD d (psD d (ff 1))) = HahnSeries.single e (1 : F) *
      ofPS (c0 * (ff 0 - ff 1) + c3 * (ff 2 - ff 1) + c4 * (ff 3 - ff 1)) ∧
    ofPS (psD d (psD d (ff 2))) = HahnSeries.single e (1 : F) *
      ofPS (c5 * (ff 3 - ff 2) + c1 * (ff 0 - ff 2) + c3 * (ff 1 - ff 2)) ∧
    ofPS (psD d (psD d (ff 3))) = HahnSeries.single e (1 : F) *
      ofPS (c5 * (ff 2 - ff 3) + c2 * (ff 0 - ff 3) + c4 * (ff 1 - ff 3)) := by
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← serD2_ofPS, ← hf 0, hN 0, F0]
    simp only [map_add, map_mul, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3]
    linear_combination (f 1 - f 0) * h0 + (f 2 - f 0) * h1 + (f 3 - f 0) * h2
  · rw [← serD2_ofPS, ← hf 1, hN 1, F1]
    simp only [map_add, map_mul, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3]
    linear_combination (f 0 - f 1) * h0 + (f 2 - f 1) * h3 + (f 3 - f 1) * h4
  · rw [← serD2_ofPS, ← hf 2, hN 2, F2]
    simp only [map_add, map_mul, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3]
    linear_combination (f 3 - f 2) * h5 + (f 0 - f 2) * h1 + (f 1 - f 2) * h3
  · rw [← serD2_ofPS, ← hf 3, hN 3, F3]
    simp only [map_add, map_mul, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3]
    linear_combination (f 2 - f 3) * h5 + (f 0 - f 3) * h2 + (f 1 - f 3) * h4

omit [CharZero C] [Algebra C F] in
theorem exists_scaled_unit {n : ℕ} {r : LaurentSeries F}
    (hr : r.orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ s : PowerSeries F, HahnSeries.single (n : ℤ) (1 : F) * r = ofPS s ∧ ev s ≠ 0 := by
  have hne : r ≠ 0 := by
    intro h; rw [h, HahnSeries.orderTop_zero] at hr; exact WithTop.top_ne_coe hr
  have ho : r.order = -(n : ℤ) := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [hr] at this; exact_mod_cast this
  have hreg0 : 0 ≤ (HahnSeries.single (n : ℤ) (1 : F) * r).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, hr, ← WithTop.coe_add]
    simp
  obtain ⟨s0, hs0⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hreg0
  refine ⟨s0, hs0, ?_⟩
  rw [← coeff_zero_ofPowerSeries, ← hs0, HahnSeries.coeff_single_mul, one_mul, zero_sub, ← ho]
  exact fun h => hne (HahnSeries.coeff_order_eq_zero.mp h)

/-! ## The divided system of a path of three zero edges -/

/-- **Divided flow-box system of a path** `{0,1}, {0,2}, {2,3}` of zero edges with pole orders
`s0, s1, s5` of the reciprocal lengths (`r0, r1, r5` are the reciprocals multiplied by `z^{s_e}`),
regular reciprocals `x2, x3, x4` of the edges `{0,3}, {1,2}, {1,3}`, and Newton's equations
multiplied out: `d_e + 3 s_e = 2m` for the three zero edges. -/
structure PathCore (P : FlowCoeff C F) (s0 s1 s5 d0 d1 d5 : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  r0 : PowerSeries F
  r1 : PowerSeries F
  r5 : PowerSeries F
  x2 : PowerSeries F
  x3 : PowerSeries F
  x4 : PowerSeries F
  U : C
  hs0 : 0 < s0
  hs1 : 0 < s1
  hs5 : 0 < s5
  hd1 : d1 + 3 * s1 = d0 + 3 * s0
  hd5 : d5 + 3 * s5 = d0 + 3 * s0
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  hr0 : r0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * s0)
  hr1 : r1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * s1)
  hr5 : r5 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = z ^ (2 * s5)
  hr0u : ev r0 ≠ 0
  hr1u : ev r1 ≠ 0
  hr5u : ev r5 ≠ 0
  hx2 : x2 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = 1
  hx3 : x3 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = 1
  hx4 : x4 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1)) = 1
  hU : z ^ (s1 + s5) * r0 + z ^ (s0 + s5) * r1 + z ^ (s0 + s1) * r5 =
    z ^ (s0 + s1 + s5) * (PowerSeries.C (algebraMap C F U) - (x2 + x3 + x4))
  hlp : ev (qq 1 - qq 0) ≠ 0
  hlk : ev (qq 3 - qq 2) ≠ 0
  hlh : ev (pp 2 - pp 0) ≠ 0
  hNp0 : psD P.d (psD P.d (pp 0)) = z ^ d0 * (r0 ^ 3 * (pp 1 - pp 0)) +
    z ^ d1 * (r1 ^ 3 * (pp 2 - pp 0)) + z ^ (d0 + 3 * s0) * (x2 ^ 3 * (pp 3 - pp 0))
  hNp1 : psD P.d (psD P.d (pp 1)) = z ^ d0 * (r0 ^ 3 * (pp 0 - pp 1)) +
    z ^ (d0 + 3 * s0) * (x3 ^ 3 * (pp 2 - pp 1) + x4 ^ 3 * (pp 3 - pp 1))
  hNp2 : psD P.d (psD P.d (pp 2)) = z ^ d5 * (r5 ^ 3 * (pp 3 - pp 2)) +
    z ^ d1 * (r1 ^ 3 * (pp 0 - pp 2)) + z ^ (d0 + 3 * s0) * (x3 ^ 3 * (pp 1 - pp 2))
  hNp3 : psD P.d (psD P.d (pp 3)) = z ^ d5 * (r5 ^ 3 * (pp 2 - pp 3)) +
    z ^ (d0 + 3 * s0) * (x2 ^ 3 * (pp 0 - pp 3) + x4 ^ 3 * (pp 1 - pp 3))
  hNq0 : psD P.d (psD P.d (qq 0)) = z ^ d0 * (r0 ^ 3 * (qq 1 - qq 0)) +
    z ^ d1 * (r1 ^ 3 * (qq 2 - qq 0)) + z ^ (d0 + 3 * s0) * (x2 ^ 3 * (qq 3 - qq 0))
  hNq1 : psD P.d (psD P.d (qq 1)) = z ^ d0 * (r0 ^ 3 * (qq 0 - qq 1)) +
    z ^ (d0 + 3 * s0) * (x3 ^ 3 * (qq 2 - qq 1) + x4 ^ 3 * (qq 3 - qq 1))
  hNq2 : psD P.d (psD P.d (qq 2)) = z ^ d5 * (r5 ^ 3 * (qq 3 - qq 2)) +
    z ^ d1 * (r1 ^ 3 * (qq 0 - qq 2)) + z ^ (d0 + 3 * s0) * (x3 ^ 3 * (qq 1 - qq 2))
  hNq3 : psD P.d (psD P.d (qq 3)) = z ^ d5 * (r5 ^ 3 * (qq 2 - qq 3)) +
    z ^ (d0 + 3 * s0) * (x2 ^ 3 * (qq 0 - qq 3) + x4 ^ 3 * (qq 1 - qq 3))

namespace PathCore

variable {P : FlowCoeff C F} {s0 s1 s5 d0 d1 d5 : ℕ} (K : PathCore P s0 s1 s5 d0 d1 d5)

/-- limiting large minus difference of the end edge `{0,1}`. -/
noncomputable def p : F := ev (K.qq 1 - K.qq 0)
/-- limiting large minus difference of the end edge `{2,3}`. -/
noncomputable def k : F := ev (K.qq 3 - K.qq 2)
/-- limiting large plus difference of the middle edge `{0,2}`. -/
noncomputable def h : F := ev (K.pp 2 - K.pp 0)
/-- divided small component of `{0,1}`: `P₁ - P₀ = z^{2 s0} a`. -/
noncomputable def a : PowerSeries F := (K.r0 ^ 2 * (K.qq 1 - K.qq 0))⁻¹
/-- divided small component of `{2,3}`: `P₃ - P₂ = z^{2 s5} c`. -/
noncomputable def c : PowerSeries F := (K.r5 ^ 2 * (K.qq 3 - K.qq 2))⁻¹
/-- divided small component of `{0,2}`: `M₂ - M₀ = z^{2 s1} dd`. -/
noncomputable def dd : PowerSeries F := (K.r1 ^ 2 * (K.pp 2 - K.pp 0))⁻¹

omit [CharZero C] in
theorem ha : K.pp 1 - K.pp 0 = z ^ (2 * s0) * K.a ∧ (K.qq 1 - K.qq 0) * K.a * K.r0 ^ 2 = 1 :=
  small_div K.hr0 K.hr0u K.hlp

omit [CharZero C] in
theorem hc : K.pp 3 - K.pp 2 = z ^ (2 * s5) * K.c ∧ (K.qq 3 - K.qq 2) * K.c * K.r5 ^ 2 = 1 :=
  small_div K.hr5 K.hr5u K.hlk

omit [CharZero C] in
theorem hdd : K.qq 2 - K.qq 0 = z ^ (2 * s1) * K.dd ∧ (K.pp 2 - K.pp 0) * K.dd * K.r1 ^ 2 = 1 :=
  small_div (by rw [mul_comm (K.qq 2 - K.qq 0)]; exact K.hr1) K.hr1u K.hlh

omit [CharZero C] in
theorem p_ne : K.p ≠ 0 := K.hlp
omit [CharZero C] in
theorem k_ne : K.k ≠ 0 := K.hlk
omit [CharZero C] in
theorem h_ne : K.h ≠ 0 := K.hlh

omit [CharZero C] in
theorem ev_u0 : ev (K.pp 1 - K.pp 0) = 0 := ev_small K.hs0 K.hr0 K.hr0u K.hlp
omit [CharZero C] in
theorem ev_u5 : ev (K.pp 3 - K.pp 2) = 0 := ev_small K.hs5 K.hr5 K.hr5u K.hlk
omit [CharZero C] in
theorem ev_v1 : ev (K.qq 2 - K.qq 0) = 0 :=
  ev_small K.hs1 (by rw [mul_comm (K.qq 2 - K.qq 0)]; exact K.hr1) K.hr1u K.hlh

omit [CharZero C] in
/-- **Inertia on the divisor** (TeX 1777): `h (k - p) / 2 = 1`. -/
theorem inertia : K.h * (K.k - K.p) = 2 := by
  have e1 := K.ev_u0
  have e2 := K.ev_u5
  have e3 := K.ev_v1
  have sy := congrArg ev K.hq_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_sub, map_zero, map_one] at e1 e2 e3 sy hI
  have h1 : ev (K.pp 1) = ev (K.pp 0) := by linear_combination e1
  have h2 : ev (K.pp 3) = ev (K.pp 2) := by linear_combination e2
  have h3 : ev (K.qq 2) = ev (K.qq 0) := by linear_combination e3
  simp only [h, k, p, map_sub]
  rw [h1, h2, h3] at hI
  rw [h3] at sy
  rw [h3]
  linear_combination 2 * hI - (ev (K.pp 0) + ev (K.pp 2)) * sy

/-- If `h` and `k - p` are constant and the limiting configuration varies, `p` is not constant
(TeX Section `sec:d2-tangent-path`). -/
theorem dp_ne_zero (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0))
    (dh : P.d K.h = 0) (dkp : P.d (K.k - K.p) = 0) : P.d K.p ≠ 0 := by
  intro dp
  apply hvar
  have h4 : (4 : F) ≠ 0 := four_ne_zero' C
  have e1 := K.ev_u0
  have e2 := K.ev_u5
  have e3 := K.ev_v1
  have sx := congrArg ev K.hp_sum
  have sy := congrArg ev K.hq_sum
  simp only [map_add, map_sub, map_zero] at e1 e2 e3 sx sy
  have dk : P.d K.k = 0 := by
    have : K.k = (K.k - K.p) + K.p := by ring
    rw [this, map_add, dkp, dp, add_zero]
  simp only [h, k, p, map_sub] at dh dk dp
  have hP0 : P.d (ev (K.pp 0)) = 0 := by
    have e : ev (K.pp 0) + ev (K.pp 0) + ev (K.pp 0) + ev (K.pp 0) =
        -(ev (K.pp 2) - ev (K.pp 0) + (ev (K.pp 2) - ev (K.pp 0))) := by
      linear_combination sx - e1 - e2
    have e' := congrArg P.d e
    simp only [map_add, map_neg, map_sub] at e' dh
    have : 4 * P.d (ev (K.pp 0)) = 0 := by linear_combination e' - 2 * dh
    exact (mul_eq_zero.mp this).resolve_left h4
  have hQ0 : P.d (ev (K.qq 0)) = 0 := by
    have e : ev (K.qq 0) + ev (K.qq 0) + ev (K.qq 0) + ev (K.qq 0) =
        -(ev (K.qq 1) - ev (K.qq 0) + (ev (K.qq 3) - ev (K.qq 2))) := by
      linear_combination sy - 2 * e3
    have e' := congrArg P.d e
    simp only [map_add, map_neg, map_sub] at e' dk dp
    have : 4 * P.d (ev (K.qq 0)) = 0 := by linear_combination e' - dp - dk
    exact (mul_eq_zero.mp this).resolve_left h4
  have e1' := congrArg P.d e1
  have e2' := congrArg P.d e2
  have e3' := congrArg P.d e3
  simp only [map_sub, map_zero] at e1' e2' e3' dh dk dp
  have hP1 : P.d (ev (K.pp 1)) = 0 := by linear_combination e1' + hP0
  have hP2 : P.d (ev (K.pp 2)) = 0 := by linear_combination dh + hP0
  have hP3 : P.d (ev (K.pp 3)) = 0 := by linear_combination e2' + hP2
  have hQ1 : P.d (ev (K.qq 1)) = 0 := by linear_combination dp + hQ0
  have hQ2 : P.d (ev (K.qq 2)) = 0 := by linear_combination e3' + hQ0
  have hQ3 : P.d (ev (K.qq 3)) = 0 := by linear_combination dk + hQ2
  intro i
  fin_cases i
  · exact ⟨hP0, hQ0⟩
  · exact ⟨hP1, hQ1⟩
  · exact ⟨hP2, hQ2⟩
  · exact ⟨hP3, hQ3⟩

/-! ### Relative Newton equations -/

omit [CharZero C] in
theorem rel_u0 : psD P.d (psD P.d (K.pp 1 - K.pp 0)) =
    z ^ d0 * (-2 * K.r0 ^ 3) * (K.pp 1 - K.pp 0) - z ^ d1 * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) +
      z ^ (d0 + 3 * s0) * (K.x3 ^ 3 * (K.pp 2 - K.pp 1) + K.x4 ^ 3 * (K.pp 3 - K.pp 1) -
        K.x2 ^ 3 * (K.pp 3 - K.pp 0)) := by
  rw [map_sub, map_sub, K.hNp1, K.hNp0]; ring

omit [CharZero C] in
theorem rel_v0 : psD P.d (psD P.d (K.qq 1 - K.qq 0)) =
    z ^ d0 * (-2 * K.r0 ^ 3) * (K.qq 1 - K.qq 0) - z ^ d1 * (K.r1 ^ 3 * (K.qq 2 - K.qq 0)) +
      z ^ (d0 + 3 * s0) * (K.x3 ^ 3 * (K.qq 2 - K.qq 1) + K.x4 ^ 3 * (K.qq 3 - K.qq 1) -
        K.x2 ^ 3 * (K.qq 3 - K.qq 0)) := by
  rw [map_sub, map_sub, K.hNq1, K.hNq0]; ring

omit [CharZero C] in
theorem rel_u5 : psD P.d (psD P.d (K.pp 3 - K.pp 2)) =
    z ^ d5 * (-2 * K.r5 ^ 3) * (K.pp 3 - K.pp 2) + z ^ d1 * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) +
      z ^ (d0 + 3 * s0) * (K.x2 ^ 3 * (K.pp 0 - K.pp 3) + K.x4 ^ 3 * (K.pp 1 - K.pp 3) -
        K.x3 ^ 3 * (K.pp 1 - K.pp 2)) := by
  rw [map_sub, map_sub, K.hNp3, K.hNp2]; ring

omit [CharZero C] in
theorem rel_v5 : psD P.d (psD P.d (K.qq 3 - K.qq 2)) =
    z ^ d5 * (-2 * K.r5 ^ 3) * (K.qq 3 - K.qq 2) + z ^ d1 * (K.r1 ^ 3 * (K.qq 2 - K.qq 0)) +
      z ^ (d0 + 3 * s0) * (K.x2 ^ 3 * (K.qq 0 - K.qq 3) + K.x4 ^ 3 * (K.qq 1 - K.qq 3) -
        K.x3 ^ 3 * (K.qq 1 - K.qq 2)) := by
  rw [map_sub, map_sub, K.hNq3, K.hNq2]; ring

omit [CharZero C] in
theorem rel_u1 : psD P.d (psD P.d (K.pp 2 - K.pp 0)) =
    z ^ d1 * (-2 * K.r1 ^ 3) * (K.pp 2 - K.pp 0) + z ^ d5 * (K.r5 ^ 3 * (K.pp 3 - K.pp 2)) -
      z ^ d0 * (K.r0 ^ 3 * (K.pp 1 - K.pp 0)) +
      z ^ (d0 + 3 * s0) * (K.x3 ^ 3 * (K.pp 1 - K.pp 2) - K.x2 ^ 3 * (K.pp 3 - K.pp 0)) := by
  rw [map_sub, map_sub, K.hNp2, K.hNp0]; ring

omit [CharZero C] in
theorem rel_v1 : psD P.d (psD P.d (K.qq 2 - K.qq 0)) =
    z ^ d1 * (-2 * K.r1 ^ 3) * (K.qq 2 - K.qq 0) + z ^ d5 * (K.r5 ^ 3 * (K.qq 3 - K.qq 2)) -
      z ^ d0 * (K.r0 ^ 3 * (K.qq 1 - K.qq 0)) +
      z ^ (d0 + 3 * s0) * (K.x3 ^ 3 * (K.qq 1 - K.qq 2) - K.x2 ^ 3 * (K.qq 3 - K.qq 0)) := by
  rw [map_sub, map_sub, K.hNq2, K.hNq0]; ring

end PathCore

/-- **Frame of a path** (TeX Section `sec:d2-tangent-path`): `h`, `k - p` affine with `h (k - p) = 2` are nonzero
constants. -/
theorem path_frame (P : FlowCoeff C F) {h p k : F} (hI : h * (k - p) = 2)
    (hh : P.d (P.d h) = 0) (hp : P.d (P.d p) = 0) (hk : P.d (P.d k) = 0) :
    ∃ hc b : C, hc ≠ 0 ∧ b ≠ 0 ∧ h = algebraMap C F hc ∧ k = p + algebraMap C F b := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hne : h * (k - p) ≠ 0 := by rw [hI]; exact h2F
  have hh0 : h ≠ 0 := left_ne_zero_of_mul hne
  have hb0 : k - p ≠ 0 := right_ne_zero_of_mul hne
  have hkp : P.d (P.d (k - p)) = 0 := by rw [map_sub, map_sub, hk, hp, sub_zero]
  have hfg : P.d (h * (k - p)) = 0 := by
    rw [hI, ← map_ofNat (algebraMap C F) 2]; exact P.d.map_algebraMap _
  have dh : P.d h = 0 := const_of_affine_mul_const P.d hb0 hh hkp hfg
  have db : P.d (k - p) = 0 :=
    const_of_affine_mul_const P.d hh0 hkp hh (by rw [mul_comm]; exact hfg)
  obtain ⟨hc, hhc⟩ := P.const h dh
  obtain ⟨b, hbc⟩ := P.const (k - p) db
  refine ⟨hc, b, ?_, ?_, hhc.symm, by rw [hbc]; ring⟩
  · rintro rfl; rw [map_zero] at hhc; exact hh0 hhc.symm
  · rintro rfl; rw [map_zero] at hbc; exact hb0 hbc.symm

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- **Order bookkeeping of Section 4.14** (TeX Section `sec:d2-tangent-path`): for a path of zero edges with pole
orders `s0, s1, s5` and `s` their maximum, `δ = 2m - 3s ≥ 0` (so `m > 0`) and the divided
power-series system exists. -/
theorem exists_pathCore_aux {s0 s1 s5 s t0 t1 t5 : ℕ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hs5 : 0 < s5)
    (e0 : s0 + t0 = s) (e1 : s1 + t1 = s) (e5 : s5 + t5 = s) (hmax : t0 = 0 ∨ t1 = 0 ∨ t5 = 0)
    (hr0 : (T.rr 0).orderTop = ((-(s0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(s1 : ℤ) : ℤ) : WithTop ℤ))
    (hr5 : (T.rr 5).orderTop = ((-(s5 : ℤ) : ℤ) : WithTop ℤ))
    (hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hp : (T.q 1 - T.q 0).coeff 0 ≠ 0) (hk : (T.q 3 - T.q 2).coeff 0 ≠ 0)
    (hh : (T.p 2 - T.p 0).coeff 0 ≠ 0) :
    ∃ (δ : ℕ) (K : PathCore P s0 s1 s5 (δ + 3 * t0) (δ + 3 * t1) (δ + 3 * t5)),
      2 * m = (δ : ℤ) + 3 * s ∧
      (∀ i, ofPS (K.pp i) = T.p i) ∧ (∀ i, ofPS (K.qq i) = T.q i) := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  choose pp hpp using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.p i)).mp (T.hp_reg i)
  choose qq hqq using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.q i)).mp (T.hq_reg i)
  obtain ⟨x2, hx2⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hreg 2 (by decide) (by decide) (by decide))
  obtain ⟨x3, hx3⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hreg 3 (by decide) (by decide) (by decide))
  obtain ⟨x4, hx4⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hreg 4 (by decide) (by decide) (by decide))
  obtain ⟨r0, hr0s, hr0u⟩ := exists_scaled_unit hr0
  obtain ⟨r1, hr1s, hr1u⟩ := exists_scaled_unit hr1
  obtain ⟨r5, hr5s, hr5u⟩ := exists_scaled_unit hr5
  have hX : ∀ n : ℕ, (HahnSeries.single (n : ℤ) (1 : F) : LaurentSeries F) = ofPS (z ^ n) :=
    fun n => (HahnSeries.ofPowerSeries_X_pow n).symm
  have hXp : ∀ n : ℕ, (ofPS z) ^ n = (HahnSeries.single (n : ℤ) (1 : F) : LaurentSeries F) := by
    intro n; rw [← map_pow]; exact HahnSeries.ofPowerSeries_X_pow n
  have one_mul' : ∀ r : LaurentSeries F, HahnSeries.single ((0 : ℕ) : ℤ) (1 : F) * r = r := by
    intro r
    have : (HahnSeries.single ((0 : ℕ) : ℤ) (1 : F) : LaurentSeries F) = 1 := rfl
    rw [this, one_mul]
  have c0 := cube_transfer (F := F) m e0 hr0s
  have c1 := cube_transfer (F := F) m e1 hr1s
  have c5 := cube_transfer (F := F) m e5 hr5s
  have c2 := cube_transfer (F := F) m (zero_add s) ((one_mul' _).trans hx2)
  have c3 := cube_transfer (F := F) m (zero_add s) ((one_mul' _).trans hx3)
  have c4 := cube_transfer (F := F) m (zero_add s) ((one_mul' _).trans hx4)
  obtain ⟨np0, np1, np2, np3⟩ := path_newton_transfer P.d m _ T.rr _ _ _ _ _ _ c0 c1 c2 c3 c4 c5
    T.p pp hpp T.hNp
  obtain ⟨nq0, nq1, nq2, nq3⟩ := path_newton_transfer P.d m _ T.rr _ _ _ _ _ _ c0 c1 c2 c3 c4 c5
    T.q qq hqq T.hNq
  have hlp : ev (qq 1 - qq 0) ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, map_sub, ← hqq 1, ← hqq 0]; exact hp
  have hlk : ev (qq 3 - qq 2) ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, map_sub, ← hqq 3, ← hqq 2]; exact hk
  have hlh : ev (pp 2 - pp 0) ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, map_sub, ← hpp 2, ← hpp 0]; exact hh
  have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have hZ4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have hZ5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hR0 : r0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * s0) := ofPS_injective (by
    rw [show (z ^ (2 * s0) : PowerSeries F) = (z ^ s0) ^ 2 by ring]
    simp only [map_mul, map_pow, map_sub]
    rw [← hpp 0, ← hpp 1, ← hqq 0, ← hqq 1, hXp s0, ← hr0s]
    linear_combination (HahnSeries.single (s0 : ℤ) (1 : F)) ^ 2 * hZ0)
  have hR1 : r1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * s1) := ofPS_injective (by
    rw [show (z ^ (2 * s1) : PowerSeries F) = (z ^ s1) ^ 2 by ring]
    simp only [map_mul, map_pow, map_sub]
    rw [← hpp 0, ← hpp 2, ← hqq 0, ← hqq 2, hXp s1, ← hr1s]
    linear_combination (HahnSeries.single (s1 : ℤ) (1 : F)) ^ 2 * hZ1)
  have hR5 : r5 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = z ^ (2 * s5) := ofPS_injective (by
    rw [show (z ^ (2 * s5) : PowerSeries F) = (z ^ s5) ^ 2 by ring]
    simp only [map_mul, map_pow, map_sub]
    rw [← hpp 2, ← hpp 3, ← hqq 2, ← hqq 3, hXp s5, ← hr5s]
    linear_combination (HahnSeries.single (s5 : ℤ) (1 : F)) ^ 2 * hZ5)
  have hu0 : ev (pp 1 - pp 0) = 0 := ev_small hs0 hR0 hr0u hlp
  have hsum_p := T.hp_sum
  have hsum_q := T.hq_sum
  have hI := T.hinertia
  rw [Fin.sum_univ_four] at hsum_p hsum_q hI
  by_cases hk : 0 ≤ 2 * m - 3 * (s : ℤ)
  · obtain ⟨δ, hδ⟩ := Int.eq_ofNat_of_zero_le hk
    have hsδ : (HahnSeries.single (2 * m - 3 * (s : ℤ)) (1 : F) : LaurentSeries F) =
        ofPS (z ^ δ) := by rw [hδ]; exact hX δ
    rw [hsδ, ← map_mul] at np0 np1 np2 np3 nq0 nq1 nq2 nq3
    have ep0 := ofPS_injective np0
    have ep1 := ofPS_injective np1
    have ep2 := ofPS_injective np2
    have ep3 := ofPS_injective np3
    have eq0 := ofPS_injective nq0
    have eq1 := ofPS_injective nq1
    have eq2 := ofPS_injective nq2
    have eq3 := ofPS_injective nq3
    have hU' : z ^ (s1 + s5) * r0 + z ^ (s0 + s5) * r1 + z ^ (s0 + s1) * r5 =
        z ^ (s0 + s1 + s5) * (PowerSeries.C (algebraMap C F T.U) - (x2 + x3 + x4)) :=
      ofPS_injective (by
        have hU := T.hU
        rw [Fin.sum_univ_six] at hU
        rw [show (z ^ (s1 + s5) : PowerSeries F) = z ^ s1 * z ^ s5 by ring,
          show (z ^ (s0 + s5) : PowerSeries F) = z ^ s0 * z ^ s5 by ring,
          show (z ^ (s0 + s1) : PowerSeries F) = z ^ s0 * z ^ s1 by ring,
          show (z ^ (s0 + s1 + s5) : PowerSeries F) = z ^ s0 * z ^ s1 * z ^ s5 by ring]
        simp only [map_mul, map_add, map_sub, map_pow, HahnSeries.ofPowerSeries_C]
        rw [← hx2, ← hx3, ← hx4, hXp s0, hXp s1, hXp s5, ← hr0s, ← hr1s, ← hr5s]
        linear_combination (HahnSeries.single (s0 : ℤ) (1 : F) * HahnSeries.single (s1 : ℤ) (1 : F) *
          HahnSeries.single (s5 : ℤ) (1 : F)) * hU)
    subst e0
    refine ⟨δ,
      { pp := pp, qq := qq, r0 := r0, r1 := r1, r5 := r5, x2 := x2, x3 := x3, x4 := x4, U := T.U,
        hs0 := hs0, hs1 := hs1, hs5 := hs5, hd1 := by omega, hd5 := by omega,
        hp_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3]; exact hsum_p),
        hq_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hsum_q),
        hinertia := ofPS_injective (by
          simp only [map_add, map_mul, map_one]
          rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3, ← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hI),
        hr0 := hR0, hr1 := hR1, hr5 := hR5, hr0u := hr0u, hr1u := hr1u, hr5u := hr5u,
        hx2 := ofPS_injective (by
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 0, ← hpp 3, ← hqq 0, ← hqq 3, ← hx2]; exact hZ2),
        hx3 := ofPS_injective (by
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 2, ← hqq 1, ← hqq 2, ← hx3]; exact hZ3),
        hx4 := ofPS_injective (by
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 3, ← hqq 1, ← hqq 3, ← hx4]; exact hZ4),
        hU := hU', hlp := hlp, hlk := hlk, hlh := hlh,
        hNp0 := by rw [ep0]; ring,
        hNp1 := by rw [ep1]; ring,
        hNp2 := by rw [ep2]; ring,
        hNp3 := by rw [ep3]; ring,
        hNq0 := by rw [eq0]; ring,
        hNq1 := by rw [eq1]; ring,
        hNq2 := by rw [eq2]; ring,
        hNq3 := by rw [eq3]; ring },
      by rw [← hδ]; ring, fun i => (hpp i).symm, fun i => (hqq i).symm⟩
  · exfalso
    rw [not_le] at hk
    obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hk.le
    have hjpos : j ≠ 0 := by
      rintro rfl; simp at hj; omega
    have hsj : (HahnSeries.single (j : ℤ) (1 : F) : LaurentSeries F) *
        HahnSeries.single (2 * m - 3 * (s : ℤ)) (1 : F) = 1 := by
      rw [HahnSeries.single_mul_single, hj, mul_one]; simp
    have key : ∀ {A B : PowerSeries F},
        ofPS A = HahnSeries.single (2 * m - 3 * (s : ℤ)) (1 : F) * ofPS B → z ^ j * A = B := by
      intro A B hAB
      apply ofPS_injective
      rw [map_mul, hAB, ← hX j, ← mul_assoc, hsj, one_mul]
    have hz3 : (0 : F) ^ (3 * s) = 0 := zero_pow (by omega)
    have hzj : (0 : F) ^ j = 0 := zero_pow hjpos
    have h1 := congrArg ev (key nq1)
    have h3 := congrArg ev (key nq3)
    have h0 := congrArg ev (key np0)
    simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, hz3, hzj,
      zero_mul, add_zero] at h1 h3 h0
    rw [map_sub] at hlp hlk hlh hu0
    by_cases ht0 : t0 = 0
    · rw [ht0] at h1
      simp only [mul_zero, pow_zero, one_mul] at h1
      have h' : ev r0 ^ 3 * (ev (qq 1) - ev (qq 0)) = 0 := by linear_combination h1
      exact (mul_ne_zero (pow_ne_zero 3 hr0u) hlp) h'
    · by_cases ht5 : t5 = 0
      · rw [ht5] at h3
        simp only [mul_zero, pow_zero, one_mul] at h3
        have h' : ev r5 ^ 3 * (ev (qq 3) - ev (qq 2)) = 0 := by linear_combination h3
        exact (mul_ne_zero (pow_ne_zero 3 hr5u) hlk) h'
      · have ht1 : t1 = 0 := by omega
        rw [ht1] at h0
        simp only [mul_zero, pow_zero, one_mul] at h0
        rw [zero_pow (by omega : 3 * t0 ≠ 0)] at h0
        have h' : ev r1 ^ 3 * (ev (pp 2) - ev (pp 0)) = 0 := by linear_combination -h0
        exact (mul_ne_zero (pow_ne_zero 3 hr1u) hlh) h'

end TangentInertialModel

end

end DimTwoTangent
end Saari.EqualMass
