import Saari.EqualMassDimTwo.TangentSeriesAttached
import Saari.EqualMassDimTwo.TangentAttachedOrders
import Saari.EqualMassDimTwo.TangentAdjacent

/-!
# Equal-Mass (`no_dim_two`): Section 4.16, arbitrary pole orders, infrastructure (`0 sorry`)

`saari_equal_mass.tex` Section `sec:d2-tangent-attached`. Canonical labelling (triangle `{0,1,2}`, attached edge
`{0,3}`). This module contains ONLY infrastructure for the one-maximal-triangle-edge patterns; the
reductions themselves (incident / complementary) are NOT derived here and remain the named
hypothesis `AttachedOneMaxHyp` of `Saari.EqualMassDimTwo.TangentSeriesAttachedPatterns`.

* `AttachedGenCore`: the divided flow-box system for ARBITRARY pole orders `n01, n02, n12, n03` of
  the four singular edges (`N` a common bound, `c_e = N - n_e`), and its existence
  `TangentInertialModel.exists_genCore`;
* generic tools: `third_lead` (third derivative of a divided squared length with one explicit
  lower-order source), `final_coeff`, `pair_diff`, `frame_of`, `d_cube_of_sq`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section Tools

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] [Algebra C F] in
theorem coeff_shift_ite {X k : ℕ} (h : k ≤ X) (E : PowerSeries F) :
    PowerSeries.coeff k (z ^ X * E) = if k = X then ev E else 0 := by
  split_ifs with hk
  · exact coeff_shift_eq hk.symm E
  · exact coeff_shift_lt (by omega) E

omit [CharZero C] [Algebra C F] in
theorem shift_dvd {X M : ℕ} (h : M ≤ X) (E : PowerSeries F) :
    ∃ E' : PowerSeries F, z ^ X * E = z ^ M * E' :=
  ⟨z ^ (X - M) * E, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩

omit [CharZero C] [Algebra C F] in
theorem shift_dvd2 {X1 X2 M : ℕ} (h1 : M ≤ X1) (h2 : M ≤ X2) (E1 E2 : PowerSeries F) :
    ∃ E' : PowerSeries F, z ^ X1 * E1 + z ^ X2 * E2 = z ^ M * E' := by
  obtain ⟨A1, a1⟩ := shift_dvd h1 E1
  obtain ⟨A2, a2⟩ := shift_dvd h2 E2
  exact ⟨A1 + A2, by rw [a1, a2]; ring⟩

omit [CharZero C] [Algebra C F] in
theorem shift_dvd3 {X1 X2 X3 M : ℕ} (h1 : M ≤ X1) (h2 : M ≤ X2) (h3 : M ≤ X3)
    (E1 E2 E3 : PowerSeries F) :
    ∃ E' : PowerSeries F, z ^ X1 * E1 + z ^ X2 * E2 + z ^ X3 * E3 = z ^ M * E' := by
  obtain ⟨A1, a1⟩ := shift_dvd h1 E1
  obtain ⟨A2, a2⟩ := shift_dvd h2 E2
  obtain ⟨A3, a3⟩ := shift_dvd h3 E3
  exact ⟨A1 + A2 + A3, by rw [a1, a2, a3]; ring⟩

omit [CharZero C] in
/-- Third derivative of the product `f g` of the large and the divided small component of a
nontrue edge, with the self term at order `b`, one explicit source `e2` at order `J` in the small
equation, and all other sources divisible by `z^M`. -/
theorem third_lead (d : Derivation C F F) {f g s e1 e2 e3 : PowerSeries F} {b J M : ℕ}
    (hf : psD d (psD d f) = z ^ b * (-2 * s ^ 3) * f + z ^ M * e1)
    (hg : psD d (psD d g) = z ^ b * (-2 * s ^ 3) * g + z ^ J * e2 + z ^ M * e3) :
    ∃ R : PowerSeries F, psD d (psD d (psD d (f * g))) =
      z ^ b * (4 * (-2 * s ^ 3) * psD d (f * g) + 2 * psD d (-2 * s ^ 3) * (f * g)) +
        z ^ J * (3 * psD d f * e2 + f * psD d e2) + z ^ M * R := by
  have hg' : psD d (psD d g) = z ^ b * (-2 * s ^ 3) * g + (z ^ J * e2 + z ^ M * e3) := by
    rw [hg]; ring
  have h3 := product_third_error (psD d) hf hg'
  refine ⟨psD d e1 * g + 3 * e1 * psD d g + 3 * psD d f * e3 + f * psD d e3, ?_⟩
  rw [h3]
  simp only [map_add, psD_X_pow_mul]
  ring

omit [CharZero C] in
theorem final_coeff (d : Derivation C F F) {T Sf Jf R : PowerSeries F} {l b J k : ℕ}
    (h : z ^ l * psD d (psD d (psD d T)) = z ^ b * Sf + z ^ J * Jf + z ^ (k + 1) * R)
    (hkl : k ≤ l) (hkb : k ≤ b) (hkJ : k ≤ J) :
    (if k = l then d (d (d (ev T))) else 0) =
      (if k = b then ev Sf else 0) + (if k = J then ev Jf else 0) := by
  have h' := congrArg (PowerSeries.coeff k) h
  rw [map_add, map_add, coeff_shift_ite hkl, coeff_shift_ite hkb, coeff_shift_ite hkJ,
    coeff_shift_lt (Nat.lt_succ_self k), add_zero, constantCoeff_psD, constantCoeff_psD,
    constantCoeff_psD] at h'
  exact h'

omit [CharZero C] [Algebra C F] in
theorem pair_diff_att {S1 S2 s1 s2 V : PowerSeries F} {n : ℕ} (hS1 : S1 * s1 ^ 2 = 1)
    (hS2 : S2 * s2 ^ 2 = 1) (hV : s1 + s2 = z ^ n * V) :
    S1 - S2 = z ^ n * (V * (s2 - s1) * S1 * S2) := by
  linear_combination (-S1) * hS2 + S2 * hS1 + (S1 * S2 * (s2 - s1)) * hV

omit [CharZero C] in
theorem ev_J (d : Derivation C F F) (f s g : PowerSeries F) :
    ev (3 * psD d f * (-(s ^ 3 * g)) + f * psD d (-(s ^ 3 * g))) =
      -(3 * d (ev f) * (ev s ^ 3 * ev g) + ev f * d (ev s ^ 3 * ev g)) := by
  simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, constantCoeff_psD]
  ring

omit [CharZero C] in
theorem dd_zero_of3 (d : Derivation C F F) {f X1 X2 X3 : PowerSeries F} {b1 b2 b3 : ℕ}
    (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (h : psD d (psD d f) = z ^ b1 * X1 + z ^ b2 * X2 + z ^ b3 * X3) : d (d (ev f)) = 0 := by
  have h' := congrArg ev h
  rw [map_add, map_add, ev_shift_pos h1, ev_shift_pos h2, ev_shift_pos h3, add_zero, add_zero,
    constantCoeff_psD, constantCoeff_psD] at h'
  exact h'

/-- **The frame** in the canonical labelling: from the centre of mass, the unit inertia and affine
`P₃`, `M₃`, `M₀`. -/
theorem frame_of (P : FlowCoeff C F) {x0 x1 x2 x3 y0 y1 y2 y3 : F}
    (hx : x0 + x1 + x2 + x3 = 0) (hI : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = 1)
    (e1 : y1 - y0 = 0) (e2 : y2 - y0 = 0) (e3 : x3 - x0 = 0) (hw : y3 - y0 ≠ 0)
    (p3 : P.d (P.d x3) = 0) (q3 : P.d (P.d y3) = 0) (q0 : P.d (P.d y0) = 0) :
    P.d x3 = 0 ∧ P.d (y3 - y0) = 0 ∧ x3 * (y3 - y0) = 1 ∧ (x1 - x0) + (x2 - x0) = -4 * x3 := by
  have hxw : x3 * (y3 - y0) = 1 := by linear_combination hI - y0 * hx - x1 * e1 - x2 * e2
  have hddw : P.d (P.d (y3 - y0)) = 0 := by rw [map_sub, map_sub, q3, q0, sub_zero]
  have hx0 : x3 ≠ 0 := left_ne_zero_of_mul_eq_one hxw
  have hfg : P.d (x3 * (y3 - y0)) = 0 := by rw [hxw]; exact P.d.map_one_eq_zero
  exact ⟨const_of_affine_mul_const P.d hw p3 hddw hfg,
    const_of_affine_mul_const P.d hx0 hddw p3 (by rw [mul_comm]; exact hfg), hxw,
    by linear_combination hx + 3 * e3⟩

omit [CharZero C] in
/-- `2 p κ' = -3 κ p'` for `κ = σ³`, when `σ² p c = 1` with `c` constant. -/
theorem d_cube_of_sq (d : Derivation C F F) {σ p c : F} (hc : d c = 0) (hc0 : c ≠ 0)
    (hσ : σ ≠ 0) (h : σ ^ 2 * (p * c) = 1) [NeZero (2 : F)] :
    2 * p * d (σ ^ 3) = -3 * σ ^ 3 * d p := by
  have e3 : d (σ ^ 3) = 3 * σ ^ 2 * d σ := by
    have : σ ^ 3 = σ * σ * σ := by ring
    rw [this]; simp only [Derivation.leibniz, smul_eq_mul]; ring
  have h' := congrArg d h
  have e2 : σ ^ 2 * (p * c) = σ * σ * (p * c) := by ring
  rw [e2] at h'
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, hc, mul_zero,
    zero_add] at h'
  have h2 : σ * c * (2 * p * d σ + σ * d p) = 0 := by linear_combination h'
  have h3 : 2 * p * d σ + σ * d p = 0 :=
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hσ hc0)
  rw [e3]
  linear_combination 3 * σ ^ 2 * h3

end Tools

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **Divided flow-box system of an attached nontrue triangle, arbitrary orders**: the four
singular edges `{0,1}, {0,2}, {1,2}, {0,3}` have pole orders `n01, n02, n12, n03`
(`s_e = z^{n_e} rr_e`), `c_e = N - n_e`, and Newton's equations are multiplied by `z^a`
(`2 m + a = b + 3 N`). -/
structure AttachedGenCore (P : FlowCoeff C F) (N n01 n02 n12 n03 c01 c02 c12 c03 a b : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  s01 : PowerSeries F
  s02 : PowerSeries F
  s12 : PowerSeries F
  s03 : PowerSeries F
  x13 : PowerSeries F
  x23 : PowerSeries F
  U : C
  hab : a = 0 ∨ b = 0
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  h01 : s01 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * n01)
  h02 : s02 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * n02)
  h12 : s12 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = z ^ (2 * n12)
  h03 : s03 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = z ^ (2 * n03)
  hu01 : ev s01 ≠ 0
  hu02 : ev s02 ≠ 0
  hu12 : ev s12 ≠ 0
  hu03 : ev s03 ≠ 0
  hp1 : ev (pp 1 - pp 0) ≠ 0
  hp2 : ev (pp 2 - pp 0) ≠ 0
  hp12 : ev (pp 2 - pp 1) ≠ 0
  hw : ev (qq 3 - qq 0) ≠ 0
  hU : z ^ c01 * s01 + z ^ c02 * s02 + z ^ c12 * s12 + z ^ c03 * s03 =
    z ^ N * (PowerSeries.C (algebraMap C F U) - (x13 + x23))
  hNp0 : z ^ a * psD P.d (psD P.d (pp 0)) =
    z ^ (b + 3 * c01) * (s01 ^ 3 * (pp 1 - pp 0)) + z ^ (b + 3 * c02) * (s02 ^ 3 * (pp 2 - pp 0)) +
      z ^ (b + 3 * c03) * (s03 ^ 3 * (pp 3 - pp 0))
  hNp1 : z ^ a * psD P.d (psD P.d (pp 1)) =
    z ^ (b + 3 * c01) * (s01 ^ 3 * (pp 0 - pp 1)) + z ^ (b + 3 * c12) * (s12 ^ 3 * (pp 2 - pp 1)) +
      z ^ (b + 3 * N) * (x13 ^ 3 * (pp 3 - pp 1))
  hNp2 : z ^ a * psD P.d (psD P.d (pp 2)) =
    z ^ (b + 3 * c02) * (s02 ^ 3 * (pp 0 - pp 2)) + z ^ (b + 3 * c12) * (s12 ^ 3 * (pp 1 - pp 2)) +
      z ^ (b + 3 * N) * (x23 ^ 3 * (pp 3 - pp 2))
  hNp3 : z ^ a * psD P.d (psD P.d (pp 3)) =
    z ^ (b + 3 * c03) * (s03 ^ 3 * (pp 0 - pp 3)) +
      z ^ (b + 3 * N) * (x13 ^ 3 * (pp 1 - pp 3) + x23 ^ 3 * (pp 2 - pp 3))
  hNq0 : z ^ a * psD P.d (psD P.d (qq 0)) =
    z ^ (b + 3 * c01) * (s01 ^ 3 * (qq 1 - qq 0)) + z ^ (b + 3 * c02) * (s02 ^ 3 * (qq 2 - qq 0)) +
      z ^ (b + 3 * c03) * (s03 ^ 3 * (qq 3 - qq 0))
  hNq1 : z ^ a * psD P.d (psD P.d (qq 1)) =
    z ^ (b + 3 * c01) * (s01 ^ 3 * (qq 0 - qq 1)) + z ^ (b + 3 * c12) * (s12 ^ 3 * (qq 2 - qq 1)) +
      z ^ (b + 3 * N) * (x13 ^ 3 * (qq 3 - qq 1))
  hNq2 : z ^ a * psD P.d (psD P.d (qq 2)) =
    z ^ (b + 3 * c02) * (s02 ^ 3 * (qq 0 - qq 2)) + z ^ (b + 3 * c12) * (s12 ^ 3 * (qq 1 - qq 2)) +
      z ^ (b + 3 * N) * (x23 ^ 3 * (qq 3 - qq 2))
  hNq3 : z ^ a * psD P.d (psD P.d (qq 3)) =
    z ^ (b + 3 * c03) * (s03 ^ 3 * (qq 0 - qq 3)) +
      z ^ (b + 3 * N) * (x13 ^ 3 * (qq 1 - qq 3) + x23 ^ 3 * (qq 2 - qq 3))

end Core

section Model

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "ζ" => (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)

set_option linter.unusedSimpArgs false in
omit [CharZero C] in
/-- Newton's equations of the raw model in the divided form of `AttachedGenCore`. -/
theorem gen_transfer (d : Derivation C F F) (m : ℤ) (N n01 n02 n12 n03 c01 c02 c12 c03 a b : ℕ)
    (e01 : n01 + c01 = N) (e02 : n02 + c02 = N) (e12 : n12 + c12 = N) (e03 : n03 + c03 = N)
    (hk : ζ ^ a * HahnSeries.single (2 * m) (1 : F) = ζ ^ (b + 3 * N))
    (rr : Fin 6 → LaurentSeries F) (s01 s02 s12 s03 x13 x23 : PowerSeries F)
    (h0 : ofPS s01 = ζ ^ n01 * rr 0) (h1 : ofPS s02 = ζ ^ n02 * rr 1)
    (h3 : ofPS s12 = ζ ^ n12 * rr 3) (h2 : ofPS s03 = ζ ^ n03 * rr 2)
    (h4 : ofPS x13 = rr 4) (h5 : ofPS x23 = rr 5)
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, ofPS (ff i) = f i)
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    (PowerSeries.X ^ a * psD d (psD d (ff 0)) =
      PowerSeries.X ^ (b + 3 * c01) * (s01 ^ 3 * (ff 1 - ff 0)) +
        PowerSeries.X ^ (b + 3 * c02) * (s02 ^ 3 * (ff 2 - ff 0)) +
        PowerSeries.X ^ (b + 3 * c03) * (s03 ^ 3 * (ff 3 - ff 0))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 1)) =
      PowerSeries.X ^ (b + 3 * c01) * (s01 ^ 3 * (ff 0 - ff 1)) +
        PowerSeries.X ^ (b + 3 * c12) * (s12 ^ 3 * (ff 2 - ff 1)) +
        PowerSeries.X ^ (b + 3 * N) * (x13 ^ 3 * (ff 3 - ff 1))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 2)) =
      PowerSeries.X ^ (b + 3 * c02) * (s02 ^ 3 * (ff 0 - ff 2)) +
        PowerSeries.X ^ (b + 3 * c12) * (s12 ^ 3 * (ff 1 - ff 2)) +
        PowerSeries.X ^ (b + 3 * N) * (x23 ^ 3 * (ff 3 - ff 2))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 3)) =
      PowerSeries.X ^ (b + 3 * c03) * (s03 ^ 3 * (ff 0 - ff 3)) +
        PowerSeries.X ^ (b + 3 * N) * (x13 ^ 3 * (ff 1 - ff 3) + x23 ^ 3 * (ff 2 - ff 3))) := by
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  have g01 : ζ ^ (b + 3 * c01) * (ζ ^ n01) ^ 3 = ζ ^ (b + 3 * N) := by rw [← e01]; ring
  have g02 : ζ ^ (b + 3 * c02) * (ζ ^ n02) ^ 3 = ζ ^ (b + 3 * N) := by rw [← e02]; ring
  have g12 : ζ ^ (b + 3 * c12) * (ζ ^ n12) ^ 3 = ζ ^ (b + 3 * N) := by rw [← e12]; ring
  have g03 : ζ ^ (b + 3 * c03) * (ζ ^ n03) ^ 3 = ζ ^ (b + 3 * N) := by rw [← e03]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 0, hN 0, F0]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 0 ^ 3 * (f 1 - f 0) + rr 1 ^ 3 * (f 2 - f 0) + rr 2 ^ 3 * (f 3 - f 0)) * hk -
      (rr 0 ^ 3 * (f 1 - f 0)) * g01 - (rr 1 ^ 3 * (f 2 - f 0)) * g02 - (rr 2 ^ 3 * (f 3 - f 0)) * g03
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 1, hN 1, F1]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 0 ^ 3 * (f 0 - f 1) + rr 3 ^ 3 * (f 2 - f 1) + rr 4 ^ 3 * (f 3 - f 1)) * hk -
      (rr 0 ^ 3 * (f 0 - f 1)) * g01 - (rr 3 ^ 3 * (f 2 - f 1)) * g12
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 2, hN 2, F2]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 5 ^ 3 * (f 3 - f 2) + rr 1 ^ 3 * (f 0 - f 2) + rr 3 ^ 3 * (f 1 - f 2)) * hk -
      (rr 1 ^ 3 * (f 0 - f 2)) * g02 - (rr 3 ^ 3 * (f 1 - f 2)) * g12
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 3, hN 3, F3]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 5 ^ 3 * (f 2 - f 3) + rr 2 ^ 3 * (f 0 - f 3) + rr 4 ^ 3 * (f 1 - f 3)) * hk -
      (rr 2 ^ 3 * (f 0 - f 3)) * g03

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

omit [CharZero C] in
/-- **Order bookkeeping of Section 4.16, arbitrary orders.** -/
theorem exists_genCore {N n01 n02 n12 n03 c01 c02 c12 c03 : ℕ}
    (e01 : n01 + c01 = N) (e02 : n02 + c02 = N) (e12 : n12 + c12 = N) (e03 : n03 + c03 = N)
    (hr0 : T.OrdIs 0 n01) (hr1 : T.OrdIs 1 n02) (hr3 : T.OrdIs 3 n12) (hr2 : T.OrdIs 2 n03)
    (hr4 : 0 ≤ (T.rr 4).orderTop) (hr5 : 0 ≤ (T.rr 5).orderTop)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0) :
    ∃ (a b : ℕ) (K : AttachedGenCore P N n01 n02 n12 n03 c01 c02 c12 c03 a b),
      2 * m + (a : ℤ) = (b : ℤ) + 3 * (N : ℤ) ∧
      (∀ i, ofPS (K.pp i) = T.p i) ∧ (∀ i, ofPS (K.qq i) = T.q i) := by
  choose pp hpp0 using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.p i)).mp (T.hp_reg i)
  choose qq hqq0 using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.q i)).mp (T.hq_reg i)
  have hpp : ∀ i, ofPS (pp i) = T.p i := fun i => (hpp0 i).symm
  have hqq : ∀ i, ofPS (qq i) = T.q i := fun i => (hqq0 i).symm
  obtain ⟨x13, hx13'⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hr4
  obtain ⟨x23, hx23'⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hr5
  have hx13 : ofPS x13 = T.rr 4 := hx13'.symm
  have hx23 : ofPS x23 = T.rr 5 := hx23'.symm
  obtain ⟨s01, hs01, hu01⟩ := scaled_unit hr0
  obtain ⟨s02, hs02, hu02⟩ := scaled_unit hr1
  obtain ⟨s12, hs12, hu12⟩ := scaled_unit hr3
  obtain ⟨s03, hs03, hu03⟩ := scaled_unit hr2
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (3 * (N : ℤ) - 2 * m).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (2 * m - 3 * (N : ℤ)).toNat := ⟨_, rfl⟩
  have hrel : 2 * m + (a : ℤ) = (b : ℤ) + 3 * (N : ℤ) := by omega
  have hab : a = 0 ∨ b = 0 := by omega
  have hk : ζ ^ a * HahnSeries.single (2 * m) (1 : F) = ζ ^ (b + 3 * N) := by
    have e : (a : ℤ) + 2 * m = ((b + 3 * N : ℕ) : ℤ) := by push_cast; linarith
    rw [zeta_pow, zeta_pow, HahnSeries.single_mul_single, mul_one, e]
  obtain ⟨np0, np1, np2, np3⟩ := gen_transfer P.d m N n01 n02 n12 n03 c01 c02 c12 c03 a b
    e01 e02 e12 e03 hk T.rr s01 s02 s12 s03 x13 x23 hs01 hs02 hs12 hs03 hx13 hx23 T.p pp hpp T.hNp
  obtain ⟨nq0, nq1, nq2, nq3⟩ := gen_transfer P.d m N n01 n02 n12 n03 c01 c02 c12 c03 a b
    e01 e02 e12 e03 hk T.rr s01 s02 s12 s03 x13 x23 hs01 hs02 hs12 hs03 hx13 hx23 T.q qq hqq T.hNq
  have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have hsum_p := T.hp_sum
  have hsum_q := T.hq_sum
  have hI := T.hinertia
  have hU := T.hU
  rw [Fin.sum_univ_four] at hsum_p hsum_q hI
  rw [Fin.sum_univ_six] at hU
  have u01 : ζ ^ c01 * ζ ^ n01 = ζ ^ N := by rw [← e01]; ring
  have u02 : ζ ^ c02 * ζ ^ n02 = ζ ^ N := by rw [← e02]; ring
  have u12 : ζ ^ c12 * ζ ^ n12 = ζ ^ N := by rw [← e12]; ring
  have u03 : ζ ^ c03 * ζ ^ n03 = ζ ^ N := by rw [← e03]; ring
  refine ⟨a, b,
    { pp := pp, qq := qq, s01 := s01, s02 := s02, s12 := s12, s03 := s03, x13 := x13, x23 := x23,
      U := T.U, hab := hab,
      hp_sum := ofPS_injective (by simp only [map_add, map_zero, hpp]; exact hsum_p),
      hq_sum := ofPS_injective (by simp only [map_add, map_zero, hqq]; exact hsum_q),
      hinertia := ofPS_injective (by simp only [map_add, map_mul, map_one, hpp, hqq]; exact hI),
      h01 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs01]
        linear_combination (ζ ^ n01) ^ 2 * hZ0),
      h02 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs02]
        linear_combination (ζ ^ n02) ^ 2 * hZ1),
      h12 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs12]
        linear_combination (ζ ^ n12) ^ 2 * hZ3),
      h03 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs03]
        linear_combination (ζ ^ n03) ^ 2 * hZ2),
      hu01 := hu01, hu02 := hu02, hu12 := hu12, hu03 := hu03,
      hp1 := by rw [map_sub, T.ev_eq_Pc (hpp 1), T.ev_eq_Pc (hpp 0)]; exact sub_ne_zero.mpr hp1,
      hp2 := by rw [map_sub, T.ev_eq_Pc (hpp 2), T.ev_eq_Pc (hpp 0)]; exact sub_ne_zero.mpr hp2,
      hp12 := by rw [map_sub, T.ev_eq_Pc (hpp 2), T.ev_eq_Pc (hpp 1)]; exact sub_ne_zero.mpr hp12,
      hw := by rw [map_sub, T.ev_eq_Mc (hqq 3), T.ev_eq_Mc (hqq 0)]; exact sub_ne_zero.mpr hw,
      hU := ofPS_injective (by
        simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X,
          HahnSeries.ofPowerSeries_C, hs01, hs02, hs12, hs03, hx13, hx23]
        linear_combination ζ ^ N * hU + T.rr 0 * u01 + T.rr 1 * u02 + T.rr 3 * u12 + T.rr 2 * u03),
      hNp0 := np0, hNp1 := np1, hNp2 := np2, hNp3 := np3,
      hNq0 := nq0, hNq1 := nq1, hNq2 := nq2, hNq3 := nq3 },
    hrel, hpp, hqq⟩

end TangentInertialModel

end Model

end DimTwoTangent
end Saari.EqualMass
