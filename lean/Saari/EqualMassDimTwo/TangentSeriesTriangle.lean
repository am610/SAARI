import Saari.EqualMassDimTwo.TangentSeriesAdjacent
import Saari.EqualMassDimTwo.TangentTriangleTrue

/-!
# Equal-Mass (`no_dim_two`): series level of Sections 4.12-4.13 (`0 sorry`)

`saari_equal_mass.tex` Sections 4.12 (isolated nontrue triangle) and 4.13 (triangle with one true
coincidence).  One divided power-series system `TriCore P t ℓ a b` serves both: triangle `{0,1,2}`
sharing the limiting minus coordinate, edges `{0,1}`, `{0,2}` of length order `s = t + ℓ`, edge
`{1,2}` of length order `t` (`ℓ = 0`: Section 4.12; `ℓ > 0`, `{0,1}` true: Section 4.13), and
Newton's equations in the form `z^a D² x = z^b · force` (`2m - 3s = b - a`, any sign).

Derived here from the series:
* Section 4.12, `δ < 0` (`b = 0 < a`): the leading force kernel, hence `TriangleLeading P`
  (`TriCore.triangleLeading_of_neg`);
* Section 4.12, `δ ≥ 0`: NOT derived here (frame constants, affine columns, Section 4.10 inputs and
  the continuation statements of `TriangleLeading` remain hypotheses of the caller);
* Section 4.13: the order count `δ ≥ a = 2ℓ` (`TriCore.true_order`), the critical case `δ = a`
  (`j = 0`) refuted through `adjacent_critical` (`TriCore.true_crit_false`), `0 < j < ℓ` giving
  `TrueTriangleLeading P` (`TriCore.trueTriangleLeading_of_lt`), and for `j ≥ ℓ` the third-derivative
  identity `2 (β³ ν)''' = [j = ℓ] (4 T' β⁻³ - 3 T β⁻⁵ B')`, `ν² (-T) = 1` (`TrueTriangleHigh`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section Core

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
/-- **Third derivative of the difference of two divided squared lengths** (Sections 4.5, 4.13):
`S_i = f_i g_i = s_i⁻²`, `s₁ + s₂ = z^N V`; the factors `f_i` have accelerations `O(z^{j+c})`, the
factors `g_i` have accelerations `z^j W_i`. -/
theorem two_products_third (d : Derivation C F F)
    {f1 g1 f2 g2 s1 s2 V W1 W2 E1 E2 : PowerSeries F} {j c N : ℕ}
    (hf1 : psD d (psD d f1) = z ^ (j + c) * E1) (hg1 : psD d (psD d g1) = z ^ j * W1)
    (hf2 : psD d (psD d f2) = z ^ (j + c) * E2) (hg2 : psD d (psD d g2) = z ^ j * W2)
    (hS1 : f1 * g1 * s1 ^ 2 = 1) (hS2 : f2 * g2 * s2 ^ 2 = 1) (hV : s1 + s2 = z ^ N * V) :
    ∃ Rr, z ^ N * psD d (psD d (psD d (V * (s2 - s1) * (f1 * g1) * (f2 * g2)))) =
      z ^ j * ((3 * psD d f1 * W1 + f1 * psD d W1) - (3 * psD d f2 * W2 + f2 * psD d W2)) +
        z ^ (j + c) * Rr := by
  have t1 := prod_third_split (psD d) (psD_X_pow d (j + c)) (psD_X_pow d j) hf1 hg1
  have t2 := prod_third_split (psD d) (psD_X_pow d (j + c)) (psD_X_pow d j) hf2 hg2
  have hST : f1 * g1 - f2 * g2 = z ^ N * (V * (s2 - s1) * (f1 * g1) * (f2 * g2)) := by
    linear_combination (-(f1 * g1)) * hS2 + (f2 * g2) * hS1 +
      (f1 * g1 * (f2 * g2) * (s2 - s1)) * hV
  refine ⟨(psD d E1 * g1 + 3 * E1 * psD d g1) - (psD d E2 * g2 + 3 * E2 * psD d g2), ?_⟩
  have e : psD d (psD d (psD d (f1 * g1 - f2 * g2))) =
      z ^ N * psD d (psD d (psD d (V * (s2 - s1) * (f1 * g1) * (f2 * g2)))) := by
    rw [hST, psD_X_pow_mul, psD_X_pow_mul, psD_X_pow_mul]
  rw [← e, map_sub, map_sub, map_sub, t1, t2]; ring

omit [CharZero C] in
/-- The leading bracket `4 T' β⁻³ - 3 T β⁻⁵ B'` (`T = h k`, `B = β²`, `σ = β⁻¹`). -/
theorem lead_bracket (d : Derivation C F F) {h k σ β : F} (hβσ : β * σ = 1) :
    3 * d h * (σ ^ 3 * k) + h * d (σ ^ 3 * k) -
        (3 * d k * (-(σ ^ 3 * h)) + k * d (-(σ ^ 3 * h))) =
      4 * d (h * k) * β⁻¹ ^ 3 - 3 * (h * k) * β⁻¹ ^ 5 * d (β ^ 2) := by
  have hσβ : β⁻¹ = σ := inv_eq_of_mul_eq_one_right hβσ
  have hB : β ^ 2 * σ ^ 2 = 1 := by linear_combination (β * σ + 1) * hβσ
  have dB : d (β ^ 2) * σ ^ 2 + β ^ 2 * (2 * σ * d σ) = 0 := by
    have hB' : β ^ 2 * (σ * σ) = 1 := by rw [← hB]; ring
    have e := congrArg d hB'
    simp only [d.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at e
    linear_combination e
  have e1 : d (σ ^ 3 * k) = 3 * σ ^ 2 * d σ * k + σ ^ 3 * d k := by
    have e : σ ^ 3 * k = σ * σ * σ * k := by ring
    rw [e]; simp only [d.leibniz, smul_eq_mul]; ring
  have e2 : d (-(σ ^ 3 * h)) = -(3 * σ ^ 2 * d σ * h + σ ^ 3 * d h) := by
    have e : σ ^ 3 * h = σ * σ * σ * h := by ring
    rw [e]; simp only [map_neg, d.leibniz, smul_eq_mul]; ring
  have e3 : d (h * k) = h * d k + k * d h := by
    rw [d.leibniz]; simp only [smul_eq_mul]
  rw [e1, e2, e3, hσβ]
  linear_combination (3 * h * k * σ ^ 3) * dB - (6 * h * k * σ ^ 2 * d σ) * hB

/-- Newtonian forces for the triangle labelling: interior edges `{0,1}`, `{0,2}`, `{1,2}` with
divided reciprocals `t 0`, `t 1`, `t 2`; exterior reciprocals `ex i = {i,3}` weighted by `w`. -/
def triForce {R : Type*} [CommRing R] (t : Fin 3 → R) (ex : Fin 3 → R) (w : R) (f : Fin 4 → R) :
    Fin 4 → R
  | 0 => t 0 ^ 3 * (f 1 - f 0) + t 1 ^ 3 * (f 2 - f 0) + w * (ex 0 ^ 3 * (f 3 - f 0))
  | 1 => t 0 ^ 3 * (f 0 - f 1) + t 2 ^ 3 * (f 2 - f 1) + w * (ex 1 ^ 3 * (f 3 - f 1))
  | 2 => t 1 ^ 3 * (f 0 - f 2) + t 2 ^ 3 * (f 1 - f 2) + w * (ex 2 ^ 3 * (f 3 - f 2))
  | 3 => w * (ex 0 ^ 3 * (f 0 - f 3) + ex 1 ^ 3 * (f 1 - f 3) + ex 2 ^ 3 * (f 2 - f 3))

/-- The three interior reciprocals in units of `z^{-s}`: the third one is weaker by `zl = z^ℓ`. -/
def triT {R : Type*} [CommRing R] (τ : Fin 3 → R) (zl : R) : Fin 3 → R
  | 0 => τ 0
  | 1 => τ 1
  | 2 => zl * τ 2

/-- **Divided flow-box system of a triangle `{0,1,2}` sharing the limiting minus coordinate**:
edges `{0,1}`, `{0,2}` of length order `t + ℓ`, edge `{1,2}` of length order `t`, exterior
reciprocals regular, Newton's equations as `z^a D² x = z^b · force` with `2m - 3(t+ℓ) = b - a`. -/
structure TriCore (P : FlowCoeff C F) (t ℓ a b : ℕ) where
  pp : Fin 4 → PowerSeries F
  qq : Fin 4 → PowerSeries F
  τ : Fin 3 → PowerSeries F
  ex : Fin 3 → PowerSeries F
  U : C
  ht : 0 < t
  hp_sum : pp 0 + pp 1 + pp 2 + pp 3 = 0
  hq_sum : qq 0 + qq 1 + qq 2 + qq 3 = 0
  hinertia : pp 0 * qq 0 + pp 1 * qq 1 + pp 2 * qq 2 + pp 3 * qq 3 = 1
  hτ0 : τ 0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0)) = z ^ (2 * (t + ℓ))
  hτ1 : τ 1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0)) = z ^ (2 * (t + ℓ))
  hτ2 : τ 2 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1)) = z ^ (2 * t)
  hτ_unit : ∀ i, ev (τ i) ≠ 0
  hex0 : ex 0 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0)) = 1
  hex1 : ex 1 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1)) = 1
  hex2 : ex 2 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2)) = 1
  hU : τ 0 + τ 1 + z ^ ℓ * τ 2 =
    z ^ (t + ℓ) * (PowerSeries.C (algebraMap C F U) - (ex 0 + ex 1 + ex 2))
  hNp : ∀ i, z ^ a * psD P.d (psD P.d (pp i)) =
    z ^ b * triForce (triT τ (z ^ ℓ)) ex (z ^ (3 * (t + ℓ))) pp i
  hNq : ∀ i, z ^ a * psD P.d (psD P.d (qq i)) =
    z ^ b * triForce (triT τ (z ^ ℓ)) ex (z ^ (3 * (t + ℓ))) qq i

namespace TriCore

variable {P : FlowCoeff C F} {t ℓ a b : ℕ} (K : TriCore P t ℓ a b)

/-! ### Section 4.13: a triangle with one true coincidence `{0,1}` (`ℓ > 0`) -/

omit [CharZero C] in
/-- **Orders and divided Newton equations of Section 4.13** (Section `sec:d2-tangent-true-triangle`): with
`(p₁ - p₀, q₁ - q₀) = (z^{2ℓ} A, z^{2t} B)`, `(p₂ - p₀, q₂ - q₀) = (H, z^{2(t+ℓ)} Cs)`. -/
theorem true_div (hℓ : 0 < ℓ) (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0) :
    ∃ A B Cs EB EH RA RC : PowerSeries F,
      K.pp 1 - K.pp 0 = z ^ (2 * ℓ) * A ∧ K.qq 1 - K.qq 0 = z ^ (2 * t) * B ∧
      K.qq 2 - K.qq 0 = z ^ (2 * (t + ℓ)) * Cs ∧ B * A * K.τ 0 ^ 2 = 1 ∧
      (K.pp 2 - K.pp 0) * Cs * K.τ 1 ^ 2 = 1 ∧
      K.τ 2 ^ 2 * ((K.pp 2 - K.pp 0 - z ^ (2 * ℓ) * A) * (z ^ (2 * ℓ) * Cs - B)) = 1 ∧
      z ^ a * psD P.d (psD P.d B) = z ^ b * EB ∧
      z ^ a * psD P.d (psD P.d (K.pp 2 - K.pp 0)) = z ^ b * EH ∧
      z ^ (a + 2 * ℓ) * psD P.d (psD P.d A) =
        z ^ b * (-(K.τ 1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (2 * ℓ) * RA) ∧
      z ^ (a + 2 * ℓ) * psD P.d (psD P.d Cs) =
        z ^ b * (-(K.τ 0 ^ 3 * B) + z ^ (2 * ℓ) * RC) := by
  have hu0 := K.hτ_unit 0
  have hu1 := K.hτ_unit 1
  have hu2 := K.hτ_unit 2
  have h21 : ev (K.pp 2 - K.pp 1) ≠ 0 := by
    have e : K.pp 2 - K.pp 1 = (K.pp 2 - K.pp 0) - (K.pp 1 - K.pp 0) := by ring
    rw [e, map_sub, h01, sub_zero]; exact hh
  have hc12 : ev (K.τ 2 ^ 2 * (K.pp 2 - K.pp 1)) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hu2) h21
  have hc02 : ev (K.τ 1 ^ 2 * (K.pp 2 - K.pp 0)) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hu1) hh
  obtain ⟨G12, hG12⟩ : ∃ G, G = (K.τ 2 ^ 2 * (K.pp 2 - K.pp 1))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ G, G = (K.τ 1 ^ 2 * (K.pp 2 - K.pp 0))⁻¹ := ⟨_, rfl⟩
  have hinv12 : K.τ 2 ^ 2 * (K.pp 2 - K.pp 1) * G12 = 1 := by
    rw [hG12]; exact PowerSeries.mul_inv_cancel _ hc12
  have hinvC : K.τ 1 ^ 2 * (K.pp 2 - K.pp 0) * Cs = 1 := by
    rw [hCs]; exact PowerSeries.mul_inv_cancel _ hc02
  have e12 : K.qq 2 - K.qq 1 = z ^ (2 * t) * G12 := by
    linear_combination (-(K.qq 2 - K.qq 1)) * hinv12 + G12 * K.hτ2
  have hC : K.qq 2 - K.qq 0 = z ^ (2 * (t + ℓ)) * Cs := by
    linear_combination (-(K.qq 2 - K.qq 0)) * hinvC + Cs * K.hτ1
  obtain ⟨B, hBd⟩ : ∃ B, B = z ^ (2 * ℓ) * Cs - G12 := ⟨_, rfl⟩
  have hB : K.qq 1 - K.qq 0 = z ^ (2 * t) * B := by
    rw [hBd]; linear_combination hC - e12
  have hevB : ev B = -ev G12 := by
    rw [hBd, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul, zero_sub]
  have hG12u : ev G12 ≠ 0 := by
    intro h0
    have e := congrArg ev hinv12
    rw [map_mul, h0, mul_zero, map_one] at e
    exact zero_ne_one e
  have hBu : ev B ≠ 0 := by rw [hevB]; exact neg_ne_zero.mpr hG12u
  have hcA : ev (K.τ 0 ^ 2 * B) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hu0) hBu
  obtain ⟨A, hAd⟩ : ∃ A, A = (K.τ 0 ^ 2 * B)⁻¹ := ⟨_, rfl⟩
  have hinvA : K.τ 0 ^ 2 * B * A = 1 := by
    rw [hAd]; exact PowerSeries.mul_inv_cancel _ hcA
  have hz2t : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hA0 : K.τ 0 ^ 2 * B * (K.pp 1 - K.pp 0) = z ^ (2 * ℓ) := by
    apply mul_left_cancel₀ hz2t
    linear_combination K.hτ0 - (K.τ 0 ^ 2 * (K.pp 1 - K.pp 0)) * hB
  have hA : K.pp 1 - K.pp 0 = z ^ (2 * ℓ) * A := by
    linear_combination (-(K.pp 1 - K.pp 0)) * hinvA + A * hA0
  have hthird : K.τ 2 ^ 2 * ((K.pp 2 - K.pp 0 - z ^ (2 * ℓ) * A) * (z ^ (2 * ℓ) * Cs - B)) = 1 := by
    rw [hBd]
    linear_combination hinv12 + (K.τ 2 ^ 2 * G12) * hA
  refine ⟨A, B, Cs,
    -(2 * K.τ 0 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * B + ((z ^ ℓ * K.τ 2) ^ 3 - K.τ 1 ^ 3) * (z ^ (2 * ℓ) * Cs) +
      z ^ (t + 3 * ℓ) * (K.ex 1 ^ 3 * (K.qq 3 - K.qq 1) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0)),
    triForce (triT K.τ (z ^ ℓ)) K.ex (z ^ (3 * (t + ℓ))) K.pp 2 -
      triForce (triT K.τ (z ^ ℓ)) K.ex (z ^ (3 * (t + ℓ))) K.pp 0,
    -2 * K.τ 0 ^ 3 * A + z ^ ℓ * K.τ 2 ^ 3 * (K.pp 2 - K.pp 0 - z ^ (2 * ℓ) * A) +
      z ^ (3 * t + ℓ) * (K.ex 1 ^ 3 * (K.pp 3 - K.pp 1) - K.ex 0 ^ 3 * (K.pp 3 - K.pp 0)),
    z ^ ℓ * K.τ 2 ^ 3 * B - (2 * K.τ 1 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * Cs +
      z ^ (t + ℓ) * (K.ex 2 ^ 3 * (K.qq 3 - K.qq 2) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0)),
    hA, hB, hC, by linear_combination hinvA, by linear_combination hinvC, hthird, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hz2t
    have e : z ^ (2 * t) * (z ^ a * psD P.d (psD P.d B)) =
        z ^ a * psD P.d (psD P.d (K.qq 1 - K.qq 0)) := by
      rw [hB, psD_X_pow_mul, psD_X_pow_mul]; ring
    rw [e, map_sub, map_sub, mul_sub, K.hNq 1, K.hNq 0]
    simp only [triForce, triT]
    linear_combination z ^ b * ((-2 * K.τ 0 ^ 3 - (z ^ ℓ * K.τ 2) ^ 3) * hB +
      (-K.τ 1 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * hC)
  · rw [map_sub, map_sub, mul_sub, K.hNp 2, K.hNp 0]; ring
  · have e : z ^ (a + 2 * ℓ) * psD P.d (psD P.d A) =
        z ^ a * psD P.d (psD P.d (K.pp 1 - K.pp 0)) := by
      rw [hA, psD_X_pow_mul, psD_X_pow_mul]; ring
    rw [e, map_sub, map_sub, mul_sub, K.hNp 1, K.hNp 0]
    simp only [triForce, triT]
    linear_combination (-(2 * K.τ 0 ^ 3 + (z ^ ℓ * K.τ 2) ^ 3) * z ^ b) * hA
  · apply mul_left_cancel₀ hz2t
    have e : z ^ (2 * t) * (z ^ (a + 2 * ℓ) * psD P.d (psD P.d Cs)) =
        z ^ a * psD P.d (psD P.d (K.qq 2 - K.qq 0)) := by
      rw [hC, psD_X_pow_mul, psD_X_pow_mul]; ring
    rw [e, map_sub, map_sub, mul_sub, K.hNq 2, K.hNq 0]
    simp only [triForce, triT]
    linear_combination z ^ b * (((z ^ ℓ * K.τ 2) ^ 3 - K.τ 0 ^ 3) * hB +
      (-2 * K.τ 1 ^ 3 - (z ^ ℓ * K.τ 2) ^ 3) * hC)

omit [CharZero C] in
/-- Opposite leading coefficients of the two equal-order lengths (`ℓ > 0`). -/
theorem ev_τ1 (hℓ : 0 < ℓ) : ev (K.τ 1) = -ev (K.τ 0) := by
  have h := congrArg ev K.hU
  simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
  rw [zero_pow (by omega), zero_pow (by have := K.ht; omega), zero_mul, zero_mul, add_zero] at h
  linear_combination h

omit [CharZero C] in
/-- **Order count of Section 4.13** (Section `sec:d2-tangent-true-triangle`): `δ = 2m - 3s ≥ a = 2ℓ`. -/
theorem true_order (hℓ : 0 < ℓ) (hh : ev (K.pp 2 - K.pp 0) ≠ 0)
    (h01 : ev (K.pp 1 - K.pp 0) = 0) : a + 2 * ℓ ≤ b := by
  obtain ⟨A, B, Cs, EB, EH, RA, RC, -, -, -, -, -, -, -, -, eA, -⟩ := K.true_div hℓ hh h01
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
  have hz : (z ^ b : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have e : z ^ (c + 1) * psD P.d (psD P.d A) =
      -(K.τ 1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (2 * ℓ) * RA := by
    apply mul_left_cancel₀ hz
    rw [← eA, hc]; ring
  have h := congrArg ev e
  simp only [map_mul, map_add, map_neg, map_pow, PowerSeries.constantCoeff_X] at h
  rw [zero_pow (Nat.succ_ne_zero c), zero_pow (by omega : 2 * ℓ ≠ 0), zero_mul, zero_mul,
    add_zero] at h
  have h' : ev (K.τ 1) ^ 3 * ev (K.pp 2 - K.pp 0) = 0 := by linear_combination h
  have hu1 : ev (K.τ 1) ≠ 0 := K.hτ_unit 1
  exact (mul_ne_zero (pow_ne_zero 3 hu1) hh) h'

end TriCore

omit [CharZero C] in
/-- **Leading identities of Section 4.13** for `j = δ - 2ℓ` (Section `sec:d2-tangent-true-triangle`), with
`h = (p₂ - p₀)|₀`, `B, A, Cs` the divided limits (`AB = h Cs = β²`), `ν` the leading divided
reciprocal of the third edge (`ν² (-hB) = 1`). -/
theorem TriCore.true_lead {P : FlowCoeff C F} {t ℓ a j : ℕ} (K : TriCore P t ℓ a (a + 2 * ℓ + j))
    (hℓ : 0 < ℓ) (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0) :
    ∃ Bv Av Cv β ν : F, β ≠ 0 ∧ Bv ≠ 0 ∧ Bv * Av = β ^ 2 ∧
      ev (K.pp 2 - K.pp 0) * Cv = β ^ 2 ∧ ν ^ 2 * (-(ev (K.pp 2 - K.pp 0) * Bv)) = 1 ∧
      P.d (P.d (ev (K.pp 2 - K.pp 0))) = 0 ∧ P.d (P.d Bv) = 0 ∧
      P.d (P.d Av) = (0 : F) ^ j * (ev (K.pp 2 - K.pp 0) * β⁻¹ ^ 3) ∧
      P.d (P.d Cv) = (0 : F) ^ j * (-(Bv * β⁻¹ ^ 3)) ∧
      (j < ℓ → 4 * P.d (Bv * ev (K.pp 2 - K.pp 0)) * β⁻¹ ^ 3 -
        3 * (Bv * ev (K.pp 2 - K.pp 0)) * β⁻¹ ^ 5 * P.d (β ^ 2) = 0) ∧
      (ℓ ≤ j → P.d (P.d (P.d (β ^ 3 * ν))) + P.d (P.d (P.d (β ^ 3 * ν))) =
        (0 : F) ^ (j - ℓ) * (4 * P.d (Bv * ev (K.pp 2 - K.pp 0)) * β⁻¹ ^ 3 -
          3 * (Bv * ev (K.pp 2 - K.pp 0)) * β⁻¹ ^ 5 * P.d (β ^ 2))) := by
  obtain ⟨A, B, Cs, EB, EH, RA, RC, hA, hB, hC, hAB, hHC, h3, eB, eH, eA, eC⟩ :=
    K.true_div hℓ hh h01
  have hσ1 := K.ev_τ1 hℓ
  have hu0 := K.hτ_unit 0
  have hUK := K.hU
  have ht := K.ht
  obtain ⟨H, hH⟩ : ∃ H, H = K.pp 2 - K.pp 0 := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = K.τ 0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = K.τ 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = K.τ 2 := ⟨_, rfl⟩
  rw [← hH] at hh hHC h3 eH eA ⊢
  rw [← hs0] at hAB eC hσ1 hu0 hUK
  rw [← hs1] at hHC eA hσ1 hUK
  rw [← hs2] at h3 hUK
  obtain ⟨WA, hWA⟩ : ∃ WA, WA = -(s1 ^ 3 * H) + z ^ (2 * ℓ) * RA := ⟨_, rfl⟩
  obtain ⟨WC, hWC⟩ : ∃ WC, WC = -(s0 ^ 3 * B) + z ^ (2 * ℓ) * RC := ⟨_, rfl⟩
  rw [← hWA] at eA
  rw [← hWC] at eC
  have hza : (z ^ a : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hza2 : (z ^ (a + 2 * ℓ) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have eB' : psD P.d (psD P.d B) = z ^ (j + 2 * ℓ) * EB := by
    apply mul_left_cancel₀ hza; rw [eB]; ring
  have eH' : psD P.d (psD P.d H) = z ^ (j + 2 * ℓ) * EH := by
    apply mul_left_cancel₀ hza; rw [eH]; ring
  have eA' : psD P.d (psD P.d A) = z ^ j * WA := by
    apply mul_left_cancel₀ hza2; rw [eA]; ring
  have eC' : psD P.d (psD P.d Cs) = z ^ j * WC := by
    apply mul_left_cancel₀ hza2; rw [eC]; ring
  obtain ⟨V, hV⟩ : ∃ V, V = z ^ t * (PowerSeries.C (algebraMap C F K.U) -
      (K.ex 0 + K.ex 1 + K.ex 2)) - s2 := ⟨_, rfl⟩
  have hVs : s0 + s1 = z ^ ℓ * V := by rw [hV]; linear_combination hUK
  obtain ⟨Rr, hR⟩ := two_products_third P.d eB' eA' eH' eC' hAB hHC hVs
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ev s0 := ⟨_, rfl⟩
  obtain ⟨h, hhd⟩ : ∃ h, h = ev H := ⟨_, rfl⟩
  obtain ⟨Bv, hBv⟩ : ∃ Bv, Bv = ev B := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ev s2 := ⟨_, rfl⟩
  rw [← hσ] at hσ1 hu0
  rw [← hhd] at hh ⊢
  have z0 : ∀ c : ℕ, 0 < c → ev (z ^ c) = 0 := fun c hc => by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have gAB : Bv * ev A * σ ^ 2 = 1 := by
    have e := congrArg ev hAB
    rw [map_mul, map_mul, map_pow, map_one, ← hBv, ← hσ] at e
    exact e
  have gHC : h * ev Cs * σ ^ 2 = 1 := by
    have e := congrArg ev hHC
    rw [map_mul, map_mul, map_pow, map_one, ← hhd, hσ1, neg_sq] at e
    exact e
  have g3 : ν ^ 2 * (-(h * Bv)) = 1 := by
    have e := congrArg ev h3
    rw [map_mul, map_mul, map_pow, map_sub, map_sub, map_mul, map_mul, z0 _ (by omega), zero_mul,
      zero_mul, sub_zero, zero_sub, map_one, ← hν, ← hhd, ← hBv] at e
    linear_combination e
  have hBv0 : Bv ≠ 0 := by
    rintro h0; rw [h0, zero_mul, zero_mul] at gAB; exact zero_ne_one gAB
  obtain ⟨β, hβ⟩ : ∃ β, β = σ⁻¹ := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := by rw [hβ]; exact inv_ne_zero hu0
  have hβσ : β * σ = 1 := by rw [hβ]; exact inv_mul_cancel₀ hu0
  have hσβ : β⁻¹ = σ := by rw [hβ, inv_inv]
  have evWA : ev WA = σ ^ 3 * h := by
    rw [hWA, map_add, map_neg, map_mul, map_mul, map_pow, z0 _ (by omega), zero_mul, hσ1, ← hhd]
    ring
  have evWC : ev WC = -(σ ^ 3 * Bv) := by
    rw [hWC, map_add, map_neg, map_mul, map_mul, map_pow, z0 _ (by omega), zero_mul, ← hσ, ← hBv]
    ring
  have dh : P.d (P.d h) = 0 := by
    have e := congrArg ev eH'
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, z0 _ (by omega), zero_mul, ← hhd] at e
    exact e
  have dB : P.d (P.d Bv) = 0 := by
    have e := congrArg ev eB'
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, z0 _ (by omega), zero_mul, ← hBv] at e
    exact e
  have aA : P.d (P.d (ev A)) = (0 : F) ^ j * (h * β⁻¹ ^ 3) := by
    have e := congrArg ev eA'
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      evWA] at e
    rw [e, hσβ]; ring
  have aC : P.d (P.d (ev Cs)) = (0 : F) ^ j * (-(Bv * β⁻¹ ^ 3)) := by
    have e := congrArg ev eC'
    rw [constantCoeff_psD, constantCoeff_psD, map_mul, map_pow, PowerSeries.constantCoeff_X,
      evWC] at e
    rw [e, hσβ]; ring
  obtain ⟨Br, hBr⟩ : ∃ Br, Br = (3 * psD P.d B * WA + B * psD P.d WA) -
      (3 * psD P.d H * WC + H * psD P.d WC) := ⟨_, rfl⟩
  rw [← hBr] at hR
  have evBr : ev Br = 4 * P.d (Bv * h) * β⁻¹ ^ 3 - 3 * (Bv * h) * β⁻¹ ^ 5 * P.d (β ^ 2) := by
    rw [← lead_bracket P.d hβσ, hBr]
    simp only [map_sub, map_add, map_mul, constantCoeff_psD, map_ofNat]
    rw [evWA, evWC, ← hhd, ← hBv]
  have hBA : Bv * ev A = β ^ 2 := by
    linear_combination β ^ 2 * gAB - Bv * ev A * (β * σ + 1) * hβσ
  have hHCv : h * ev Cs = β ^ 2 := by
    linear_combination β ^ 2 * gHC - h * ev Cs * (β * σ + 1) * hβσ
  refine ⟨Bv, ev A, ev Cs, β, ν, hβ0, hBv0, hBA, hHCv, g3, dh, dB, aA, aC, ?_, ?_⟩
  · intro hlt
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hlt
    have hz : (z ^ j : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hcanc : z ^ (c + 1) * psD P.d (psD P.d (psD P.d (V * (s1 - s0) * (B * A) * (H * Cs)))) =
        Br + z ^ (2 * ℓ) * Rr := by
      apply mul_left_cancel₀ hz
      have e : z ^ ℓ = z ^ j * z ^ (c + 1) := by
        rw [← pow_add, show ℓ = j + (c + 1) by omega]
      rw [e] at hR
      linear_combination hR
    have e := congrArg ev hcanc
    rw [RingHom.map_mul, RingHom.map_add, RingHom.map_mul, z0 _ (by omega), z0 _ (by omega),
      zero_mul, zero_mul, add_zero] at e
    rw [← evBr]; exact e.symm
  · intro hge
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hge
    have hz : (z ^ ℓ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hcanc : psD P.d (psD P.d (psD P.d (V * (s1 - s0) * (B * A) * (H * Cs)))) =
        z ^ c * Br + z ^ (c + 2 * ℓ) * Rr := by
      apply mul_left_cancel₀ hz
      have e : z ^ j = z ^ ℓ * z ^ c := by rw [← pow_add, hc]
      have e' : z ^ (j + 2 * ℓ) = z ^ ℓ * z ^ (c + 2 * ℓ) := by
        rw [← pow_add]; congr 1; omega
      rw [e, e'] at hR
      linear_combination hR
    have evT : ev (V * (s1 - s0) * (B * A) * (H * Cs)) = β ^ 3 * ν + β ^ 3 * ν := by
      have evV : ev V = -ν := by
        rw [hV, map_sub, map_mul, z0 _ ht, zero_mul, zero_sub, ← hν]
      rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
        RingHom.map_sub, evV, hσ1, ← hσ, ← hBv, ← hhd, hBA, hHCv]
      linear_combination (2 * β ^ 3 * ν) * hβσ
    have e := congrArg ev hcanc
    rw [constantCoeff_psD, constantCoeff_psD, constantCoeff_psD, evT, RingHom.map_add,
      RingHom.map_mul, RingHom.map_mul, z0 _ (by omega : 0 < c + 2 * ℓ), zero_mul, add_zero, evBr,
      RingHom.map_pow, PowerSeries.constantCoeff_X] at e
    simp only [map_add] at e
    rw [show j - ℓ = c by omega]
    exact e

/-- **Section 4.13, critical order `δ = a`** (`j = 0`, Section `sec:d2-tangent-true-triangle`): the divided equations
`A'' = h β⁻³`, `Cs'' = -B β⁻³` with `AB = h Cs = β²` and affine `B, h` are the critical adjacent
equations of Section 4.5 for `(E/B, E/h)`; impossible. -/
theorem TriCore.true_crit_false {P : FlowCoeff C F} {t ℓ a : ℕ} (K : TriCore P t ℓ a (a + 2 * ℓ))
    (hℓ : 0 < ℓ) (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0) : False := by
  obtain ⟨Bv, Av, Cv, β, ν, hβ0, hBv0, hBA, hHC, -, dh, dB, aA, aC, -, -⟩ :=
    TriCore.true_lead (j := 0) K hℓ hh h01
  rw [pow_zero, one_mul] at aA aC
  have eA : β ^ 2 / Bv = Av := by rw [div_eq_iff hBv0]; linear_combination -hBA
  have eC : β ^ 2 / ev (K.pp 2 - K.pp 0) = Cv := by
    rw [div_eq_iff hh]; linear_combination -hHC
  refine adjacent_critical P.d 1 one_ne_zero hBv0 hh hβ0 dB dh ?_ ?_
  · rw [eA, aA, map_one, one_mul]
  · rw [eC, aC, map_one, one_mul]

/-- **Leading data of Section 4.13 for `j ≥ ℓ`** (Section `sec:d2-tangent-true-triangle`): affine `h` (nonconstant), `B`,
`E/h`, `E/B` (`E = β²`), third divided reciprocal `ν` with `ν² (-hB) = 1`, and
`2 (β³ ν)''' = lam (4 T' β⁻³ - 3 T β⁻⁵ E')`, `T = hB`; `lam = 1` for `j = ℓ` and `0` for `j > ℓ`. -/
def TrueTriangleHigh (P : FlowCoeff C F) (lam : C) : Prop :=
  ∃ h B β ν : F, h ≠ 0 ∧ B ≠ 0 ∧ β ≠ 0 ∧ P.d h ≠ 0 ∧ P.d (P.d h) = 0 ∧ P.d (P.d B) = 0 ∧
    P.d (P.d (β ^ 2 / h)) = 0 ∧ P.d (P.d (β ^ 2 / B)) = 0 ∧ ν ^ 2 * (-(h * B)) = 1 ∧
    2 * P.d (P.d (P.d (β ^ 3 * ν))) = algebraMap C F lam *
      (4 * P.d (h * B) * β⁻¹ ^ 3 - 3 * (h * B) * β⁻¹ ^ 5 * P.d (β ^ 2))

omit [CharZero C] in
/-- **Section 4.13, `j ≥ ℓ`**: the series yield `TrueTriangleHigh`. -/
theorem TriCore.trueTriangleHigh {P : FlowCoeff C F} {t ℓ a j : ℕ}
    (K : TriCore P t ℓ a (a + 2 * ℓ + j)) (hℓ : 0 < ℓ) (hj : 0 < j) (hge : ℓ ≤ j)
    (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0)
    (hvar : P.d (ev (K.pp 2 - K.pp 0)) ≠ 0) :
    TrueTriangleHigh P (if j = ℓ then 1 else 0) := by
  obtain ⟨Bv, Av, Cv, β, ν, hβ0, hBv0, hBA, hHC, g3, dh, dB, aA, aC, -, hhi⟩ :=
    K.true_lead hℓ hh h01
  rw [zero_pow (by omega), zero_mul] at aA aC
  have eA : β ^ 2 / Bv = Av := by rw [div_eq_iff hBv0]; linear_combination -hBA
  have eC : β ^ 2 / ev (K.pp 2 - K.pp 0) = Cv := by
    rw [div_eq_iff hh]; linear_combination -hHC
  refine ⟨_, Bv, β, ν, hh, hBv0, hβ0, hvar, dh, dB, by rw [eC]; exact aC, by rw [eA]; exact aA,
    g3, ?_⟩
  have e := hhi hge
  rw [mul_comm Bv] at e
  by_cases hjl : j = ℓ
  · subst hjl
    rw [ite_eq_left rfl, map_one, one_mul]
    rw [Nat.sub_self, pow_zero, one_mul] at e
    linear_combination e
  · rw [ite_eq_right hjl, map_zero, zero_mul]
    rw [zero_pow (by omega), zero_mul] at e
    linear_combination e

/-- **Section 4.13, `0 < j < ℓ`** (Section `sec:d2-tangent-true-triangle`): `E³ ∝ T⁴`, i.e. the first alternative of
`TrueTriangleLeading`, for nonconstant `h`. -/
theorem TriCore.trueTriangleLeading_of_lt {P : FlowCoeff C F} {t ℓ a j : ℕ}
    (K : TriCore P t ℓ a (a + 2 * ℓ + j)) (hℓ : 0 < ℓ) (hj : 0 < j) (hlt : j < ℓ)
    (hh : ev (K.pp 2 - K.pp 0) ≠ 0) (h01 : ev (K.pp 1 - K.pp 0) = 0)
    (hvar : P.d (ev (K.pp 2 - K.pp 0)) ≠ 0) : TrueTriangleLeading P := by
  obtain ⟨Bv, Av, Cv, β, ν, hβ0, hBv0, hBA, hHC, -, dh, dB, aA, -, hlo, -⟩ :=
    K.true_lead hℓ hh h01
  rw [zero_pow (by omega), zero_mul] at aA
  have hid := hlo hlt
  obtain ⟨a1, b1, eh⟩ := P.exists_aff dh
  obtain ⟨a2, b2, eB⟩ := P.exists_aff dB
  obtain ⟨a3, b3, eA⟩ := P.exists_aff aA
  rw [eh] at hvar hid
  rw [eB] at hBv0 hBA hid
  rw [eA] at hBA
  have ha1 : a1 ≠ 0 := by
    rintro rfl
    rw [P.d_aeval_aff, map_zero] at hvar
    exact hvar rfl
  have hB0 : aff a2 b2 ≠ 0 := by
    rintro h0; rw [h0, map_zero] at hBv0; exact hBv0 rfl
  have hE : Polynomial.aeval P.ξ (aff a3 b3 * aff a2 b2) = β ^ 2 := by
    rw [map_mul, ← hBA]; ring
  have hT : Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2) =
      Polynomial.aeval P.ξ (aff a2 b2) * Polynomial.aeval P.ξ (aff a1 b1) := by
    rw [map_mul]; ring
  rw [← hT] at hid
  refine Or.inl ⟨aff a3 b3 * aff a2 b2, aff a1 b1 * aff a2 b2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro h0
    rw [h0, map_zero] at hE
    exact pow_ne_zero 2 hβ0 hE.symm
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have e1 : (aff a3 b3).natDegree ≤ 1 := Polynomial.natDegree_linear_le
    have e2 : (aff a2 b2).natDegree ≤ 1 := Polynomial.natDegree_linear_le
    omega
  · have h1 : aff a1 b1 ≠ 0 := by
      intro h0
      have e := congrArg (fun p => Polynomial.coeff p 1) h0
      simp [aff] at e
      exact ha1 e
    rw [Polynomial.natDegree_mul h1 hB0]
    have e1 : (aff a1 b1).natDegree = 1 := Polynomial.natDegree_linear ha1
    omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have e1 : (aff a1 b1).natDegree ≤ 1 := Polynomial.natDegree_linear_le
    have e2 : (aff a2 b2).natDegree ≤ 1 := Polynomial.natDegree_linear_le
    omega
  · apply P.aeval_xi_injective
    have hd : P.d (Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2)) =
        Polynomial.aeval P.ξ (Polynomial.derivative (aff a1 b1 * aff a2 b2)) := P.d_aeval _
    have hdE : P.d (β ^ 2) =
        Polynomial.aeval P.ξ (Polynomial.derivative (aff a3 b3 * aff a2 b2)) := by
      rw [← hE]; exact P.d_aeval _
    have hE2 : Polynomial.aeval P.ξ (aff a3 b3) * Polynomial.aeval P.ξ (aff a2 b2) = β ^ 2 := by
      rw [← hE, map_mul]
    have hT2 : Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2) =
        Polynomial.aeval P.ξ (aff a1 b1) * Polynomial.aeval P.ξ (aff a2 b2) := map_mul _ _ _
    simp only [map_mul, map_ofNat]
    rw [← hd, ← hdE]
    have e := congrArg (fun x => x * β ^ 5) hid
    simp only [zero_mul] at e
    have e2 : β⁻¹ ^ 3 * β ^ 5 = β ^ 2 := by field_simp
    have e3 : β⁻¹ ^ 5 * β ^ 5 = 1 := by field_simp
    linear_combination e + (4 * P.d (Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2))) * (-e2) +
      (3 * Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2) * P.d (β ^ 2)) * e3 +
      (4 * P.d (Polynomial.aeval P.ξ (aff a1 b1 * aff a2 b2))) * hE2 + (3 * P.d (β ^ 2)) * hT2

/-! ### Section 4.12, `δ < 0`: the leading force kernel -/

/-- **Section 4.12, `δ < 0`**: for an isolated nontrue triangle whose common
length order `t` satisfies `2m < 3t`, the leading interior forces vanish in both columns; this is
the first alternative of `TriangleLeading`. -/
theorem TriCore.triangleLeading_of_neg {P : FlowCoeff C F} {t a : ℕ} (K : TriCore P t 0 a 0)
    (ha : 0 < a) (h1 : ev (K.pp 1 - K.pp 0) ≠ 0) (h2 : ev (K.pp 2 - K.pp 0) ≠ 0) :
    TriangleLeading P := by
  have ht := K.ht
  have hu0 := K.hτ_unit 0
  have hu1 := K.hτ_unit 1
  have hu2 := K.hτ_unit 2
  have k0 := K.hτ0
  have k1 := K.hτ1
  have k2 := K.hτ2
  rw [Nat.add_zero] at k0 k1
  have hz2t : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hc1 : ev (K.τ 0 ^ 2 * (K.pp 1 - K.pp 0)) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hu0) h1
  have hc2 : ev (K.τ 1 ^ 2 * (K.pp 2 - K.pp 0)) ≠ 0 := by
    rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 hu1) h2
  obtain ⟨E1, hE1⟩ : ∃ G, G = (K.τ 0 ^ 2 * (K.pp 1 - K.pp 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ G, G = (K.τ 1 ^ 2 * (K.pp 2 - K.pp 0))⁻¹ := ⟨_, rfl⟩
  have i1 : K.τ 0 ^ 2 * (K.pp 1 - K.pp 0) * E1 = 1 := by
    rw [hE1]; exact PowerSeries.mul_inv_cancel _ hc1
  have i2 : K.τ 1 ^ 2 * (K.pp 2 - K.pp 0) * E2 = 1 := by
    rw [hE2]; exact PowerSeries.mul_inv_cancel _ hc2
  have hq1 : K.qq 1 - K.qq 0 = z ^ (2 * t) * E1 := by
    linear_combination (-(K.qq 1 - K.qq 0)) * i1 + E1 * k0
  have hq2 : K.qq 2 - K.qq 0 = z ^ (2 * t) * E2 := by
    linear_combination (-(K.qq 2 - K.qq 0)) * i2 + E2 * k1
  have hG : K.qq 2 - K.qq 1 = z ^ (2 * t) * (E2 - E1) := by linear_combination hq2 - hq1
  have i3 : K.τ 2 ^ 2 * (K.pp 2 - K.pp 1) * (E2 - E1) = 1 := by
    apply mul_left_cancel₀ hz2t
    linear_combination k2 - (K.τ 2 ^ 2 * (K.pp 2 - K.pp 1)) * hG
  have q1eq : z ^ a * psD P.d (psD P.d E1) = -2 * K.τ 0 ^ 3 * E1 + K.τ 2 ^ 3 * (E2 - E1) -
      K.τ 1 ^ 3 * E2 + z ^ t * (K.ex 1 ^ 3 * (K.qq 3 - K.qq 1) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0)) := by
    apply mul_left_cancel₀ hz2t
    have e : z ^ (2 * t) * (z ^ a * psD P.d (psD P.d E1)) =
        z ^ a * psD P.d (psD P.d (K.qq 1 - K.qq 0)) := by
      rw [hq1, psD_X_pow_mul, psD_X_pow_mul]; ring
    rw [e, map_sub, map_sub, mul_sub, K.hNq 1, K.hNq 0]
    simp only [triForce, triT, pow_zero, one_mul, Nat.add_zero]
    linear_combination (-2 * K.τ 0 ^ 3) * hq1 + K.τ 2 ^ 3 * hG - K.τ 1 ^ 3 * hq2
  have q2eq : z ^ a * psD P.d (psD P.d E2) = -2 * K.τ 1 ^ 3 * E2 - K.τ 2 ^ 3 * (E2 - E1) -
      K.τ 0 ^ 3 * E1 + z ^ t * (K.ex 2 ^ 3 * (K.qq 3 - K.qq 2) - K.ex 0 ^ 3 * (K.qq 3 - K.qq 0)) := by
    apply mul_left_cancel₀ hz2t
    have e : z ^ (2 * t) * (z ^ a * psD P.d (psD P.d E2)) =
        z ^ a * psD P.d (psD P.d (K.qq 2 - K.qq 0)) := by
      rw [hq2, psD_X_pow_mul, psD_X_pow_mul]; ring
    rw [e, map_sub, map_sub, mul_sub, K.hNq 2, K.hNq 0]
    simp only [triForce, triT, pow_zero, one_mul, Nat.add_zero]
    linear_combination (-2 * K.τ 1 ^ 3) * hq2 - K.τ 2 ^ 3 * hG - K.τ 0 ^ 3 * hq1
  have p0eq : z ^ a * psD P.d (psD P.d (K.pp 0)) = K.τ 0 ^ 3 * (K.pp 1 - K.pp 0) +
      K.τ 1 ^ 3 * (K.pp 2 - K.pp 0) + z ^ (3 * t) * (K.ex 0 ^ 3 * (K.pp 3 - K.pp 0)) := by
    rw [K.hNp 0]
    simp only [triForce, triT, pow_zero, one_mul, Nat.add_zero]
  have p1eq : z ^ a * psD P.d (psD P.d (K.pp 1)) = K.τ 0 ^ 3 * (K.pp 0 - K.pp 1) +
      K.τ 2 ^ 3 * (K.pp 2 - K.pp 1) + z ^ (3 * t) * (K.ex 1 ^ 3 * (K.pp 3 - K.pp 1)) := by
    rw [K.hNp 1]
    simp only [triForce, triT, pow_zero, one_mul, Nat.add_zero]
  have z0 : ∀ c : ℕ, 0 < c → ev (z ^ c) = 0 := fun c hc => by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  obtain ⟨σ0, hσ0⟩ : ∃ σ, σ = ev (K.τ 0) := ⟨_, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ σ, σ = ev (K.τ 1) := ⟨_, rfl⟩
  obtain ⟨σ2, hσ2⟩ : ∃ σ, σ = ev (K.τ 2) := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d, d = ev (K.pp 1 - K.pp 0) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, d = ev (K.pp 2 - K.pp 0) := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ d, d = ev E1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ d, d = ev E2 := ⟨_, rfl⟩
  rw [← hσ0] at hu0
  rw [← hσ1] at hu1
  rw [← hσ2] at hu2
  have hd21 : ev (K.pp 2 - K.pp 1) = d2 - d1 := by
    rw [hd1, hd2, ← map_sub]; congr 1; ring
  have hd10 : ev (K.pp 0 - K.pp 1) = -d1 := by
    rw [hd1, ← map_neg]; congr 1; ring
  have g1 : σ0 ^ 2 * (d1 * e1) = 1 := by
    have e := congrArg ev i1
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_one, ← hσ0, ← hd1,
      ← he1] at e
    linear_combination e
  have g2 : σ1 ^ 2 * (d2 * e2) = 1 := by
    have e := congrArg ev i2
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_one, ← hσ1, ← hd2,
      ← he2] at e
    linear_combination e
  have g3 : σ2 ^ 2 * ((d2 - d1) * (e2 - e1)) = 1 := by
    have e := congrArg ev i3
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_pow, RingHom.map_one, hd21,
      RingHom.map_sub, ← hσ2, ← he1, ← he2] at e
    linear_combination e
  have fP1 : d1 * σ0 ^ 3 + d2 * σ1 ^ 3 = 0 := by
    have e := congrArg ev p0eq
    rw [RingHom.map_mul, z0 a ha, zero_mul, RingHom.map_add, RingHom.map_add, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul, z0 _ (by omega : 0 < 3 * t), zero_mul, add_zero,
      RingHom.map_pow, RingHom.map_pow, ← hσ0, ← hσ1, ← hd1, ← hd2] at e
    linear_combination -e
  have fP2 : -d1 * σ0 ^ 3 + (d2 - d1) * σ2 ^ 3 = 0 := by
    have e := congrArg ev p1eq
    rw [RingHom.map_mul, z0 a ha, zero_mul, RingHom.map_add, RingHom.map_add, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_mul, z0 _ (by omega : 0 < 3 * t), zero_mul, add_zero,
      RingHom.map_pow, RingHom.map_pow, ← hσ0, ← hσ2, hd10, hd21] at e
    linear_combination -e
  have fA : -2 * σ0 ^ 3 * e1 + σ2 ^ 3 * (e2 - e1) - σ1 ^ 3 * e2 = 0 := by
    have e := congrArg ev q1eq
    rw [RingHom.map_mul, z0 a ha, zero_mul, RingHom.map_add, RingHom.map_mul (ev) (z ^ t),
      z0 t ht, zero_mul, add_zero] at e
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat] at e
    rw [← hσ0, ← hσ1, ← hσ2, ← he1, ← he2] at e
    linear_combination -e
  have fB : -2 * σ1 ^ 3 * e2 - σ2 ^ 3 * (e2 - e1) - σ0 ^ 3 * e1 = 0 := by
    have e := congrArg ev q2eq
    rw [RingHom.map_mul, z0 a ha, zero_mul, RingHom.map_add, RingHom.map_mul (ev) (z ^ t),
      z0 t ht, zero_mul, add_zero] at e
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at e
    rw [← hσ0, ← hσ1, ← hσ2, ← he1, ← he2] at e
    linear_combination -e
  have h3F : (3 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 3]; exact (_root_.map_ne_zero _).mpr three_ne_zero
  have fM1 : e1 * σ0 ^ 3 + e2 * σ1 ^ 3 = 0 := by
    apply mul_left_cancel₀ h3F
    linear_combination -fA - fB
  refine Or.inl ⟨d1, d2, e1, e2, σ0⁻¹, σ1⁻¹, σ2⁻¹, ?_, ?_, ?_, inv_ne_zero hu0, inv_ne_zero hu1,
    inv_ne_zero hu2, ?_, ?_, ?_⟩
  · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right g1
  · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right g2
  · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right g3
  · rw [inv_pow, inv_inv, inv_pow, inv_inv]; exact fP1
  · rw [inv_pow, inv_inv, inv_pow, inv_inv]; exact fP2
  · rw [inv_pow, inv_inv, inv_pow, inv_inv]; exact fM1

/-! ## The raw inertial model -/

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F

omit [CharZero C] [Algebra C F] in
/-- A Laurent series of order `-n` is `z^{-n}` times a power-series unit. -/
theorem exists_unit_of_orderTop (r : LaurentSeries F) (n : ℕ)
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

omit [CharZero C] in
/-- Newton's equations of the raw model in divided form for the triangle labelling, up to the
factor `z^{2m - 3n}`. -/
theorem newton_transfer_tri (d : Derivation C F F) (m : ℤ) (n : ℕ) (rr : Fin 6 → LaurentSeries F)
    (s : Fin 3 → PowerSeries F) (ex : Fin 3 → PowerSeries F) (w : PowerSeries F)
    (hw : (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 = ofPS w)
    (h0 : HahnSeries.single (n : ℤ) (1 : F) * rr 0 = ofPS (s 0))
    (h1 : HahnSeries.single (n : ℤ) (1 : F) * rr 1 = ofPS (s 1))
    (h3 : HahnSeries.single (n : ℤ) (1 : F) * rr 3 = ofPS (s 2))
    (h2 : rr 2 = ofPS (ex 0)) (h4 : rr 4 = ofPS (ex 1)) (h5 : rr 5 = ofPS (ex 2))
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, f i = ofPS (ff i))
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    ∀ i, ofPS (psD d (psD d (ff i))) =
      HahnSeries.single (2 * m - 3 * n) (1 : F) * ofPS (triForce s ex w ff i) := by
  have hk : (HahnSeries.single (2 * m) (1 : F) : LaurentSeries F) =
      HahnSeries.single (2 * m - 3 * n) (1 : F) * (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 := by
    have e : (2 * m : ℤ) = (2 * m - 3 * n) + ((n : ℤ) + n + n) := by ring
    rw [pow_three', HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_one, mul_one, mul_one, ← e]
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  intro i
  fin_cases i
  · show ofPS (psD d (psD d (ff 0))) = _ * ofPS (triForce s ex w ff 0)
    rw [← serD2_ofPS, ← hf 0, hN 0, F0, hk]
    simp only [triForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h1, ← h2, ← hw]; ring
  · show ofPS (psD d (psD d (ff 1))) = _ * ofPS (triForce s ex w ff 1)
    rw [← serD2_ofPS, ← hf 1, hN 1, F1, hk]
    simp only [triForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h3, ← h4, ← hw]; ring
  · show ofPS (psD d (psD d (ff 2))) = _ * ofPS (triForce s ex w ff 2)
    rw [← serD2_ofPS, ← hf 2, hN 2, F2, hk]
    simp only [triForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h1, ← h3, ← h5, ← hw]; ring
  · show ofPS (psD d (psD d (ff 3))) = _ * ofPS (triForce s ex w ff 3)
    rw [← serD2_ofPS, ← hf 3, hN 3, F3, hk]
    simp only [triForce, map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h2, ← h4, ← h5, ← hw]; ring

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

omit [CharZero C] in
/-- **Divided system of a triangle** `{0,1,2}`: reciprocals of `{0,1}`, `{0,2}` of order
`-(t+ℓ)`, of `{1,2}` of order `-t`, exterior reciprocals regular; `b - a = 2m - 3(t+ℓ)`. -/
theorem exists_triCore {t ℓ : ℕ} (ht : 0 < t)
    (hr0 : (T.rr 0).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (a b : ℕ) (hab : (b : ℤ) = 2 * m - 3 * ((t + ℓ : ℕ) : ℤ) + a) :
    ∃ K : TriCore P t ℓ a b, (∀ i, ofPS (K.pp i) = T.p i) ∧ (∀ i, ofPS (K.qq i) = T.q i) := by
  choose pp hpp using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.p i)).mp (T.hp_reg i)
  choose qq hqq using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.q i)).mp (T.hq_reg i)
  obtain ⟨x2, hx2⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hext 2 (by decide) (by decide) (by decide))
  obtain ⟨x4, hx4⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hext 4 (by decide) (by decide) (by decide))
  obtain ⟨x5, hx5⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp
    (hext 5 (by decide) (by decide) (by decide))
  obtain ⟨s0, hs0, hs0u⟩ := exists_unit_of_orderTop (T.rr 0) (t + ℓ) hr0
  obtain ⟨s1, hs1, hs1u⟩ := exists_unit_of_orderTop (T.rr 1) (t + ℓ) hr1
  obtain ⟨s2, hs2, hs2u⟩ := exists_unit_of_orderTop (T.rr 3) t hr3
  have hXs : HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F) = ofPS (PowerSeries.X ^ (t + ℓ)) :=
    (HahnSeries.ofPowerSeries_X_pow (t + ℓ)).symm
  have hXt : HahnSeries.single (t : ℤ) (1 : F) = ofPS (PowerSeries.X ^ t) :=
    (HahnSeries.ofPowerSeries_X_pow t).symm
  have hs2' : HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F) * T.rr 3 = ofPS (PowerSeries.X ^ ℓ * s2) := by
    rw [map_mul, ← hs2, hXt, ← mul_assoc, ← map_mul, ← pow_add, hXs, add_comm ℓ t]
  have hw : (HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F)) ^ 3 =
      ofPS (PowerSeries.X ^ (3 * (t + ℓ))) := by
    rw [hXs, ← map_pow, ← pow_mul, mul_comm (t + ℓ) 3]
  have np := newton_transfer_tri P.d m (t + ℓ) T.rr (triT ![s0, s1, s2] (PowerSeries.X ^ ℓ))
    ![x2, x4, x5] (PowerSeries.X ^ (3 * (t + ℓ))) hw hs0 hs1 hs2' hx2 hx4 hx5 T.p pp hpp T.hNp
  have nq := newton_transfer_tri P.d m (t + ℓ) T.rr (triT ![s0, s1, s2] (PowerSeries.X ^ ℓ))
    ![x2, x4, x5] (PowerSeries.X ^ (3 * (t + ℓ))) hw hs0 hs1 hs2' hx2 hx4 hx5 T.q qq hqq T.hNq
  have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have hZ4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have hZ5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hX2 : ofPS (PowerSeries.X ^ (2 * (t + ℓ))) =
      (HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F)) ^ 2 := by
    rw [hXs, ← map_pow, ← pow_mul, mul_comm (t + ℓ) 2]
  have hX2t : ofPS (PowerSeries.X ^ (2 * t)) = (HahnSeries.single (t : ℤ) (1 : F)) ^ 2 := by
    rw [hXt, ← map_pow, ← pow_mul, mul_comm t 2]
  have hκ : ofPS (PowerSeries.X ^ a) *
      (HahnSeries.single (2 * m - 3 * ((t + ℓ : ℕ) : ℤ)) (1 : F) : LaurentSeries F) =
        ofPS (PowerSeries.X ^ b) := by
    have e : (a : ℤ) + (2 * m - 3 * ((t + ℓ : ℕ) : ℤ)) = (b : ℤ) := by omega
    rw [HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_X_pow,
      HahnSeries.single_mul_single, mul_one, e]
  have hsum_p := T.hp_sum
  have hsum_q := T.hq_sum
  have hI := T.hinertia
  have hU := T.hU
  rw [Fin.sum_univ_four] at hsum_p hsum_q hI
  rw [Fin.sum_univ_six] at hU
  refine ⟨
    { pp := pp, qq := qq, τ := ![s0, s1, s2], ex := ![x2, x4, x5], U := T.U, ht := ht,
      hp_sum := ofPS_injective (by
        simp only [map_add, map_zero]; rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3]; exact hsum_p),
      hq_sum := ofPS_injective (by
        simp only [map_add, map_zero]; rw [← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hsum_q),
      hinertia := ofPS_injective (by
        simp only [map_add, map_mul, map_one]
        rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3, ← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hI),
      hτ0 := ofPS_injective (by
        show ofPS (s0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0))) = _
        rw [hX2]
        simp only [map_mul, map_pow, map_sub]
        rw [← hpp 0, ← hpp 1, ← hqq 0, ← hqq 1, ← hs0]
        linear_combination (HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F)) ^ 2 * hZ0),
      hτ1 := ofPS_injective (by
        show ofPS (s1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0))) = _
        rw [hX2]
        simp only [map_mul, map_pow, map_sub]
        rw [← hpp 0, ← hpp 2, ← hqq 0, ← hqq 2, ← hs1]
        linear_combination (HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F)) ^ 2 * hZ1),
      hτ2 := ofPS_injective (by
        show ofPS (s2 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1))) = _
        rw [hX2t]
        simp only [map_mul, map_pow, map_sub]
        rw [← hpp 1, ← hpp 2, ← hqq 1, ← hqq 2, ← hs2]
        linear_combination (HahnSeries.single (t : ℤ) (1 : F)) ^ 2 * hZ3),
      hτ_unit := by
        intro i
        fin_cases i
        · exact hs0u
        · exact hs1u
        · exact hs2u,
      hex0 := ofPS_injective (by
        show ofPS (x2 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0))) = ofPS 1
        simp only [map_mul, map_pow, map_sub, map_one]
        rw [← hpp 0, ← hpp 3, ← hqq 0, ← hqq 3, ← hx2]; exact hZ2),
      hex1 := ofPS_injective (by
        show ofPS (x4 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1))) = ofPS 1
        simp only [map_mul, map_pow, map_sub, map_one]
        rw [← hpp 1, ← hpp 3, ← hqq 1, ← hqq 3, ← hx4]; exact hZ4),
      hex2 := ofPS_injective (by
        show ofPS (x5 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2))) = ofPS 1
        simp only [map_mul, map_pow, map_sub, map_one]
        rw [← hpp 2, ← hpp 3, ← hqq 2, ← hqq 3, ← hx5]; exact hZ5),
      hU := ofPS_injective (by
        show ofPS (s0 + s1 + PowerSeries.X ^ ℓ * s2) = ofPS (PowerSeries.X ^ (t + ℓ) *
          (PowerSeries.C (algebraMap C F T.U) - (x2 + x4 + x5)))
        rw [map_add, map_add, ← hs0, ← hs1, ← hs2', map_mul, map_sub, map_add, map_add,
          HahnSeries.ofPowerSeries_C, ← hx2, ← hx4, ← hx5, ← hXs]
        linear_combination (HahnSeries.single ((t + ℓ : ℕ) : ℤ) (1 : F)) * hU),
      hNp := fun i => ofPS_injective (by
        rw [map_mul, np i, ← mul_assoc, hκ, ← map_mul]),
      hNq := fun i => ofPS_injective (by
        rw [map_mul, nq i, ← mul_assoc, hκ, ← map_mul]) },
    fun i => (hpp i).symm, fun i => (hqq i).symm⟩

/-- **Section 4.12 for the raw inertial model, `δ < 0`, fixed labelling**: isolated nontrue
triangle `{0,1,2}` (three reciprocals of common order `-t`, distinct limiting plus coordinates),
`2m < 3t`. Yields `TriangleLeading P` (its force-kernel alternative). -/
theorem triangleLeading_of_neg {t : ℕ} (ht : 0 < t)
    (hr0 : (T.rr 0).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h1 : T.Pc 1 - T.Pc 0 ≠ 0) (h2 : T.Pc 2 - T.Pc 0 ≠ 0) (hneg : 2 * m < 3 * (t : ℤ)) :
    TriangleLeading P := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = 3 * (t : ℤ) - 2 * m :=
    ⟨(3 * (t : ℤ) - 2 * m).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨K, hp, -⟩ := T.exists_triCore (ℓ := 0) ht hr0 hr1 hr3 hext a 0
    (by push_cast; omega)
  refine K.triangleLeading_of_neg (by omega) ?_ ?_
  · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h1
  · rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h2

/-- **Section 4.13 for the raw inertial model, fixed labelling**: triangle `{0,1,2}` with `{0,1}`
a true coincidence; reciprocals of `{0,1}`, `{0,2}` of order `-(t+ℓ)`, of `{1,2}` of order `-t`,
`ℓ > 0`. Then `2m = 3(t+ℓ) + 2ℓ + j` with `j > 0` (order count and the critical case), and the
leading data of `0 < j < ℓ` (`TrueTriangleLeading`) or of `j ≥ ℓ` (`TrueTriangleHigh`). -/
theorem trueTriangle_cases {t ℓ : ℕ} (ht : 0 < t) (hℓ : 0 < ℓ)
    (hr0 : (T.rr 0).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-((t + ℓ : ℕ) : ℤ) : ℤ) : WithTop ℤ))
    (hr3 : (T.rr 3).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 3 → 0 ≤ (T.rr e).orderTop)
    (h2 : T.Pc 2 - T.Pc 0 ≠ 0) (h01 : T.Pc 1 - T.Pc 0 = 0)
    (hvar : P.d (T.Pc 2 - T.Pc 0) ≠ 0) :
    ∃ j : ℕ, 2 * m = 3 * ((t + ℓ : ℕ) : ℤ) + 2 * (ℓ : ℤ) + j ∧ 0 < j ∧
      ((j < ℓ ∧ TrueTriangleLeading P) ∨
        (ℓ ≤ j ∧ TrueTriangleHigh P (if j = ℓ then 1 else 0))) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (3 * ((t + ℓ : ℕ) : ℤ) - 2 * m).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (2 * m - 3 * ((t + ℓ : ℕ) : ℤ)).toNat := ⟨_, rfl⟩
  obtain ⟨K, hp, -⟩ := T.exists_triCore ht hr0 hr1 hr3 hext a b (by omega)
  have hh : ev (K.pp 2 - K.pp 0) ≠ 0 := by
    rw [map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact h2
  have hz : ev (K.pp 1 - K.pp 0) = 0 := by
    rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h01
  have hv : P.d (ev (K.pp 2 - K.pp 0)) ≠ 0 := by
    rw [RingHom.map_sub, T.ev_eq_Pc (hp 2), T.ev_eq_Pc (hp 0)]; exact hvar
  have ho := K.true_order hℓ hh hz
  have ha0 : a = 0 := by omega
  subst ha0
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b = 0 + 2 * ℓ + j := ⟨b - 2 * ℓ, by omega⟩
  subst hj
  rcases Nat.eq_zero_or_pos j with rfl | hjp
  · exact (K.true_crit_false hℓ hh hz).elim
  refine ⟨j, by omega, hjp, ?_⟩
  rcases Nat.lt_or_ge j ℓ with hlt | hge
  · exact Or.inl ⟨hlt, K.trueTriangleLeading_of_lt hℓ hjp hlt hh hz hv⟩
  · exact Or.inr ⟨hge, K.trueTriangleHigh hℓ hjp hge hh hz hv⟩

end TangentInertialModel

end Core

end DimTwoTangent
end Saari.EqualMass
