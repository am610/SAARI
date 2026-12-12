import Saari.EqualMassDimTwo.TangentSeriesAttachedB

/-!
# Equal-Mass (`no_dim_two`): Section 4.16, exactly one maximal triangle edge (`0 sorry`)

`saari_equal_mass.tex` Section `sec:d2-tangent-attached`, canonical labelling (triangle `{0,1,2}`, attached edge
`{0,3}`): the attached edge and exactly one triangle edge have the maximal pole order `s = t + l`,
the two other triangle edges the order `t` (`0 < t`, `0 < l`).

Series-level derivation from the divided system `AttachedGenCore`:

* `AttachedGenCore.incident` (maximal triangle edge `{0,1}`): `δ ≥ 0`, `δ ≥ 2 s`, the frame,
  `δ = 2 s` excluded by the critical adjacent identity of Section 4.5 (`adjacent_critical`), and
  for `j = δ - 2 s > 0` the coefficient-level targets `AttachedSelfLow` (`j < l`) or
  `AttachedIncident` (`j ≥ l`);
* `AttachedGenCore.complementary` (maximal triangle edge `{1,2}`): `δ ≥ 2 t`, the frame, and with
  `j = δ - 2 t` the targets `AttachedSelfLow` (`δ < l`), `AttachedComplHigh` (`j > 0`, `δ ≥ l`),
  `AttachedComplLog` (`j = 0`, `δ ≥ l`);
* `TangentInertialModel.attached_inc01`, `attached_inc02` (by exchanging the bodies `1, 2`),
  `attached_comp`: the same for a raw inertial model.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section OneTools

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] [Algebra C F] in
theorem ev_shift_pos' {d : ℕ} (h : 0 < d) (f g : PowerSeries F) : ev (z ^ d * f * g) = 0 := by
  rw [mul_assoc]; exact ev_shift_pos h _

omit [CharZero C] in
theorem dd_zero_of3' (d : Derivation C F F) {f X1 X2 X3 : PowerSeries F} {b1 b2 b3 : ℕ}
    (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3)
    (h : z ^ 0 * psD d (psD d f) = z ^ b1 * X1 + z ^ b2 * X2 + z ^ b3 * X3) :
    d (d (ev f)) = 0 := by
  rw [pow_zero, one_mul] at h
  exact dd_zero_of3 d h1 h2 h3 h

omit [CharZero C] in
/-- Third derivative of the difference of two divided squared lengths `f₁ g₁ - f₂ g₂ = z^l T`. -/
theorem third_diff (d : Derivation C F F)
    {f1 g1 s1 a1 b1 c1 f2 g2 s2 a2 b2 c2 T : PowerSeries F} {b J M l : ℕ}
    (hf1 : psD d (psD d f1) = z ^ b * (-2 * s1 ^ 3) * f1 + z ^ M * a1)
    (hg1 : psD d (psD d g1) = z ^ b * (-2 * s1 ^ 3) * g1 + z ^ J * b1 + z ^ M * c1)
    (hf2 : psD d (psD d f2) = z ^ b * (-2 * s2 ^ 3) * f2 + z ^ M * a2)
    (hg2 : psD d (psD d g2) = z ^ b * (-2 * s2 ^ 3) * g2 + z ^ J * b2 + z ^ M * c2)
    (hT : f1 * g1 - f2 * g2 = z ^ l * T) :
    ∃ R : PowerSeries F, z ^ l * psD d (psD d (psD d T)) =
      z ^ b * ((4 * (-2 * s1 ^ 3) * psD d (f1 * g1) + 2 * psD d (-2 * s1 ^ 3) * (f1 * g1)) -
          (4 * (-2 * s2 ^ 3) * psD d (f2 * g2) + 2 * psD d (-2 * s2 ^ 3) * (f2 * g2))) +
        z ^ J * ((3 * psD d f1 * b1 + f1 * psD d b1) - (3 * psD d f2 * b2 + f2 * psD d b2)) +
        z ^ M * R := by
  obtain ⟨R1, h1⟩ := third_lead d hf1 hg1
  obtain ⟨R2, h2⟩ := third_lead d hf2 hg2
  refine ⟨R1 - R2, ?_⟩
  have h : psD d (psD d (psD d (f1 * g1))) - psD d (psD d (psD d (f2 * g2))) =
      z ^ l * psD d (psD d (psD d T)) := by
    rw [← map_sub, ← map_sub, ← map_sub, hT, psD_X_pow_mul, psD_X_pow_mul, psD_X_pow_mul]
  rw [← h, h1, h2]; ring

omit [CharZero C] in
theorem d_neg_two_mul (d : Derivation C F F) (x : F) : d (-2 * x) = -2 * d x := by
  rw [show (-2 : F) * x = -(x + x) by ring, map_neg, map_add]; ring

omit [CharZero C] in
theorem ev_Sdiff (d : Derivation C F F) (s1 f1 g1 s2 f2 g2 : PowerSeries F) :
    ev ((4 * (-2 * s1 ^ 3) * psD d (f1 * g1) + 2 * psD d (-2 * s1 ^ 3) * (f1 * g1)) -
        (4 * (-2 * s2 ^ 3) * psD d (f2 * g2) + 2 * psD d (-2 * s2 ^ 3) * (f2 * g2))) =
      (-8 * ev s1 ^ 3 * d (ev f1 * ev g1) - 4 * d (ev s1 ^ 3) * (ev f1 * ev g1)) -
        (-8 * ev s2 ^ 3 * d (ev f2 * ev g2) - 4 * d (ev s2 ^ 3) * (ev f2 * ev g2)) := by
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, constantCoeff_psD,
    d_neg_two_mul]
  ring

omit [CharZero C] in
theorem ev_Jdiff (d : Derivation C F F) (f1 X1 f2 X2 : PowerSeries F) :
    ev ((3 * psD d f1 * (-X1) + f1 * psD d (-X1)) - (3 * psD d f2 * (-X2) + f2 * psD d (-X2))) =
      -(3 * d (ev f1) * ev X1 + ev f1 * d (ev X1)) + (3 * d (ev f2) * ev X2 + ev f2 * d (ev X2)) := by
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, constantCoeff_psD]
  ring

omit [CharZero C] in
theorem ev_Jdiff0 (d : Derivation C F F) (f1 f2 X2 : PowerSeries F) :
    ev ((3 * psD d f1 * 0 + f1 * psD d 0) - (3 * psD d f2 * (-X2) + f2 * psD d (-X2))) =
      3 * d (ev f2) * ev X2 + ev f2 * d (ev X2) := by
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, constantCoeff_psD, map_zero, mul_zero]
  ring

/-- **Coefficient algebra of the incident case** (TeX Section `sec:d2-tangent-attached`). -/
theorem incident_algebra (P : FlowCoeff C F) {p q w A Cc Z σ1 σ2 σ3 σ4 x3 TT JJ : F} {j l : ℕ}
    (h1 : σ1 ^ 2 * (p * A) = 1) (h2 : σ2 ^ 2 * (q * Cc) = 1)
    (h3 : σ3 ^ 2 * ((q - p) * Cc) = 1) (h4 : σ4 ^ 2 * (w * Z) = 1) (hsum : σ1 + σ4 = 0)
    (hdx : P.d x3 = 0) (hdw : P.d w = 0) (hxw : x3 * w = 1) (hpq : p + q = -4 * x3)
    (hddp : P.d (P.d p) = 0) (hvar : P.d (p / q) ≠ 0)
    (hA : P.d (P.d A) = if j = 0 then -(σ4 ^ 3 * w) else 0)
    (hZ : P.d (P.d Z) = if j = 0 then -(σ1 ^ 3 * p) else 0)
    (hC : 0 < j → P.d (P.d Cc) = 0)
    (hJ : JJ = -(3 * P.d p * (σ4 ^ 3 * w) + p * P.d (σ4 ^ 3 * w)) +
      (3 * P.d w * (σ1 ^ 3 * p) + w * P.d (σ1 ^ 3 * p)))
    (hT : TT = -(σ2 + σ3) * (σ4 - σ1) * (p * A) * (w * Z))
    (hlow : j < l → JJ = 0)
    (hhigh : l ≤ j → P.d (P.d (P.d TT)) = if l = j then JJ else 0) :
    AttachedSelfLow P ∨ AttachedIncident P := by
  have := P.charZero
  have hσ1 : σ1 ≠ 0 := by rintro rfl; simp at h1
  have hp0 : p ≠ 0 := by rintro rfl; simp at h1
  have hA0 : A ≠ 0 := by rintro rfl; simp at h1
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one hxw
  have hx0 : x3 ≠ 0 := left_ne_zero_of_mul_eq_one hxw
  have e4 : σ4 = -σ1 := by linear_combination hsum
  subst e4
  have hBB : w * Z = p * A := by
    have h : σ1 ^ 2 * (w * Z - p * A) = 0 := by linear_combination h4 - h1
    have := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hσ1)
    linear_combination this
  by_cases hj : j = 0
  · exfalso
    rw [ite_eq_left hj] at hA hZ
    have hβA : σ1⁻¹ ^ 2 / p = A := by
      symm
      rw [eq_div_iff hp0, inv_pow]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h1)
    have hβZ : σ1⁻¹ ^ 2 / w = Z := by
      symm
      rw [eq_div_iff hw0, inv_pow]
      exact eq_inv_of_mul_eq_one_left (by linear_combination h4)
    refine adjacent_critical P.d 1 one_ne_zero hp0 hw0 (inv_ne_zero hσ1) hddp
      (by rw [hdw, map_zero]) ?_ ?_
    · rw [hβA, hA, map_one, inv_inv]; ring
    · rw [hβZ, hZ, map_one, inv_inv]; ring
  · have hj' : 0 < j := Nat.pos_of_ne_zero hj
    rw [ite_eq_right hj] at hA hZ
    obtain ⟨c₃, hc₃⟩ := P.const _ hdx
    obtain ⟨w₀, hw₀⟩ := P.const _ hdw
    have hc₃0 : c₃ ≠ 0 := by
      rintro rfl; rw [map_zero] at hc₃; exact hx0 hc₃.symm
    have hw00 : w₀ ≠ 0 := by
      rintro rfl; rw [map_zero] at hw₀; exact hw0 hw₀.symm
    have hq : q = algebraMap C F (-4 * c₃) - p := by
      rw [map_mul, map_neg, map_ofNat, hc₃]; linear_combination hpq
    have hdp : P.d p ≠ 0 := by
      refine dp_ne_of_ratio P.d hvar ?_
      rw [hpq, ← hc₃, ← map_ofNat (algebraMap C F) 4, ← map_neg, ← map_mul]
      exact P.d.map_algebraMap _
    have e1 : P.d (w * Z) = w * P.d Z := by
      rw [P.d.leibniz, hdw, smul_zero, add_zero, smul_eq_mul]
    have e2 : P.d (P.d (w * Z)) = 0 := by
      rw [e1, P.d.leibniz, hZ, hdw, smul_zero, smul_zero, add_zero]
    have e3 : P.d (P.d (p * A)) = 2 * (P.d p * P.d A) := by
      simp only [P.d.leibniz, map_add, smul_eq_mul, hA, hddp]; ring
    have hdA : P.d A = 0 := by
      rw [hBB, e3] at e2
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h two_ne_zero
      · exact (mul_eq_zero.mp h).resolve_left hdp
    obtain ⟨c, hc⟩ := P.const _ hdA
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; exact hA0 hc.symm
    have hcube : 2 * p * P.d (σ1 ^ 3) = -3 * σ1 ^ 3 * P.d p := d_cube_of_sq P.d hdA hA0 hσ1 h1
    have k1 : P.d (σ1 ^ 3 * w) = w * P.d (σ1 ^ 3) := by
      rw [P.d.leibniz, hdw, smul_zero, zero_add, smul_eq_mul]
    have k2 : P.d (σ1 ^ 3 * p) = σ1 ^ 3 * P.d p + p * P.d (σ1 ^ 3) := by
      rw [P.d.leibniz, smul_eq_mul, smul_eq_mul]
    have k3 : P.d (A * p) = A * P.d p := by
      rw [P.d.leibniz, hdA, smul_zero, add_zero, smul_eq_mul]
    have n1 : (-σ1) ^ 3 * w = -(σ1 ^ 3 * w) := by ring
    have hJ' : JJ = algebraMap C F (w₀ / c) * σ1⁻¹⁻¹ ^ 3 * P.d (algebraMap C F c * p) := by
      have hr : w / A * σ1 ^ 3 * (A * P.d p) = w * σ1 ^ 3 * P.d p := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hA0]; ring
      rw [hJ, map_div₀, hw₀, hc, inv_inv, k3, hr, n1, map_neg, k1, k2, hdw]
      linear_combination w * hcube
    have hdB : P.d (algebraMap C F c * p) ≠ 0 := by
      rw [hc, k3]; exact mul_ne_zero hA0 hdp
    by_cases hjl : j < l
    · left
      exact ⟨algebraMap C F c * p, σ1⁻¹, w₀ / c, div_ne_zero hw00 hc0, inv_ne_zero hσ1, hdB,
        by rw [← hJ']; exact hlow hjl⟩
    · right
      have hh := hhigh (not_lt.mp hjl)
      have hTT : TT = 2 * σ1 * σ2 * (p * A) ^ 2 + 2 * σ1 * σ3 * (p * A) ^ 2 := by
        rw [hT, hBB]; ring
      refine ⟨p, q, algebraMap C F c * p, σ1⁻¹, Cc, 2 * σ1 * σ2 * (p * A) ^ 2,
        2 * σ1 * σ3 * (p * A) ^ 2, -4 * c₃, c, 4, 4, if l = j then w₀ / c else 0,
        mul_ne_zero (by norm_num) hc₃0, hc0, (by norm_num), (by norm_num), hdp, hddp, hq, rfl, ?_,
        hC hj', ?_, ?_, ?_⟩
      · rw [hc, inv_pow]
        exact inv_eq_of_mul_eq_one_right (by linear_combination h1)
      · rw [map_ofNat, hc]
        linear_combination 4 * σ1 ^ 2 * (p * A) ^ 4 * h2 + 4 * (p * A) ^ 3 * h1
      · rw [map_ofNat, hc]
        linear_combination 4 * σ1 ^ 2 * (p * A) ^ 4 * h3 + 4 * (p * A) ^ 3 * h1
      · rw [← hTT, hh]
        split_ifs with h
        · exact hJ'
        · rw [map_zero, zero_mul, zero_mul]

/-- **Coefficient algebra of the complementary case** (TeX Section `sec:d2-tangent-attached`). -/
theorem compl_algebra (P : FlowCoeff C F) {p q r w A Cc Z σ1 σ2 σ3 σ4 x3 TT SS JJ : F}
    {j l b : ℕ}
    (h1 : σ1 ^ 2 * (p * Cc) = 1) (h2 : σ2 ^ 2 * (q * Cc) = 1)
    (h3 : σ3 ^ 2 * (r * A) = 1) (h4 : σ4 ^ 2 * (w * Z) = 1) (hr : r = q - p)
    (hsum : σ3 + σ4 = 0)
    (hdx : P.d x3 = 0) (hdw : P.d w = 0) (hxw : x3 * w = 1) (hpq : p + q = -4 * x3)
    (hddp : P.d (P.d p) = 0) (hvar : P.d (p / q) ≠ 0)
    (hA : P.d (P.d A) = 0) (hZ : P.d (P.d Z) = 0)
    (hC : P.d (P.d Cc) = if j = 0 then -(σ4 ^ 3 * w) else 0)
    (hS : SS = (-8 * σ3 ^ 3 * P.d (r * A) - 4 * P.d (σ3 ^ 3) * (r * A)) -
      (-8 * σ4 ^ 3 * P.d (w * Z) - 4 * P.d (σ4 ^ 3) * (w * Z)))
    (hJ : JJ = 3 * P.d w * (σ1 ^ 3 * p + σ2 ^ 3 * q) + w * P.d (σ1 ^ 3 * p + σ2 ^ 3 * q))
    (hT : TT = -(σ1 + σ2) * (σ4 - σ3) * (r * A) * (w * Z))
    (hlow : b < l → SS = 0)
    (hhigh : l ≤ b → P.d (P.d (P.d TT)) = (if l = b then SS else 0) + (if j = 0 then JJ else 0)) :
    AttachedSelfLow P ∨ AttachedComplHigh P ∨ AttachedComplLog P := by
  have := P.charZero
  have hσ1 : σ1 ≠ 0 := by rintro rfl; simp at h1
  have hσ2 : σ2 ≠ 0 := by rintro rfl; simp at h2
  have hσ3 : σ3 ≠ 0 := by rintro rfl; simp at h3
  have hA0 : A ≠ 0 := by rintro rfl; simp at h3
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one hxw
  have hx0 : x3 ≠ 0 := left_ne_zero_of_mul_eq_one hxw
  have e4 : σ4 = -σ3 := by linear_combination hsum
  subst e4
  have hBB : w * Z = r * A := by
    have h : σ3 ^ 2 * (w * Z - r * A) = 0 := by linear_combination h4 - h3
    have := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hσ3)
    linear_combination this
  obtain ⟨c₃, hc₃⟩ := P.const _ hdx
  obtain ⟨w₀, hw₀⟩ := P.const _ hdw
  have hc₃0 : c₃ ≠ 0 := by
    rintro rfl; rw [map_zero] at hc₃; exact hx0 hc₃.symm
  have hw00 : w₀ ≠ 0 := by
    rintro rfl; rw [map_zero] at hw₀; exact hw0 hw₀.symm
  have hq : q = algebraMap C F (-4 * c₃) - p := by
    rw [map_mul, map_neg, map_ofNat, hc₃]; linear_combination hpq
  have hdpq : P.d (p + q) = 0 := by
    rw [hpq, ← hc₃, ← map_ofNat (algebraMap C F) 4, ← map_neg, ← map_mul]
    exact P.d.map_algebraMap _
  have hdp : P.d p ≠ 0 := dp_ne_of_ratio P.d hvar hdpq
  have hdr : P.d r = -(P.d p + P.d p) := by
    rw [map_add] at hdpq
    rw [hr, map_sub]; linear_combination hdpq
  have hdr0 : P.d r ≠ 0 := by
    rw [hdr]
    intro h
    have h2' : (2 : F) * P.d p = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2' with h | h
    · exact absurd h two_ne_zero
    · exact hdp h
  have hddr : P.d (P.d r) = 0 := by
    rw [hdr, map_neg, map_add, hddp, add_zero, neg_zero]
  have e1 : P.d (w * Z) = w * P.d Z := by
    rw [P.d.leibniz, hdw, smul_zero, add_zero, smul_eq_mul]
  have e2 : P.d (P.d (w * Z)) = 0 := by
    rw [e1, P.d.leibniz, hZ, hdw, smul_zero, smul_zero, add_zero]
  have e3 : P.d (P.d (r * A)) = 2 * (P.d r * P.d A) := by
    simp only [P.d.leibniz, map_add, smul_eq_mul, hA, hddr]; ring
  have hdA : P.d A = 0 := by
    rw [hBB, e3] at e2
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h two_ne_zero
    · exact (mul_eq_zero.mp h).resolve_left hdr0
  obtain ⟨c, hc⟩ := P.const _ hdA
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact hA0 hc.symm
  have hcube : 2 * r * P.d (σ3 ^ 3) = -3 * σ3 ^ 3 * P.d r := d_cube_of_sq P.d hdA hA0 hσ3 h3
  have k3 : P.d (A * r) = A * P.d r := by
    rw [P.d.leibniz, hdA, smul_zero, add_zero, smul_eq_mul]
  have k3' : P.d (r * A) = A * P.d r := by rw [mul_comm, k3]
  have n1 : (-σ3) ^ 3 = -σ3 ^ 3 := by ring
  have hS' : SS = algebraMap C F (-4) * σ3⁻¹⁻¹ ^ 3 * P.d (algebraMap C F c * (q - p)) := by
    rw [hS, hBB, n1, map_neg, map_neg, map_ofNat, inv_inv, hc, ← hr, k3, k3']
    linear_combination (-4 * A) * hcube
  have hdB : P.d (algebraMap C F c * (q - p)) ≠ 0 := by
    rw [hc, ← hr, k3]; exact mul_ne_zero hA0 hdr0
  have hβ : σ3⁻¹ ^ 2 = algebraMap C F c * (q - p) := by
    rw [hc, ← hr, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have hp₀ : (-4 * c₃ : C) ≠ 0 := mul_ne_zero (by norm_num) hc₃0
  by_cases hbl : b < l
  · left
    exact ⟨algebraMap C F c * (q - p), σ3⁻¹, -4, by norm_num, inv_ne_zero hσ3, hdB,
      by rw [← hS']; exact hlow hbl⟩
  · have hh := hhigh (not_lt.mp hbl)
    have hTT : TT = 2 * σ3 * σ1 * (r * A) ^ 2 + 2 * σ3 * σ2 * (r * A) ^ 2 := by
      rw [hT, hBB]; ring
    by_cases hj : j = 0
    · right; right
      rw [ite_eq_left hj] at hh hC
      have i1 : Cc⁻¹ = σ1 ^ 2 * p := inv_eq_of_mul_eq_one_right (by linear_combination h1)
      have i2 : Cc⁻¹ = σ2 ^ 2 * q := inv_eq_of_mul_eq_one_right (by linear_combination h2)
      have eF : σ1 ^ 3 * p + σ2 ^ 3 * q = Cc⁻¹ * (σ1 + σ2) := by
        linear_combination (-σ1) * i1 + (-σ2) * i2
      have eJ : JJ = algebraMap C F w₀ * P.d (Cc⁻¹ * (σ1⁻¹⁻¹ + σ2⁻¹⁻¹)) := by
        rw [hJ, eF, hdw, hw₀, inv_inv, inv_inv]; ring
      have hrA : r * A = σ3⁻¹ ^ 2 := by rw [hβ, hc, hr]; ring
      have eT : TT = algebraMap C F 2 * (σ3⁻¹ ^ 3 * (σ1⁻¹⁻¹ + σ2⁻¹⁻¹)) := by
        rw [hTT, hrA, map_ofNat, inv_inv, inv_inv]
        linear_combination (2 * (σ1 + σ2) * σ3⁻¹ ^ 3) * (mul_inv_cancel₀ hσ3)
      refine ⟨p, q, algebraMap C F c * (q - p), σ3⁻¹, Cc, σ1⁻¹, σ2⁻¹, -4 * c₃, c, w₀, 2, w₀,
        if l = b then -4 else 0, hp₀, hc0, hw00, two_ne_zero, hdp, hddp, hq, rfl, hβ, ?_, ?_, ?_,
        inv_ne_zero hσ1, inv_ne_zero hσ2, ?_⟩
      · rw [hC, hw₀, inv_inv]; ring
      · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right (by linear_combination h1)
      · rw [inv_pow]; exact inv_eq_of_mul_eq_one_right (by linear_combination h2)
      · rw [← eT, hh, ← eJ, add_comm]
        congr 1
        split_ifs with h
        · exact hS'
        · rw [map_zero, zero_mul, zero_mul]
    · right; left
      rw [ite_eq_right hj] at hh hC
      rw [add_zero] at hh
      refine ⟨p, q, algebraMap C F c * (q - p), σ3⁻¹, Cc, 2 * σ3 * σ1 * (r * A) ^ 2,
        2 * σ3 * σ2 * (r * A) ^ 2, -4 * c₃, c, 4, 4, if l = b then -4 else 0, hp₀, hc0,
        (by norm_num), (by norm_num), hdp, hddp, hq, rfl, hβ, hC, ?_, ?_, ?_⟩
      · rw [map_ofNat, hc, ← hr]
        linear_combination 4 * σ3 ^ 2 * (r * A) ^ 4 * h1 + 4 * (r * A) ^ 3 * h3
      · rw [map_ofNat, hc, ← hr]
        linear_combination 4 * σ3 ^ 2 * (r * A) ^ 4 * h2 + 4 * (r * A) ^ 3 * h3
      · rw [← hTT, hh]
        split_ifs with h
        · exact hS'
        · rw [map_zero, zero_mul, zero_mul]

end OneTools

section OneCore

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **TeX Section `sec:d2-tangent-attached`, divided system**: the attached edge `{0,3}` and the incident triangle edge
`{0,1}` have the maximal order `t + l`, the edges `{0,2}`, `{1,2}` the order `t`. -/
theorem AttachedGenCore.incident {P : FlowCoeff C F} {t l a b : ℕ}
    (K : AttachedGenCore P (t + l) (t + l) t t (t + l) 0 l l 0 a b) (ht : 0 < t) (hl : 0 < l)
    (hvar : P.d ((ev (K.pp 1) - ev (K.pp 0)) / (ev (K.pp 2) - ev (K.pp 0))) ≠ 0) :
    AttachedSelfLow P ∨ AttachedIncident P := by
  obtain ⟨e01, i01⟩ := div_small K.h01 K.hp1 K.hu01
  obtain ⟨e02, i02⟩ := div_small K.h02 K.hp2 K.hu02
  obtain ⟨e12, i12⟩ := div_small K.h12 K.hp12 K.hu12
  obtain ⟨e03, i03⟩ :=
    div_small (by rw [mul_comm (K.qq 3 - K.qq 0)]; exact K.h03) K.hw K.hu03
  generalize (K.s01 ^ 2 * (K.pp 1 - K.pp 0))⁻¹ = G01 at e01 i01
  generalize (K.s02 ^ 2 * (K.pp 2 - K.pp 0))⁻¹ = G02 at e02 i02
  generalize (K.s12 ^ 2 * (K.pp 2 - K.pp 1))⁻¹ = G12 at e12 i12
  generalize (K.s03 ^ 2 * (K.qq 3 - K.qq 0))⁻¹ = H03 at e03 i03
  -- `δ ≥ 0`
  have ha : a = 0 := by
    rcases K.hab with h | hb
    · exact h
    · by_contra ha
      have h := congrArg ev K.hNq3
      rw [map_add, ev_shift_pos (Nat.pos_of_ne_zero ha),
        ev_shift_zero (by omega : b + 3 * 0 = 0),
        ev_shift_pos (by omega : 0 < b + 3 * (t + l)), add_zero] at h
      simp only [map_mul, map_pow, map_sub] at h
      have hw := K.hw
      rw [map_sub] at hw
      refine mul_ne_zero (pow_ne_zero 3 K.hu03) hw ?_
      linear_combination h
  subst ha
  have hD1 : psD P.d (psD P.d (K.qq 1)) - psD P.d (psD P.d (K.qq 0)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d G01) := by
    rw [← map_sub, ← map_sub, e01, psD_X_pow_mul, psD_X_pow_mul]
  have hD2 : psD P.d (psD P.d (K.qq 2)) - psD P.d (psD P.d (K.qq 0)) =
      z ^ (2 * t) * psD P.d (psD P.d G02) := by
    rw [← map_sub, ← map_sub, e02, psD_X_pow_mul, psD_X_pow_mul]
  have hD3 : psD P.d (psD P.d (K.pp 3)) - psD P.d (psD P.d (K.pp 0)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d H03) := by
    rw [← map_sub, ← map_sub, e03, psD_X_pow_mul, psD_X_pow_mul]
  have E01 : z ^ (2 * (t + l)) * psD P.d (psD P.d G01) =
      z ^ (b + 2 * (t + l)) * (-2 * K.s01 ^ 3 * G01) +
        z ^ (b + 3 * l + 2 * t) * (K.s12 ^ 3 * G12 - K.s02 ^ 3 * G02) +
        z ^ (b + 3 * (t + l)) * (K.x13 ^ 3 * (K.qq 3 - K.qq 1)) -
        z ^ b * (K.s03 ^ 3 * (K.qq 3 - K.qq 0)) := by
    linear_combination K.hNq1 - K.hNq0 - hD1 + (-2 * z ^ b * K.s01 ^ 3) * e01 +
      (z ^ (b + 3 * l) * K.s12 ^ 3) * e12 - (z ^ (b + 3 * l) * K.s02 ^ 3) * e02
  -- `δ ≥ 2 s`
  have hb : 2 * (t + l) ≤ b := by
    by_contra hlt
    have h := congrArg (PowerSeries.coeff b) E01
    rw [map_sub, map_add, map_add, coeff_shift_lt (by omega : b < 2 * (t + l)),
      coeff_shift_lt (by omega : b < b + 2 * (t + l)),
      coeff_shift_lt (by omega : b < b + 3 * l + 2 * t),
      coeff_shift_lt (by omega : b < b + 3 * (t + l)), coeff_shift_eq rfl] at h
    simp only [map_mul, map_pow] at h
    refine mul_ne_zero (pow_ne_zero 3 K.hu03) K.hw ?_
    linear_combination h
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 * (t + l) := ⟨b - 2 * (t + l), by omega⟩
  -- the four second-order equations of the two maximal edges
  obtain ⟨c1, hc1⟩ := shift_dvd2 (by omega : j + 1 ≤ j + 3 * l + 2 * t)
    (by omega : j + 1 ≤ j + 3 * (t + l))
    (K.s12 ^ 3 * G12 - K.s02 ^ 3 * G02) (K.x13 ^ 3 * (K.qq 3 - K.qq 1))
  have hg1 : psD P.d (psD P.d G01) =
      z ^ (j + 2 * (t + l)) * (-2 * K.s01 ^ 3) * G01 +
        z ^ j * (-(K.s03 ^ 3 * (K.qq 3 - K.qq 0))) + z ^ (j + 1) * c1 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * (t + l)) PowerSeries.X_ne_zero)
    linear_combination E01 + z ^ (2 * (t + l)) * hc1
  obtain ⟨a1, ha1⟩ := shift_dvd3 (by omega : j + 1 ≤ j + 2 * (t + l) + 3 * l)
    (by omega : j + 1 ≤ j + 2 * (t + l) + 3 * (t + l))
    (by omega : j + 1 ≤ j + 2 * (t + l) + 2 * (t + l))
    (K.s12 ^ 3 * (K.pp 2 - K.pp 1) - K.s02 ^ 3 * (K.pp 2 - K.pp 0))
    (K.x13 ^ 3 * (K.pp 3 - K.pp 1)) (-(K.s03 ^ 3 * H03))
  have hf1 : psD P.d (psD P.d (K.pp 1 - K.pp 0)) =
      z ^ (j + 2 * (t + l)) * (-2 * K.s01 ^ 3) * (K.pp 1 - K.pp 0) + z ^ (j + 1) * a1 := by
    rw [map_sub, map_sub]
    linear_combination K.hNp1 - K.hNp0 + ha1 - (z ^ (j + 2 * (t + l)) * K.s03 ^ 3) * e03
  obtain ⟨a2, ha2⟩ := shift_dvd3 (by omega : j + 1 ≤ j + 2 * (t + l) + 3 * (t + l))
    (by omega : j + 1 ≤ j + 2 * (t + l) + 2 * (t + l))
    (by omega : j + 1 ≤ j + 2 * (t + l) + 3 * l + 2 * t)
    (K.x13 ^ 3 * (K.qq 1 - K.qq 3) + K.x23 ^ 3 * (K.qq 2 - K.qq 3))
    (-(K.s01 ^ 3 * G01)) (-(K.s02 ^ 3 * G02))
  have hf2 : psD P.d (psD P.d (K.qq 3 - K.qq 0)) =
      z ^ (j + 2 * (t + l)) * (-2 * K.s03 ^ 3) * (K.qq 3 - K.qq 0) + z ^ (j + 1) * a2 := by
    rw [map_sub, map_sub]
    linear_combination K.hNq3 - K.hNq0 + ha2 - (z ^ (j + 2 * (t + l)) * K.s01 ^ 3) * e01 -
      (z ^ (j + 2 * (t + l) + 3 * l) * K.s02 ^ 3) * e02
  have EZ : z ^ (2 * (t + l)) * psD P.d (psD P.d H03) =
      z ^ (j + 2 * (t + l) + 2 * (t + l)) * (-2 * K.s03 ^ 3 * H03) +
        z ^ (j + 2 * (t + l) + 3 * (t + l)) *
          (K.x13 ^ 3 * (K.pp 1 - K.pp 3) + K.x23 ^ 3 * (K.pp 2 - K.pp 3)) -
        z ^ (j + 2 * (t + l)) * (K.s01 ^ 3 * (K.pp 1 - K.pp 0)) -
        z ^ (j + 2 * (t + l) + 3 * l) * (K.s02 ^ 3 * (K.pp 2 - K.pp 0)) := by
    linear_combination K.hNp3 - K.hNp0 - hD3 + (-2 * z ^ (j + 2 * (t + l)) * K.s03 ^ 3) * e03
  obtain ⟨c2, hc2⟩ := shift_dvd2 (by omega : j + 1 ≤ j + 3 * (t + l))
    (by omega : j + 1 ≤ j + 3 * l)
    (K.x13 ^ 3 * (K.pp 1 - K.pp 3) + K.x23 ^ 3 * (K.pp 2 - K.pp 3))
    (-(K.s02 ^ 3 * (K.pp 2 - K.pp 0)))
  have hg2 : psD P.d (psD P.d H03) =
      z ^ (j + 2 * (t + l)) * (-2 * K.s03 ^ 3) * H03 +
        z ^ j * (-(K.s01 ^ 3 * (K.pp 1 - K.pp 0))) + z ^ (j + 1) * c2 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * (t + l)) PowerSeries.X_ne_zero)
    linear_combination EZ + z ^ (2 * (t + l)) * hc2
  -- the product difference
  have hS1 : (K.pp 1 - K.pp 0) * G01 * K.s01 ^ 2 = 1 := by linear_combination i01
  have hS2 : (K.qq 3 - K.qq 0) * H03 * K.s03 ^ 2 = 1 := by linear_combination i03
  obtain ⟨V, hVdef⟩ : ∃ V : PowerSeries F, V = -(K.s02 + K.s12) +
      z ^ t * (PowerSeries.C (algebraMap C F K.U) - (K.x13 + K.x23)) := ⟨_, rfl⟩
  have hV : K.s01 + K.s03 = z ^ l * V := by
    rw [hVdef]; linear_combination K.hU
  have hVev : ev V = -(ev K.s02 + ev K.s12) := by
    rw [hVdef, map_add, ev_shift_pos ht, add_zero, map_neg, map_add]
  have hT := pair_diff_att hS1 hS2 hV
  obtain ⟨R, h3⟩ := third_diff P.d hf1 hg1 hf2 hg2 hT
  -- coefficient identities
  have hjb : 0 < j + 2 * (t + l) := by omega
  have hA : P.d (P.d (ev G01)) =
      if j = 0 then -(ev K.s03 ^ 3 * (ev (K.qq 3) - ev (K.qq 0))) else 0 := by
    have h := congrArg ev hg1
    rw [constantCoeff_psD, constantCoeff_psD, map_add, map_add, ev_shift_pos' hjb,
      ev_shift_pos (Nat.succ_pos j), add_zero, zero_add] at h
    rw [h]
    split_ifs with hj
    · rw [ev_shift_zero hj]; simp only [map_neg, map_mul, map_pow, map_sub]
    · rw [ev_shift_pos (Nat.pos_of_ne_zero hj)]
  have hZ : P.d (P.d (ev H03)) =
      if j = 0 then -(ev K.s01 ^ 3 * (ev (K.pp 1) - ev (K.pp 0))) else 0 := by
    have h := congrArg ev hg2
    rw [constantCoeff_psD, constantCoeff_psD, map_add, map_add, ev_shift_pos' hjb,
      ev_shift_pos (Nat.succ_pos j), add_zero, zero_add] at h
    rw [h]
    split_ifs with hj
    · rw [ev_shift_zero hj]; simp only [map_neg, map_mul, map_pow, map_sub]
    · rw [ev_shift_pos (Nat.pos_of_ne_zero hj)]
  have hC : 0 < j → P.d (P.d (ev G02)) = 0 := by
    intro hj
    have E : z ^ (2 * t) * psD P.d (psD P.d G02) =
        z ^ (j + 2 * (t + l) + 3 * l) * (K.s02 ^ 3 * (K.qq 0 - K.qq 2)) +
          z ^ (j + 2 * (t + l) + 3 * l) * (K.s12 ^ 3 * (K.qq 1 - K.qq 2)) +
          z ^ (j + 2 * (t + l) + 3 * (t + l)) * (K.x23 ^ 3 * (K.qq 3 - K.qq 2)) -
          z ^ (j + 2 * (t + l)) * (K.s01 ^ 3 * (K.qq 1 - K.qq 0)) -
          z ^ (j + 2 * (t + l) + 3 * l) * (K.s02 ^ 3 * (K.qq 2 - K.qq 0)) -
          z ^ (j + 2 * (t + l)) * (K.s03 ^ 3 * (K.qq 3 - K.qq 0)) := by
      linear_combination K.hNq2 - K.hNq0 - hD2
    have h := congrArg (PowerSeries.coeff (2 * t)) E
    simp only [map_sub, map_add,
      coeff_shift_lt (by omega : 2 * t < j + 2 * (t + l) + 3 * l),
      coeff_shift_lt (by omega : 2 * t < j + 2 * (t + l) + 3 * (t + l)),
      coeff_shift_lt (by omega : 2 * t < j + 2 * (t + l)), add_zero, sub_zero] at h
    rw [coeff_shift_eq rfl, constantCoeff_psD, constantCoeff_psD] at h
    exact h
  have hcl : G02 = G12 + z ^ (2 * l) * G01 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) PowerSeries.X_ne_zero)
    linear_combination e12 + e01 - e02
  have hG12 : ev G12 = ev G02 := by
    rw [hcl, map_add, ev_shift_pos (by omega : 0 < 2 * l), add_zero]
  have h1 : ev K.s01 ^ 2 * ((ev (K.pp 1) - ev (K.pp 0)) * ev G01) = 1 := by
    have h := congrArg ev i01
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have h2 : ev K.s02 ^ 2 * ((ev (K.pp 2) - ev (K.pp 0)) * ev G02) = 1 := by
    have h := congrArg ev i02
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have h3' : ev K.s12 ^ 2 *
      (((ev (K.pp 2) - ev (K.pp 0)) - (ev (K.pp 1) - ev (K.pp 0))) * ev G02) = 1 := by
    have h := congrArg ev i12
    simp only [map_mul, map_pow, map_one, map_sub] at h
    rw [hG12] at h
    linear_combination h
  have h4 : ev K.s03 ^ 2 * ((ev (K.qq 3) - ev (K.qq 0)) * ev H03) = 1 := by
    have h := congrArg ev i03
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have hsum : ev K.s01 + ev K.s03 = 0 := by
    have h := congrArg ev hV
    rw [ev_shift_pos hl, map_add] at h
    exact h
  -- the frame
  have p0 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNp0
  have p1 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNp1
  have p3 := dd_zero_of P.d rfl (by omega) (by omega) K.hNp3
  have q0 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNq0
  have q3 := dd_zero_of P.d rfl (by omega) (by omega) K.hNq3
  have f1 : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    have h := congrArg ev e01
    rw [ev_shift_pos (by omega : 0 < 2 * (t + l)), map_sub] at h
    exact h
  have f2 : ev (K.qq 2) - ev (K.qq 0) = 0 := by
    have h := congrArg ev e02
    rw [ev_shift_pos (by omega : 0 < 2 * t), map_sub] at h
    exact h
  have f3 : ev (K.pp 3) - ev (K.pp 0) = 0 := by
    have h := congrArg ev e03
    rw [ev_shift_pos (by omega : 0 < 2 * (t + l)), map_sub] at h
    exact h
  have hx := congrArg ev K.hp_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_zero, map_one] at hx hI
  have hw := K.hw
  rw [map_sub] at hw
  obtain ⟨hdx, hdw, hxw, hpq⟩ := frame_of P hx hI f1 f2 f3 hw p3 q3 q0
  have hddp : P.d (P.d (ev (K.pp 1) - ev (K.pp 0))) = 0 := by
    rw [map_sub, map_sub, p1, p0, sub_zero]
  refine incident_algebra P (j := j) (l := l) h1 h2 h3' h4 hsum hdx hdw hxw hpq hddp hvar hA hZ
    hC rfl rfl ?_ ?_
  · intro hjl
    have h := final_coeff P.d h3 hjl.le (by omega) le_rfl
    rw [ite_eq_right (by omega : ¬ j = l), ite_eq_right (by omega : ¬ j = j + 2 * (t + l)),
      ite_eq_left (rfl : j = j), zero_add, ev_Jdiff] at h
    simp only [map_mul, map_pow, map_sub] at h ⊢
    exact h.symm
  · intro hlj
    obtain ⟨R', hR'⟩ := shift_dvd (by omega : l + 1 ≤ j + 1) R
    rw [hR'] at h3
    have h := final_coeff P.d h3 le_rfl (by omega) hlj
    rw [ite_eq_left (rfl : l = l), ite_eq_right (by omega : ¬ l = j + 2 * (t + l)), zero_add,
      ev_Jdiff] at h
    simp only [map_mul, map_pow, map_sub, hVev] at h ⊢
    exact h

/-- **TeX Section `sec:d2-tangent-attached`, divided system**: the attached edge `{0,3}` and the complementary triangle
edge `{1,2}` have the maximal order `t + l`, the edges `{0,1}`, `{0,2}` the order `t`. -/
theorem AttachedGenCore.complementary {P : FlowCoeff C F} {t l a b : ℕ}
    (K : AttachedGenCore P (t + l) t t (t + l) (t + l) l l 0 0 a b) (ht : 0 < t) (hl : 0 < l)
    (hvar : P.d ((ev (K.pp 1) - ev (K.pp 0)) / (ev (K.pp 2) - ev (K.pp 0))) ≠ 0) :
    AttachedSelfLow P ∨ AttachedComplHigh P ∨ AttachedComplLog P := by
  obtain ⟨e01, i01⟩ := div_small K.h01 K.hp1 K.hu01
  obtain ⟨e02, i02⟩ := div_small K.h02 K.hp2 K.hu02
  obtain ⟨e12, i12⟩ := div_small K.h12 K.hp12 K.hu12
  obtain ⟨e03, i03⟩ :=
    div_small (by rw [mul_comm (K.qq 3 - K.qq 0)]; exact K.h03) K.hw K.hu03
  generalize (K.s01 ^ 2 * (K.pp 1 - K.pp 0))⁻¹ = G01 at e01 i01
  generalize (K.s02 ^ 2 * (K.pp 2 - K.pp 0))⁻¹ = G02 at e02 i02
  generalize (K.s12 ^ 2 * (K.pp 2 - K.pp 1))⁻¹ = G12 at e12 i12
  generalize (K.s03 ^ 2 * (K.qq 3 - K.qq 0))⁻¹ = H03 at e03 i03
  -- `δ ≥ 0`
  have ha : a = 0 := by
    rcases K.hab with h | hb
    · exact h
    · by_contra ha
      have h := congrArg ev K.hNq3
      rw [map_add, ev_shift_pos (Nat.pos_of_ne_zero ha),
        ev_shift_zero (by omega : b + 3 * 0 = 0),
        ev_shift_pos (by omega : 0 < b + 3 * (t + l)), add_zero] at h
      simp only [map_mul, map_pow, map_sub] at h
      have hw := K.hw
      rw [map_sub] at hw
      refine mul_ne_zero (pow_ne_zero 3 K.hu03) hw ?_
      linear_combination h
  subst ha
  have hD1 : psD P.d (psD P.d (K.qq 1)) - psD P.d (psD P.d (K.qq 0)) =
      z ^ (2 * t) * psD P.d (psD P.d G01) := by
    rw [← map_sub, ← map_sub, e01, psD_X_pow_mul, psD_X_pow_mul]
  have hD12 : psD P.d (psD P.d (K.qq 2)) - psD P.d (psD P.d (K.qq 1)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d G12) := by
    rw [← map_sub, ← map_sub, e12, psD_X_pow_mul, psD_X_pow_mul]
  have hD3 : psD P.d (psD P.d (K.pp 3)) - psD P.d (psD P.d (K.pp 0)) =
      z ^ (2 * (t + l)) * psD P.d (psD P.d H03) := by
    rw [← map_sub, ← map_sub, e03, psD_X_pow_mul, psD_X_pow_mul]
  have E01 : z ^ (2 * t) * psD P.d (psD P.d G01) =
      z ^ (b + 3 * l) * (K.s01 ^ 3 * (K.qq 0 - K.qq 1)) +
        z ^ (b + 2 * (t + l)) * (K.s12 ^ 3 * G12) +
        z ^ (b + 3 * (t + l)) * (K.x13 ^ 3 * (K.qq 3 - K.qq 1)) -
        z ^ (b + 3 * l) * (K.s01 ^ 3 * (K.qq 1 - K.qq 0)) -
        z ^ (b + 3 * l) * (K.s02 ^ 3 * (K.qq 2 - K.qq 0)) -
        z ^ b * (K.s03 ^ 3 * (K.qq 3 - K.qq 0)) := by
    linear_combination K.hNq1 - K.hNq0 - hD1 + (z ^ b * K.s12 ^ 3) * e12
  -- `δ ≥ 2 t`
  have hb : 2 * t ≤ b := by
    by_contra hlt
    have h := congrArg (PowerSeries.coeff b) E01
    simp only [map_sub, map_add, coeff_shift_lt (by omega : b < 2 * t),
      coeff_shift_lt (by omega : b < b + 3 * l),
      coeff_shift_lt (by omega : b < b + 2 * (t + l)),
      coeff_shift_lt (by omega : b < b + 3 * (t + l)), add_zero, sub_zero, zero_sub] at h
    rw [coeff_shift_eq rfl] at h
    simp only [map_mul, map_pow] at h
    refine mul_ne_zero (pow_ne_zero 3 K.hu03) K.hw ?_
    linear_combination h
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 * t := ⟨b - 2 * t, by omega⟩
  have hjb : 0 < j + 2 * t := by omega
  have hC : P.d (P.d (ev G01)) =
      if j = 0 then -(ev K.s03 ^ 3 * (ev (K.qq 3) - ev (K.qq 0))) else 0 := by
    have h := congrArg (PowerSeries.coeff (2 * t)) E01
    simp only [map_sub, map_add, coeff_shift_lt (by omega : 2 * t < j + 2 * t + 3 * l),
      coeff_shift_lt (by omega : 2 * t < j + 2 * t + 2 * (t + l)),
      coeff_shift_lt (by omega : 2 * t < j + 2 * t + 3 * (t + l)), add_zero, sub_zero,
      zero_sub] at h
    rw [coeff_shift_eq rfl, constantCoeff_psD, constantCoeff_psD,
      coeff_shift_ite (by omega : 2 * t ≤ j + 2 * t)] at h
    rw [h]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left (by omega : 2 * t = j + 2 * t)]
      simp only [map_mul, map_pow, map_sub]
    · rw [ite_eq_right hj, ite_eq_right (by omega : ¬ 2 * t = j + 2 * t), neg_zero]
  -- the four second-order equations of the two maximal edges
  obtain ⟨a1, ha1⟩ := shift_dvd2 (by omega : j + 2 * t + 1 ≤ j + 2 * t + 3 * l)
    (by omega : j + 2 * t + 1 ≤ j + 2 * t + 3 * (t + l))
    (K.s02 ^ 3 * (K.pp 0 - K.pp 2) - K.s01 ^ 3 * (K.pp 0 - K.pp 1))
    (K.x23 ^ 3 * (K.pp 3 - K.pp 2) - K.x13 ^ 3 * (K.pp 3 - K.pp 1))
  have hf1 : psD P.d (psD P.d (K.pp 2 - K.pp 1)) =
      z ^ (j + 2 * t) * (-2 * K.s12 ^ 3) * (K.pp 2 - K.pp 1) + z ^ (j + 2 * t + 1) * a1 := by
    rw [map_sub, map_sub]
    linear_combination K.hNp2 - K.hNp1 + ha1
  have E12 : z ^ (2 * (t + l)) * psD P.d (psD P.d G12) =
      z ^ (j + 2 * t + 2 * (t + l)) * (-2 * K.s12 ^ 3 * G12) +
        z ^ (j + 2 * t + 3 * l + 2 * t) * (K.s01 ^ 3 * G01 - K.s02 ^ 3 * G02) +
        z ^ (j + 2 * t + 3 * (t + l)) *
          (K.x23 ^ 3 * (K.qq 3 - K.qq 2) - K.x13 ^ 3 * (K.qq 3 - K.qq 1)) := by
    linear_combination K.hNq2 - K.hNq1 - hD12 + (-2 * z ^ (j + 2 * t) * K.s12 ^ 3) * e12 -
      (z ^ (j + 2 * t + 3 * l) * K.s02 ^ 3) * e02 + (z ^ (j + 2 * t + 3 * l) * K.s01 ^ 3) * e01
  obtain ⟨c1, hc1⟩ := shift_dvd2 (by omega : j + 2 * t + 1 ≤ j + 2 * t + l)
    (by omega : j + 2 * t + 1 ≤ j + 2 * t + (t + l))
    (K.s01 ^ 3 * G01 - K.s02 ^ 3 * G02)
    (K.x23 ^ 3 * (K.qq 3 - K.qq 2) - K.x13 ^ 3 * (K.qq 3 - K.qq 1))
  have hg1 : psD P.d (psD P.d G12) =
      z ^ (j + 2 * t) * (-2 * K.s12 ^ 3) * G12 + z ^ (j + l) * 0 +
        z ^ (j + 2 * t + 1) * c1 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * (t + l)) PowerSeries.X_ne_zero)
    linear_combination E12 + z ^ (2 * (t + l)) * hc1
  obtain ⟨a2, ha2⟩ := shift_dvd2 (by omega : j + 2 * t + 1 ≤ j + 2 * t + 3 * (t + l))
    (by omega : j + 2 * t + 1 ≤ j + 2 * t + 3 * l)
    (K.x13 ^ 3 * (K.qq 1 - K.qq 3) + K.x23 ^ 3 * (K.qq 2 - K.qq 3))
    (-(K.s01 ^ 3 * (K.qq 1 - K.qq 0)) - K.s02 ^ 3 * (K.qq 2 - K.qq 0))
  have hf2 : psD P.d (psD P.d (K.qq 3 - K.qq 0)) =
      z ^ (j + 2 * t) * (-2 * K.s03 ^ 3) * (K.qq 3 - K.qq 0) + z ^ (j + 2 * t + 1) * a2 := by
    rw [map_sub, map_sub]
    linear_combination K.hNq3 - K.hNq0 + ha2
  have EZ : z ^ (2 * (t + l)) * psD P.d (psD P.d H03) =
      z ^ (j + 2 * t + 2 * (t + l)) * (-2 * K.s03 ^ 3 * H03) +
        z ^ (j + 2 * t + 3 * (t + l)) *
          (K.x13 ^ 3 * (K.pp 1 - K.pp 3) + K.x23 ^ 3 * (K.pp 2 - K.pp 3)) -
        z ^ (j + 2 * t + 3 * l) *
          (K.s01 ^ 3 * (K.pp 1 - K.pp 0) + K.s02 ^ 3 * (K.pp 2 - K.pp 0)) := by
    linear_combination K.hNp3 - K.hNp0 - hD3 + (-2 * z ^ (j + 2 * t) * K.s03 ^ 3) * e03
  obtain ⟨c2, hc2⟩ := shift_dvd (by omega : j + 2 * t + 1 ≤ j + 2 * t + (t + l))
    (K.x13 ^ 3 * (K.pp 1 - K.pp 3) + K.x23 ^ 3 * (K.pp 2 - K.pp 3))
  have hg2 : psD P.d (psD P.d H03) =
      z ^ (j + 2 * t) * (-2 * K.s03 ^ 3) * H03 +
        z ^ (j + l) * (-(K.s01 ^ 3 * (K.pp 1 - K.pp 0) + K.s02 ^ 3 * (K.pp 2 - K.pp 0))) +
        z ^ (j + 2 * t + 1) * c2 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * (t + l)) PowerSeries.X_ne_zero)
    linear_combination EZ + z ^ (2 * (t + l)) * hc2
  -- the product difference
  have hS1 : (K.pp 2 - K.pp 1) * G12 * K.s12 ^ 2 = 1 := by linear_combination i12
  have hS2 : (K.qq 3 - K.qq 0) * H03 * K.s03 ^ 2 = 1 := by linear_combination i03
  obtain ⟨V, hVdef⟩ : ∃ V : PowerSeries F, V = -(K.s01 + K.s02) +
      z ^ t * (PowerSeries.C (algebraMap C F K.U) - (K.x13 + K.x23)) := ⟨_, rfl⟩
  have hV : K.s12 + K.s03 = z ^ l * V := by
    rw [hVdef]; linear_combination K.hU
  have hVev : ev V = -(ev K.s01 + ev K.s02) := by
    rw [hVdef, map_add, ev_shift_pos ht, add_zero, map_neg, map_add]
  have hT := pair_diff_att hS1 hS2 hV
  obtain ⟨R, h3⟩ := third_diff P.d hf1 hg1 hf2 hg2 hT
  -- coefficient identities
  have hA : P.d (P.d (ev G12)) = 0 := by
    have h := congrArg ev hg1
    rw [constantCoeff_psD, constantCoeff_psD, map_add, map_add, ev_shift_pos' hjb,
      ev_shift_pos (Nat.succ_pos _), mul_zero, map_zero, add_zero, add_zero] at h
    exact h
  have hZ : P.d (P.d (ev H03)) = 0 := by
    have h := congrArg ev hg2
    rw [constantCoeff_psD, constantCoeff_psD, map_add, map_add, ev_shift_pos' hjb,
      ev_shift_pos (Nat.succ_pos _), ev_shift_pos (by omega : 0 < j + l), add_zero,
      add_zero] at h
    exact h
  have hcl : G02 = G01 + z ^ (2 * l) * G12 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * t) PowerSeries.X_ne_zero)
    linear_combination e12 + e01 - e02
  have hG02 : ev G02 = ev G01 := by
    rw [hcl, map_add, ev_shift_pos (by omega : 0 < 2 * l), add_zero]
  have h1 : ev K.s01 ^ 2 * ((ev (K.pp 1) - ev (K.pp 0)) * ev G01) = 1 := by
    have h := congrArg ev i01
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have h2 : ev K.s02 ^ 2 * ((ev (K.pp 2) - ev (K.pp 0)) * ev G01) = 1 := by
    have h := congrArg ev i02
    simp only [map_mul, map_pow, map_one, map_sub] at h
    rw [hG02] at h
    linear_combination h
  have h3' : ev K.s12 ^ 2 * ((ev (K.pp 2) - ev (K.pp 1)) * ev G12) = 1 := by
    have h := congrArg ev i12
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have h4 : ev K.s03 ^ 2 * ((ev (K.qq 3) - ev (K.qq 0)) * ev H03) = 1 := by
    have h := congrArg ev i03
    simp only [map_mul, map_pow, map_one, map_sub] at h
    linear_combination h
  have hsum : ev K.s12 + ev K.s03 = 0 := by
    have h := congrArg ev hV
    rw [ev_shift_pos hl, map_add] at h
    exact h
  -- the frame
  have p0 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNp0
  have p1 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNp1
  have p3 := dd_zero_of P.d rfl (by omega) (by omega) K.hNp3
  have q0 := dd_zero_of3' P.d (by omega) (by omega) (by omega) K.hNq0
  have q3 := dd_zero_of P.d rfl (by omega) (by omega) K.hNq3
  have f1 : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    have h := congrArg ev e01
    rw [ev_shift_pos (by omega : 0 < 2 * t), map_sub] at h
    exact h
  have f2 : ev (K.qq 2) - ev (K.qq 0) = 0 := by
    have h := congrArg ev e02
    rw [ev_shift_pos (by omega : 0 < 2 * t), map_sub] at h
    exact h
  have f3 : ev (K.pp 3) - ev (K.pp 0) = 0 := by
    have h := congrArg ev e03
    rw [ev_shift_pos (by omega : 0 < 2 * (t + l)), map_sub] at h
    exact h
  have hx := congrArg ev K.hp_sum
  have hI := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_zero, map_one] at hx hI
  have hw := K.hw
  rw [map_sub] at hw
  obtain ⟨hdx, hdw, hxw, hpq⟩ := frame_of P hx hI f1 f2 f3 hw p3 q3 q0
  have hddp : P.d (P.d (ev (K.pp 1) - ev (K.pp 0))) = 0 := by
    rw [map_sub, map_sub, p1, p0, sub_zero]
  refine compl_algebra P (j := j) (l := l) (b := j + 2 * t) h1 h2 h3' h4
    (by ring : ev (K.pp 2) - ev (K.pp 1) = (ev (K.pp 2) - ev (K.pp 0)) - (ev (K.pp 1) - ev (K.pp 0)))
    hsum hdx hdw hxw hpq hddp hvar hA hZ hC rfl rfl rfl ?_ ?_
  · intro hbl
    have h := final_coeff P.d h3 hbl.le le_rfl (by omega)
    rw [ite_eq_right (by omega : ¬ j + 2 * t = l), ite_eq_left (rfl : j + 2 * t = j + 2 * t),
      ite_eq_right (by omega : ¬ j + 2 * t = j + l), add_zero, ev_Sdiff] at h
    simp only [map_sub] at h ⊢
    exact h.symm
  · intro hlb
    obtain ⟨R', hR'⟩ := shift_dvd (by omega : l + 1 ≤ j + 2 * t + 1) R
    rw [hR'] at h3
    have h := final_coeff P.d h3 le_rfl hlb (by omega)
    rw [ite_eq_left (rfl : l = l), ev_Sdiff, ev_Jdiff0] at h
    simp only [show (l = j + l) = (j = 0) from propext ⟨fun h => by omega, fun h => by omega⟩]
      at h
    simp only [map_mul, map_pow, map_sub, map_add, hVev] at h ⊢
    exact h

end OneCore

section OneModel

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- **TeX Section `sec:d2-tangent-attached` for the raw model**: attached edge and the incident triangle edge `{0,1}`
maximal. -/
theorem attached_inc01 {s t : ℕ} (ht : 0 < t) (hts : t < s)
    (o0 : T.OrdIs 0 s) (o2 : T.OrdIs 2 s) (o1 : T.OrdIs 1 t) (o3 : T.OrdIs 3 t)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0) :
    AttachedSelfLow P ∨ AttachedIncident P := by
  obtain ⟨l, rfl, hl⟩ : ∃ l, s = t + l ∧ 0 < l := ⟨s - t, by omega, by omega⟩
  have hr4 : 0 ≤ (T.rr 4).orderTop := T.reg_of_ne 4 (by
    show (T.Pc 3 - T.Pc 1) * (T.Mc 3 - T.Mc 1) ≠ 0
    rw [hP3, hM1]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (sub_ne_zero.mpr hw))
  have hr5 : 0 ≤ (T.rr 5).orderTop := T.reg_of_ne 5 (by
    show (T.Pc 3 - T.Pc 2) * (T.Mc 3 - T.Mc 2) ≠ 0
    rw [hP3, hM2]
    exact mul_ne_zero (sub_ne_zero.mpr hp2.symm) (sub_ne_zero.mpr hw))
  obtain ⟨a, b, K, -, hp, -⟩ := T.exists_genCore (N := t + l) (n01 := t + l) (n02 := t)
    (n12 := t) (n03 := t + l) (c01 := 0) (c02 := l) (c12 := l) (c03 := 0) rfl rfl rfl rfl
    o0 o1 o3 o2 hr4 hr5 hp1 hp2 hp12 hw
  refine K.incident ht hl ?_
  rw [T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0), T.ev_eq_Pc (hp 2)]
  exact hvar

/-- **TeX Section `sec:d2-tangent-attached` for the raw model**: attached edge and the complementary triangle edge
`{1,2}` maximal. -/
theorem attached_comp {s t : ℕ} (ht : 0 < t) (hts : t < s)
    (o3 : T.OrdIs 3 s) (o2 : T.OrdIs 2 s) (o0 : T.OrdIs 0 t) (o1 : T.OrdIs 1 t)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0) :
    AttachedSelfLow P ∨ AttachedComplHigh P ∨ AttachedComplLog P := by
  obtain ⟨l, rfl, hl⟩ : ∃ l, s = t + l ∧ 0 < l := ⟨s - t, by omega, by omega⟩
  have hr4 : 0 ≤ (T.rr 4).orderTop := T.reg_of_ne 4 (by
    show (T.Pc 3 - T.Pc 1) * (T.Mc 3 - T.Mc 1) ≠ 0
    rw [hP3, hM1]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (sub_ne_zero.mpr hw))
  have hr5 : 0 ≤ (T.rr 5).orderTop := T.reg_of_ne 5 (by
    show (T.Pc 3 - T.Pc 2) * (T.Mc 3 - T.Mc 2) ≠ 0
    rw [hP3, hM2]
    exact mul_ne_zero (sub_ne_zero.mpr hp2.symm) (sub_ne_zero.mpr hw))
  obtain ⟨a, b, K, -, hp, -⟩ := T.exists_genCore (N := t + l) (n01 := t) (n02 := t)
    (n12 := t + l) (n03 := t + l) (c01 := l) (c02 := l) (c12 := 0) (c03 := 0) rfl rfl rfl rfl
    o0 o1 o3 o2 hr4 hr5 hp1 hp2 hp12 hw
  refine K.complementary ht hl ?_
  rw [T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0), T.ev_eq_Pc (hp 2)]
  exact hvar

/-- **TeX Section `sec:d2-tangent-attached` for the raw model**, maximal triangle edge `{0,2}`: `attached_inc01` after
exchanging the bodies `1` and `2`. -/
theorem attached_inc02 {s t : ℕ} (ht : 0 < t) (hts : t < s)
    (o1 : T.OrdIs 1 s) (o2 : T.OrdIs 2 s) (o0 : T.OrdIs 0 t) (o3 : T.OrdIs 3 t)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0) :
    AttachedSelfLow P ∨ AttachedIncident P := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ = Equiv.swap 1 2 := ⟨_, rfl⟩
  have s0 : σ 0 = 0 := by rw [hσ]; decide
  have s1 : σ 1 = 2 := by rw [hσ]; decide
  have s2 : σ 2 = 1 := by rw [hσ]; decide
  have s3 : σ 3 = 3 := by rw [hσ]; decide
  have E0 : edgeMap σ 0 = 1 := by rw [hσ]; decide
  have E1 : edgeMap σ 1 = 0 := by rw [hσ]; decide
  have E2 : edgeMap σ 2 = 2 := by rw [hσ]; decide
  have E3 : edgeMap σ 3 = 3 := by rw [hσ]; decide
  have hvar' : P.d ((T.Pc 2 - T.Pc 0) / (T.Pc 1 - T.Pc 0)) ≠ 0 := by
    intro h
    apply hvar
    rw [← inv_div, P.d.leibniz_inv, h, smul_zero]
  refine (T.relabel σ).attached_inc01 ht hts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ((T.relabel σ).rr 0).orderTop = _
    rw [relabel_rr, E0]; exact o1
  · show ((T.relabel σ).rr 2).orderTop = _
    rw [relabel_rr, E2]; exact o2
  · show ((T.relabel σ).rr 1).orderTop = _
    rw [relabel_rr, E1]; exact o0
  · show ((T.relabel σ).rr 3).orderTop = _
    rw [relabel_rr, E3]; exact o3
  · rw [relabel_Mc, relabel_Mc, s0, s1]; exact hM2
  · rw [relabel_Mc, relabel_Mc, s0, s2]; exact hM1
  · rw [relabel_Pc, relabel_Pc, s0, s3]; exact hP3
  · rw [relabel_Pc, relabel_Pc, s0, s1]; exact hp2
  · rw [relabel_Pc, relabel_Pc, s0, s2]; exact hp1
  · rw [relabel_Pc, relabel_Pc, s1, s2]; exact hp12.symm
  · rw [relabel_Mc, relabel_Mc, s0, s3]; exact hw
  · rw [relabel_Pc, relabel_Pc, relabel_Pc, s0, s1, s2]; exact hvar'

end TangentInertialModel

end OneModel

end DimTwoTangent
end Saari.EqualMass
