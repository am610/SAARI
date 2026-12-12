import Saari.EqualMassDimTwo.TangentSeriesPathB

/-!
# Equal-Mass (`no_dim_two`): series level of Section 4.14, adjacent maxima and the reduction (`0 sorry`)

`saari_equal_mass.tex` Section `sec:d2-tangent-path` and the assembly of Section 4.14:

* `PathCore.adj_case` (middle edge and the end edge `{0,1}` maximal): `δ ≥ 2s`; `δ = 2s` gives the
  critical disjunct of `AdjacentLeading`; `j = δ - 2s > 0` with `j < ℓ`, `j = ℓ`, `j > ℓ` gives the
  first disjunct of `PathCase`, `PathAdjacentCrit`, the second disjunct of `PathCase`;
* `TangentInertialModel.path_reduction`: the reduction `hred` of the path pattern in the canonical
  labelling, and `TangentInertialModel.path_false`.
-/

set_option linter.unusedSimpArgs false

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

/-- **Middle edge and the end edge `{0,1}` maximal, `{2,3}` of smaller order** (TeX Section `sec:d2-tangent-path`):
`s0 = s1 = t + ℓ`, `s5 = t`, `ℓ > 0`. -/
theorem PathCore.adj_case {P : FlowCoeff C F} {t ℓ δ : ℕ} (hℓ : 0 < ℓ)
    (K : PathCore P (t + ℓ) (t + ℓ) t δ δ (δ + 3 * ℓ))
    (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0)) :
    PathCase P ∨ PathAdjacentCrit P ∨ AdjacentLeading P := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have ht := K.hs5
  obtain ⟨ha1, ha2⟩ := K.ha
  obtain ⟨hc1, hc2⟩ := K.hc
  obtain ⟨hd1, hd2⟩ := K.hdd
  have hp_def : ev (K.qq 1 - K.qq 0) = K.p := rfl
  have hk_def : ev (K.qq 3 - K.qq 2) = K.k := rfl
  have hh_def : ev (K.pp 2 - K.pp 0) = K.h := rfl
  obtain ⟨E0, ru0⟩ := K.rel_u0'
  obtain ⟨E5, ru5⟩ := K.rel_u5'
  obtain ⟨E1, rv1⟩ := K.rel_v1'
  obtain ⟨Ev0, rv0⟩ := K.rel_v0'
  obtain ⟨Ev5, rv5⟩ := K.rel_v5'
  obtain ⟨Eu1, ru1⟩ := K.rel_u1'
  have zl : (0 : F) ^ ℓ = 0 := zero_pow (by omega)
  have zt : (0 : F) ^ t = 0 := zero_pow (by omega)
  obtain ⟨W, hWdef⟩ : ∃ W : PowerSeries F,
      W = z ^ t * (PowerSeries.C (algebraMap C F K.U) - (K.x2 + K.x3 + K.x4)) - K.r5 := ⟨_, rfl⟩
  have hW : K.r0 + K.r1 = z ^ ℓ * W := by
    have hz : (z ^ (t + t + ℓ) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hz
    rw [hWdef]
    linear_combination K.hU
  have h10 : ev K.r1 = -ev K.r0 := by
    have h := congrArg ev hW
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zl, zero_mul] at h
    linear_combination h
  have hevW : ev W = -ev K.r5 := by
    rw [hWdef]
    simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zt, zero_mul, zero_sub]
  have z3tl : (0 : F) ^ (3 * (t + ℓ)) = 0 := zero_pow (by omega)
  have z3l : (0 : F) ^ (3 * ℓ) = 0 := zero_pow (by omega)
  have hr03 : ev K.r0 ^ 3 ≠ 0 := pow_ne_zero 3 K.hr0u
  rw [ha1, psD_X_pow_mul, psD_X_pow_mul] at ru0
  have hδ : 2 * (t + ℓ) ≤ δ := by
    by_contra hlt
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
    have hzδ : (z ^ δ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    rw [hi] at ru0
    have e : z ^ (i + 1) * psD P.d (psD P.d K.a) = (-2 * K.r0 ^ 3) * (z ^ (δ + i + 1) * K.a) +
        -(K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (3 * (t + ℓ)) * E0 := by
      apply mul_left_cancel₀ hzδ
      linear_combination ru0
    have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
    have z2 : (0 : F) ^ (δ + i + 1) = 0 := zero_pow (by omega)
    have h := congrArg ev e
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, PowerSeries.constantCoeff_X, z1, z2,
      z3tl, zero_mul, mul_zero, add_zero, zero_add, hh_def] at h
    exact mul_ne_zero (pow_ne_zero 3 K.hr1u) K.h_ne (by linear_combination h)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hδ
  rw [hd1, psD_X_pow_mul, psD_X_pow_mul] at rv1
  rw [hc1, psD_X_pow_mul, psD_X_pow_mul] at ru5
  have hz2s : (z ^ (2 * (t + ℓ)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hz2t : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have ea : psD P.d (psD P.d K.a) = z ^ (2 * (t + ℓ) + j) * (-2 * K.r0 ^ 3) * K.a +
      z ^ j * (-(K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (3 * (t + ℓ)) * E0) := by
    apply mul_left_cancel₀ hz2s; linear_combination ru0
  have ed : psD P.d (psD P.d K.dd) = z ^ (2 * (t + ℓ) + j) * (-2 * K.r1 ^ 3) * K.dd +
      z ^ j * (z ^ (3 * ℓ) * (K.r5 ^ 3 * (K.qq 3 - K.qq 2)) + -(K.r0 ^ 3 * (K.qq 1 - K.qq 0)) +
        z ^ (3 * (t + ℓ)) * E1) := by
    apply mul_left_cancel₀ hz2s; linear_combination rv1
  have ec : psD P.d (psD P.d K.c) = z ^ (2 * (t + ℓ) + j + 3 * ℓ) * (-2 * K.r5 ^ 3) * K.c +
      z ^ (j + 2 * ℓ) * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (j + 3 * t + 5 * ℓ) * E5 := by
    apply mul_left_cancel₀ hz2t; linear_combination ru5
  have zd : (0 : F) ^ (2 * (t + ℓ) + j) = 0 := zero_pow (by omega)
  have zd3 : (0 : F) ^ (2 * (t + ℓ) + j + 3 * ℓ) = 0 := zero_pow (by omega)
  have zdN : (0 : F) ^ (2 * (t + ℓ) + j + 3 * (t + ℓ)) = 0 := zero_pow (by omega)
  have hp2 : P.d (P.d K.p) = 0 := by
    have h := congrArg ev rv0
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zd3, zdN, zero_mul, add_zero, hp_def] at h
    exact h
  have hk2 : P.d (P.d K.k) = 0 := by
    have h := congrArg ev rv5
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zd3, zdN, zero_mul, add_zero, hk_def] at h
    exact h
  have hh2 : P.d (P.d K.h) = 0 := by
    have h := congrArg ev ru1
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zd3, zdN, zero_mul, add_zero, hh_def] at h
    exact h
  obtain ⟨n0, q0⟩ := ev_div_sq ha2
  obtain ⟨n5, q5⟩ := ev_div_sq hc2
  obtain ⟨n1, q1⟩ := ev_div_sq hd2
  rw [hp_def] at q0
  rw [hk_def] at q5
  rw [hh_def, h10, inv_neg, neg_sq] at q1
  have hβ : (ev K.r0)⁻¹ ≠ 0 := inv_ne_zero n0
  have ha_eq : (ev K.r0)⁻¹ ^ 2 / K.p = ev K.a := by
    rw [q0]; field_simp [K.p_ne]
  have hd_eq : (ev K.r0)⁻¹ ^ 2 / K.h = ev K.dd := by
    rw [q1]; field_simp [K.h_ne]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- critical adjacent comparison
    right; right
    have z1' : (0 : F) ^ (2 * (t + ℓ)) = 0 := zero_pow (by omega)
    have ha'' : P.d (P.d (ev K.a)) = ev K.r0 ^ 3 * K.h := by
      have h := congrArg ev ea
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, hj, pow_zero, one_mul, zero_add, add_zero, z1', z3tl,
        zero_mul, hh_def] at h
      rw [h, h10]; ring
    have hd'' : P.d (P.d (ev K.dd)) = -(ev K.r0 ^ 3 * K.p) := by
      have h := congrArg ev ed
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, hj, pow_zero, one_mul, zero_add, add_zero, z1', z3tl, z3l,
        zero_mul, hp_def] at h
      exact h
    refine ⟨K.p, K.h, (ev K.r0)⁻¹, 0, 0, 0, 0, fun _ => 0, K.p_ne, K.h_ne, hβ, hp2, hh2,
      Or.inl ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · rw [ha_eq, ha'', inv_inv, map_one]; ring
    · rw [hd_eq, hd'', inv_inv, map_one]; ring
  have zj : (0 : F) ^ j = 0 := zero_pow (by omega)
  obtain ⟨hc, b, hc0, hb0, hhc, hkb⟩ := path_frame P K.inertia hh2 hp2 hk2
  have dh : P.d K.h = 0 := by rw [hhc]; exact P.d.map_algebraMap _
  have dkp : P.d (K.k - K.p) = 0 := by
    rw [hkb, add_sub_cancel_left]; exact P.d.map_algebraMap _
  have hp1 : P.d K.p ≠ 0 := K.dp_ne_zero hvar dh dkp
  have ha'' : P.d (P.d (ev K.a)) = 0 := by
    have h := congrArg ev ea
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zj, zero_mul, add_zero] at h
    exact h
  have hd'' : P.d (P.d (ev K.dd)) = 0 := by
    have h := congrArg ev ed
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zj, zero_mul, add_zero] at h
    exact h
  have zj2 : (0 : F) ^ (j + 2 * ℓ) = 0 := zero_pow (by omega)
  have zj5 : (0 : F) ^ (j + 3 * t + 5 * ℓ) = 0 := zero_pow (by omega)
  have hA'' : P.d (P.d (ev K.c)) = 0 := by
    have h := congrArg ev ec
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd3, zj2, zj5, zero_mul, add_zero] at h
    exact h
  -- the divided small component of the maximal end edge is constant
  have da : P.d (ev K.a) = 0 := by
    have h : P.d (P.d (K.p * ev K.a)) = P.d (P.d (K.h * ev K.dd)) := by rw [← q0, ← q1]
    rw [dd_mul, hp2, ha'', d_mul_of_const P.d dh, d_mul_of_const P.d dh, hd''] at h
    have h' : 2 * P.d K.p * P.d (ev K.a) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2F hp1)
  obtain ⟨c0, hc0def⟩ := P.const _ da
  have hB : (ev K.r0)⁻¹ ^ 2 = algebraMap C F c0 * K.p := by rw [hc0def, q0]; ring
  have hc0' : c0 ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hB
    exact hβ (pow_eq_zero_iff two_ne_zero |>.mp hB)
  have hc0F : algebraMap C F c0 ≠ 0 := (_root_.map_ne_zero _).mpr hc0'
  have hdB : P.d ((ev K.r0)⁻¹ ^ 2) = algebraMap C F c0 * P.d K.p := by
    rw [hB, d_mul_of_const P.d (P.d.map_algebraMap _)]
  have hdB0 : P.d ((ev K.r0)⁻¹ ^ 2) ≠ 0 := by rw [hdB]; exact mul_ne_zero hc0F hp1
  -- derivative of the cube of the leading reciprocal length
  have hρ : ev K.r0 ^ 2 * (algebraMap C F c0 * K.p) = 1 := by
    rw [← hB]; field_simp
  have hdρ3 : 2 * K.p * P.d (ev K.r0 ^ 3) = -3 * ev K.r0 ^ 3 * P.d K.p := by
    have e3 : P.d (ev K.r0 ^ 3) = 3 * ev K.r0 ^ 2 * P.d (ev K.r0) := by
      rw [show ev K.r0 ^ 3 = ev K.r0 * ev K.r0 * ev K.r0 by ring]
      simp only [P.d.leibniz, smul_eq_mul]; ring
    have e2 : P.d (ev K.r0 * ev K.r0 * (algebraMap C F c0 * K.p)) = 0 := by
      rw [← pow_two, hρ]; exact P.d.map_one_eq_zero
    have e5 : P.d (ev K.r0 * ev K.r0 * (algebraMap C F c0 * K.p)) =
        (2 * ev K.r0 * P.d (ev K.r0)) * (algebraMap C F c0 * K.p) +
          ev K.r0 * ev K.r0 * (algebraMap C F c0 * P.d K.p) := by
      simp only [P.d.leibniz, smul_eq_mul, P.d.map_algebraMap]; ring
    rw [e5] at e2
    have e4 : 2 * K.p * P.d (ev K.r0) + ev K.r0 * P.d K.p = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hc0F K.hr0u)
      linear_combination e2
    rw [e3]
    linear_combination (3 * ev K.r0 ^ 2) * e4
  -- third derivatives of the two maximal divided squares
  obtain ⟨S0, hS0def⟩ : ∃ S0 : PowerSeries F, S0 = (K.qq 1 - K.qq 0) * K.a := ⟨_, rfl⟩
  obtain ⟨S1, hS1def⟩ : ∃ S1 : PowerSeries F, S1 = (K.pp 2 - K.pp 0) * K.dd := ⟨_, rfl⟩
  have hS0 : S0 * K.r0 ^ 2 = 1 := by rw [hS0def]; exact ha2
  have hS1 : S1 * K.r1 ^ 2 = 1 := by rw [hS1def]; exact hd2
  obtain ⟨EH0, hEH0⟩ : ∃ EH0 : PowerSeries F, EH0 =
      z ^ (2 * (t + ℓ)) * (-(K.r1 ^ 3 * (K.qq 2 - K.qq 0))) +
        z ^ (2 * (t + ℓ) + 3 * (t + ℓ)) * Ev0 := ⟨_, rfl⟩
  obtain ⟨EG0, hEG0⟩ : ∃ EG0 : PowerSeries F, EG0 =
      -(K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (3 * (t + ℓ)) * E0 := ⟨_, rfl⟩
  obtain ⟨EH1, hEH1⟩ : ∃ EH1 : PowerSeries F, EH1 =
      z ^ (2 * (t + ℓ) + 3 * ℓ) * (K.r5 ^ 3 * (K.pp 3 - K.pp 2)) +
        z ^ (2 * (t + ℓ)) * (-(K.r0 ^ 3 * (K.pp 1 - K.pp 0))) +
        z ^ (2 * (t + ℓ) + 3 * (t + ℓ)) * Eu1 := ⟨_, rfl⟩
  obtain ⟨EG1, hEG1⟩ : ∃ EG1 : PowerSeries F, EG1 =
      z ^ (3 * ℓ) * (K.r5 ^ 3 * (K.qq 3 - K.qq 2)) + -(K.r0 ^ 3 * (K.qq 1 - K.qq 0)) +
        z ^ (3 * (t + ℓ)) * E1 := ⟨_, rfl⟩
  have z2s : (0 : F) ^ (2 * (t + ℓ)) = 0 := zero_pow (by omega)
  have z5s : (0 : F) ^ (2 * (t + ℓ) + 3 * (t + ℓ)) = 0 := zero_pow (by omega)
  have z2s3 : (0 : F) ^ (2 * (t + ℓ) + 3 * ℓ) = 0 := zero_pow (by omega)
  have vEH0 : ev EH0 = 0 := by
    rw [hEH0]
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, z2s, z5s, zero_mul,
      add_zero]
  have vEG0 : ev EG0 = ev K.r0 ^ 3 * K.h := by
    rw [hEG0]
    simp only [map_add, map_mul, map_pow, map_neg, PowerSeries.constantCoeff_X, z3tl, zero_mul,
      add_zero, hh_def, h10]
    ring
  have vEH1 : ev EH1 = 0 := by
    rw [hEH1]
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, z2s, z5s, z2s3, zero_mul,
      add_zero]
  have vEG1 : ev EG1 = -(ev K.r0 ^ 3 * K.p) := by
    rw [hEG1]
    simp only [map_add, map_mul, map_pow, map_neg, PowerSeries.constantCoeff_X, z3tl, z3l,
      zero_mul, add_zero, zero_add, hp_def]
  have T0 := binary_third_err P.d (2 * (t + ℓ) + j) j (H := K.qq 1 - K.qq 0) (G := K.a)
    (s := K.r0) (EH := EH0) (EG := EG0) (by rw [rv0, hEH0]; ring) (by rw [ea, hEG0]) ha2
  have T1 := binary_third_err P.d (2 * (t + ℓ) + j) j (H := K.pp 2 - K.pp 0) (G := K.dd)
    (s := K.r1) (EH := EH1) (EG := EG1) (by rw [ru1, hEH1]; ring) (by rw [ed, hEG1]) hd2
  have vEr0 := ev_third_err P.d (K.qq 1 - K.qq 0) K.a EH0 EG0
  have vEr1 := ev_third_err P.d (K.pp 2 - K.pp 0) K.dd EH1 EG1
  rw [vEH0, vEG0, hp_def, map_zero] at vEr0
  rw [vEH1, vEG1, hh_def, map_zero, dh] at vEr1
  obtain ⟨Er0, hEr0⟩ : ∃ Er0 : PowerSeries F, Er0 = psD P.d EH0 * K.a + 3 * EH0 * psD P.d K.a +
      3 * psD P.d (K.qq 1 - K.qq 0) * EG0 + (K.qq 1 - K.qq 0) * psD P.d EG0 := ⟨_, rfl⟩
  obtain ⟨Er1, hEr1⟩ : ∃ Er1 : PowerSeries F, Er1 = psD P.d EH1 * K.dd + 3 * EH1 * psD P.d K.dd +
      3 * psD P.d (K.pp 2 - K.pp 0) * EG1 + (K.pp 2 - K.pp 0) * psD P.d EG1 := ⟨_, rfl⟩
  rw [← hEr0, ← hS0def] at T0
  rw [← hEr1, ← hS1def] at T1
  rw [← hEr0] at vEr0
  rw [← hEr1] at vEr1
  have vErr : ev (Er0 - Er1) = algebraMap C F hc * ev K.r0 ^ 3 * P.d K.p := by
    rw [map_sub, vEr0, vEr1, hhc]
    have e1 : P.d (ev K.r0 ^ 3 * algebraMap C F hc) = algebraMap C F hc * P.d (ev K.r0 ^ 3) := by
      rw [mul_comm, d_mul_of_const P.d (P.d.map_algebraMap _)]
    have e2 : P.d (-(ev K.r0 ^ 3 * K.p)) =
        -(P.d (ev K.r0 ^ 3) * K.p + ev K.r0 ^ 3 * P.d K.p) := by
      rw [map_neg, P.d.leibniz]; simp only [smul_eq_mul]; ring
    rw [e1, e2]
    linear_combination (algebraMap C F hc) * hdρ3
  have PD := pair_diff P.d hS0 hS1 hW T0 T1
  have evT := ev_pair_T (V := W) hS0 hS1 h10
  obtain ⟨TT, hTT⟩ : ∃ TT : PowerSeries F, TT = W * (K.r1 - K.r0) * S0 * S1 := ⟨_, rfl⟩
  rw [← hTT] at PD evT
  obtain ⟨G, hG⟩ : ∃ G : F, G = (ev K.r0)⁻¹ ^ 3 * ev K.r5 := ⟨_, rfl⟩
  have hTG : ev TT = G + G := by rw [evT, hevW, hG]; ring
  have hGR : G ^ 2 * (K.k * ev K.c) = ((ev K.r0)⁻¹ ^ 2) ^ 3 := by
    rw [hG, ← q5]; field_simp
  have hzl : (z ^ ℓ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hzj : (z ^ j : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨XX, hXX⟩ : ∃ XX : PowerSeries F,
      XX = (-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r1 ^ 3) * psD P.d S1 := ⟨_, rfl⟩
  rw [← hXX] at PD
  rcases lt_trichotomy j ℓ with hlt | heq | hgt
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hlt
    have hzz : (z ^ ℓ : PowerSeries F) = z ^ j * z ^ (i + 1) := by rw [hi]; ring
    have e3 : z ^ (i + 1) * psD P.d (psD P.d (psD P.d TT)) =
        z ^ (2 * (t + ℓ)) * XX + (Er0 - Er1) := by
      apply mul_left_cancel₀ hzj
      linear_combination PD - psD P.d (psD P.d (psD P.d TT)) * hzz
    have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
    have h := congrArg ev e3
    rw [map_mul, map_add, map_mul, vErr] at h
    simp only [map_pow, PowerSeries.constantCoeff_X, z1, z2s, zero_mul, zero_add] at h
    refine Or.inl (Or.inl ⟨(ev K.r0)⁻¹ ^ 2, (ev K.r0)⁻¹, hc / c0, div_ne_zero hc0 hc0', hβ,
      hdB0, ?_⟩)
    rw [inv_inv, hdB, map_div₀]
    field_simp
    linear_combination -h
  · have hzz : (z ^ j : PowerSeries F) = z ^ ℓ := by rw [heq]
    have e3 : psD P.d (psD P.d (psD P.d TT)) = z ^ (2 * (t + ℓ)) * XX + (Er0 - Er1) := by
      apply mul_left_cancel₀ hzl
      linear_combination PD + (z ^ (2 * (t + ℓ)) * XX + (Er0 - Er1)) * hzz
    have h := congrArg ev e3
    rw [map_add, map_mul, vErr] at h
    simp only [map_pow, PowerSeries.constantCoeff_X, z2s, zero_mul, zero_add,
      constantCoeff_psD, hTG, map_add] at h
    have h3 : P.d (P.d (P.d G)) =
        algebraMap C F (hc / (2 * c0)) * (ev K.r0)⁻¹⁻¹ ^ 3 * P.d ((ev K.r0)⁻¹ ^ 2) := by
      rw [inv_inv, hdB, map_div₀, map_mul, map_ofNat]
      field_simp
      linear_combination h
    exact Or.inr (Or.inl ⟨K.p, K.k, (ev K.r0)⁻¹ ^ 2, (ev K.r0)⁻¹, ev K.c, G, c0, b,
      hc / (2 * c0), hc0', hb0, div_ne_zero hc0 (mul_ne_zero two_ne_zero hc0'), hp1, hp2, hkb,
      hB, rfl, hA'', hGR, h3⟩)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hgt
    have hzz : (z ^ j : PowerSeries F) = z ^ ℓ * z ^ (i + 1) := by rw [hi]; ring
    have e3 : psD P.d (psD P.d (psD P.d TT)) =
        z ^ (i + 1) * (z ^ (2 * (t + ℓ)) * XX + (Er0 - Er1)) := by
      apply mul_left_cancel₀ hzl
      linear_combination PD + (z ^ (2 * (t + ℓ)) * XX + (Er0 - Er1)) * hzz
    have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
    have h := congrArg ev e3
    rw [map_mul] at h
    simp only [map_pow, PowerSeries.constantCoeff_X, z1, zero_mul, constantCoeff_psD, hTG,
      map_add] at h
    have h3 : P.d (P.d (P.d G)) = 0 := by
      apply mul_left_cancel₀ h2F
      linear_combination h
    exact Or.inl (Or.inr (Or.inl ⟨K.p, K.k, ev K.c, G, c0, b, hc0', hb0, hp1, hp2, hkb, hA'',
      h3, by rw [← hB]; exact hGR⟩))

omit [CharZero C] [Algebra C F] in
/-- the coefficient of `z^n` of a series divisible by `z^n`. -/
theorem coeff_of_div {f g : PowerSeries F} {u : LaurentSeries F} {n : ℕ} (hu : ofPS f = u)
    (h : f = z ^ n * g) : u.coeff ((n : ℕ) : ℤ) = ev g := by
  rw [← hu, h, HahnSeries.ofPowerSeries_apply_coeff]
  have h' := PowerSeries.coeff_X_pow_mul g n 0
  rw [zero_add] at h'
  rw [h', PowerSeries.coeff_zero_eq_constantCoeff_apply]

omit [CharZero C] [Algebra C F] in
/-- the coefficients below `z^n` of a series divisible by `z^n` vanish. -/
theorem coeff_lt_of_div {f g : PowerSeries F} {u : LaurentSeries F} {n : ℕ} (hu : ofPS f = u)
    (h : f = z ^ n * g) : ∀ k < ((n : ℕ) : ℤ), u.coeff k = 0 := by
  intro k hk
  rw [← hu, h]
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [HahnSeries.ofPowerSeries_apply]
    exact HahnSeries.embDomain_of_notMem_range (by rintro ⟨a, ha⟩; simp at ha; omega)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega)]

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- Section 4.14 for explicit pole orders, `{2,3}` of order at most that of `{0,1}`. -/
theorem path_reduction_aux' {s0 s1 s5 : ℕ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hs5 : 0 < s5)
    (hr0 : (T.rr 0).orderTop = ((-(s0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(s1 : ℤ) : ℤ) : WithTop ℤ))
    (hr5 : (T.rr 5).orderTop = ((-(s5 : ℤ) : ℤ) : WithTop ℤ))
    (hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hp : T.Mc 1 - T.Mc 0 ≠ 0) (hk : T.Mc 3 - T.Mc 2 ≠ 0) (hh : T.Pc 2 - T.Pc 0 ≠ 0)
    (hord : s5 ≤ s0)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : s1 = s0 → s5 = s0 → 2 * m = 5 * (s0 : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s0 : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s0 : ℕ) : ℤ)))
    (halgLog : s5 = s0 → s1 < s0 → 2 * m = 2 * (s1 : ℤ) + 3 * (s0 : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s1 : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * s1 : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P := by
  have hp' : (T.q 1 - T.q 0).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hp
  have hk' : (T.q 3 - T.q 2).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hk
  have hh' : (T.p 2 - T.p 0).coeff 0 ≠ 0 := by rw [HahnSeries.coeff_sub]; exact hh
  rcases Nat.lt_or_ge s0 s1 with h01 | h10
  · -- the middle edge alone would be maximal
    exfalso
    obtain ⟨t0, e0⟩ : ∃ t0, s0 + t0 = s1 := ⟨s1 - s0, by omega⟩
    obtain ⟨t5, e5⟩ : ∃ t5, s5 + t5 = s1 := ⟨s1 - s5, by omega⟩
    obtain ⟨δ, K, -, -, -⟩ := T.exists_pathCore_aux hs0 hs1 hs5 e0 (add_zero s1) e5
      (Or.inr (Or.inl rfl)) hr0 hr1 hr5 hreg hp' hk' hh'
    have hz : (z ^ (s0 + s5) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hz1 : (z ^ (s1 + s5) : PowerSeries F) = z ^ (s0 + s5) * z ^ t0 := by rw [← e0]; ring
    have hz2 : (z ^ (s0 + s1) : PowerSeries F) = z ^ (s0 + s5) * z ^ t5 := by rw [← e5]; ring
    have hz3 : (z ^ (s0 + s1 + s5) : PowerSeries F) = z ^ (s0 + s5) * z ^ s1 := by ring
    have hU := K.hU
    rw [hz1, hz2, hz3] at hU
    refine pot_unique_max (a := K.r1) (b := K.r0) (c := K.r5) (i := t0) (j := t5) (k := s1)
      (V := PowerSeries.C (algebraMap C F K.U) - (K.x2 + K.x3 + K.x4))
      (by omega) (by omega) hs1 K.hr1u ?_
    apply mul_left_cancel₀ hz
    linear_combination hU
  obtain ⟨t1, e1⟩ : ∃ t1, s1 + t1 = s0 := ⟨s0 - s1, by omega⟩
  obtain ⟨t5, e5⟩ : ∃ t5, s5 + t5 = s0 := ⟨s0 - s5, by omega⟩
  obtain ⟨δ, K, hm, hpp, hqq⟩ := T.exists_pathCore_aux hs0 hs1 hs5 (add_zero s0) e1 e5
    (Or.inl rfl) hr0 hr1 hr5 hreg hp' hk' hh'
  have hevp : ∀ i, ev (K.pp i) = T.Pc i := fun i => T.ev_eq_Pc (hpp i)
  have hevq : ∀ i, ev (K.qq i) = T.Mc i := fun i => T.ev_eq_Mc (hqq i)
  have hKvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0) := by
    simp only [hevp, hevq]; exact hvar
  have hKp : K.p = T.Mc 1 - T.Mc 0 := by simp only [PathCore.p, map_sub, hevq]
  have hKh : K.h = T.Pc 2 - T.Pc 0 := by simp only [PathCore.h, map_sub, hevp]
  have hKa : (T.p 1 - T.p 0).coeff ((2 * s0 : ℕ) : ℤ) = ev K.a :=
    coeff_of_div (by rw [map_sub, hpp, hpp]) K.ha.1
  have hKd : (T.q 2 - T.q 0).coeff ((2 * s1 : ℕ) : ℤ) = ev K.dd :=
    coeff_of_div (by rw [map_sub, hqq, hqq]) K.hdd.1
  rcases Nat.eq_zero_or_pos t1 with ht1 | ht1 <;> rcases Nat.eq_zero_or_pos t5 with ht5 | ht5
  · -- all orders equal
    have halg : δ + 3 * 0 = 2 * s0 → P.d K.h = 0 → P.d K.p ≠ 0 → P.d (P.d K.p) = 0 →
        IsAlgebraic (IntermediateField.adjoin C {K.p}) (ev K.a) := by
      intro hδ dh hp1 hp2
      rw [hKp, ← hKa]
      exact halgCrit (by omega) (by omega) (by omega) (by rw [← hKh]; exact dh)
        (by rw [← hKp]; exact hp1) (by rw [← hKp]; exact hp2)
        (coeff_lt_of_div (by rw [map_sub, hpp, hpp]) K.ha.1)
    subst ht1 ht5
    obtain rfl : s1 = s0 := by omega
    obtain rfl : s5 = s1 := by omega
    rcases K.equal_case' hKvar halg with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- middle and `{0,1}` maximal
    subst ht1
    obtain rfl : s1 = s0 := by omega
    subst e5
    rcases K.adj_case ht5 hKvar with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · -- both ends maximal
    have halg : δ + 3 * 0 = 2 * s1 → P.d K.h = 0 → P.d K.p ≠ 0 → P.d (P.d K.p) = 0 →
        IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.h * ev K.dd) := by
      intro hδ dh hp1 hp2
      rw [hKp, hKh, ← hKd]
      exact halgLog (by omega) (by omega) (by omega) (by rw [← hKh]; exact dh)
        (by rw [← hKp]; exact hp1) (by rw [← hKp]; exact hp2)
        (coeff_lt_of_div (by rw [map_sub, hqq, hqq]) K.hdd.1)
    subst ht5
    obtain rfl : s5 = s0 := by omega
    subst e1
    rcases K.ends_case' ht1 hKvar halg with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · -- the end edge `{0,1}` alone would be maximal
    exfalso
    have hz : (z ^ (s1 + s5) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hz1 : (z ^ (s0 + s5) : PowerSeries F) = z ^ (s1 + s5) * z ^ t1 := by rw [← e1]; ring
    have hz2 : (z ^ (s0 + s1) : PowerSeries F) = z ^ (s1 + s5) * z ^ t5 := by rw [← e5]; ring
    have hz3 : (z ^ (s0 + s1 + s5) : PowerSeries F) = z ^ (s1 + s5) * z ^ s0 := by ring
    have hU := K.hU
    rw [hz1, hz2, hz3] at hU
    refine pot_unique_max (a := K.r0) (b := K.r1) (c := K.r5) (i := t1) (j := t5) (k := s0)
      (V := PowerSeries.C (algebraMap C F K.U) - (K.x2 + K.x3 + K.x4))
      ht1 ht5 hs0 K.hr0u ?_
    apply mul_left_cancel₀ hz
    linear_combination hU

/-- **Section 4.14 at the series level, explicit pole orders** (canonical labelling: zero edges
`{0,1}`, `{0,2}`, `{2,3}` with pole orders `s0, s1, s5`, large components `M₁ - M₀`, `M₃ - M₂`,
`P₂ - P₀`). -/
theorem path_reduction_orders' {s0 s1 s5 : ℕ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hs5 : 0 < s5)
    (hr0 : (T.rr 0).orderTop = ((-(s0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(s1 : ℤ) : ℤ) : WithTop ℤ))
    (hr5 : (T.rr 5).orderTop = ((-(s5 : ℤ) : ℤ) : WithTop ℤ))
    (hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hp : T.Mc 1 - T.Mc 0 ≠ 0) (hk : T.Mc 3 - T.Mc 2 ≠ 0) (hh : T.Pc 2 - T.Pc 0 ≠ 0)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : s1 = s0 → s5 = s0 → 2 * m = 5 * (s0 : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s0 : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s0 : ℕ) : ℤ)))
    (halgLog : s5 = s0 → s1 < s0 → 2 * m = 2 * (s1 : ℤ) + 3 * (s0 : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s1 : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * s1 : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P := by
  rcases Nat.lt_or_ge s0 s5 with h05 | h50
  · -- mirror the path: bodies `0 ↔ 2`, `1 ↔ 3`
    obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_of_ne (2 : Fin 4) 3 0 1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have em0 : edgeMap σ 0 = 5 := by
      unfold edgeMap; show edgeOfPair (σ 0) (σ 1) = 5; rw [h0, h1]; rfl
    have em1 : edgeMap σ 1 = 1 := by
      unfold edgeMap; show edgeOfPair (σ 0) (σ 2) = 1; rw [h0, h2]; rfl
    have em2 : edgeMap σ 2 = 3 := by
      unfold edgeMap; show edgeOfPair (σ 0) (σ 3) = 3; rw [h0, h3]; rfl
    have em3 : edgeMap σ 3 = 2 := by
      unfold edgeMap; show edgeOfPair (σ 1) (σ 2) = 2; rw [h1, h2]; rfl
    have em4 : edgeMap σ 4 = 4 := by
      unfold edgeMap; show edgeOfPair (σ 1) (σ 3) = 4; rw [h1, h3]; rfl
    have em5 : edgeMap σ 5 = 0 := by
      unfold edgeMap; show edgeOfPair (σ 2) (σ 3) = 0; rw [h2, h3]; rfl
    refine (T.relabel σ).path_reduction_aux' hs5 hs1 hs0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h05.le ?_ ?_ ?_
    · rw [relabel_rr, em0]; exact hr5
    · rw [relabel_rr, em1]; exact hr1
    · rw [relabel_rr, em5]; exact hr0
    · intro e he0 he1 he5
      rw [relabel_rr]
      fin_cases e
      · exact absurd rfl he0
      · exact absurd rfl he1
      · show 0 ≤ (T.rr (edgeMap σ 2)).orderTop
        rw [em2]; exact hreg 3 (by decide) (by decide) (by decide)
      · show 0 ≤ (T.rr (edgeMap σ 3)).orderTop
        rw [em3]; exact hreg 2 (by decide) (by decide) (by decide)
      · show 0 ≤ (T.rr (edgeMap σ 4)).orderTop
        rw [em4]; exact hreg 4 (by decide) (by decide) (by decide)
      · exact absurd rfl he5
    · rw [relabel_Mc, relabel_Mc, h0, h1]; exact hk
    · rw [relabel_Mc, relabel_Mc, h2, h3]; exact hp
    · rw [relabel_Pc, relabel_Pc, h0, h2]
      intro h; apply hh; linear_combination -h
    · intro h
      apply hvar
      intro i
      have := h (σ.symm i)
      simpa using this
    · intro h1' h2'; omega
    · intro h1'; omega
  · exact T.path_reduction_aux' hs0 hs1 hs5 hr0 hr1 hr5 hreg hp hk hh h50 hvar halgCrit halgLog

/-- **Section 4.14 at the series level: the reduction `hred` of the path pattern** in the
canonical labelling (`eqMask T.Pc` = the end edges `{0,1}`, `{2,3}`; `eqMask T.Mc` = the middle
edge `{0,2}`), for an inertial tangential model. Named hypotheses: `hvar` (the limiting
configuration varies along the divisor), `halgCrit` and `halgLog` (algebraicity of the divided
leading coefficients over `C(p)`, `p = M₁ - M₀`, in the two cases where the TeX uses it). -/
theorem path_reduction' [DecidableEq F]
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P := by
  have pole0 : (T.rr 0).orderTop < 0 :=
    (T.pole_iff 0).mpr (by rw [(hPm 0).mpr (Or.inl rfl)]; rfl)
  have pole5 : (T.rr 5).orderTop < 0 :=
    (T.pole_iff 5).mpr (by rw [(hPm 5).mpr (Or.inr rfl)]; rfl)
  have pole1 : (T.rr 1).orderTop < 0 :=
    (T.pole_iff 1).mpr (by rw [(hMm 1).mpr rfl]; exact Bool.or_true _)
  obtain ⟨s0, hs0, hr0⟩ := T.exists_pole_order pole0
  obtain ⟨s1, hs1, hr1⟩ := T.exists_pole_order pole1
  obtain ⟨s5, hs5, hr5⟩ := T.exists_pole_order pole5
  have hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop := by
    intro e he0 he1 he5
    by_contra hlt
    have h := (T.pole_iff e).mp (not_le.mp hlt)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rcases (hPm e).mp h with h | h
      · exact he0 h
      · exact he5 h
    · exact he1 ((hMm e).mp h)
  have hp : T.Mc 1 - T.Mc 0 ≠ 0 := by
    intro h
    have h' : eqMask T.Mc 0 = true := by
      unfold eqMask
      exact decide_eq_true (show T.Mc 0 = T.Mc 1 from (sub_eq_zero.mp h).symm)
    exact absurd ((hMm 0).mp h') (by decide)
  have hk : T.Mc 3 - T.Mc 2 ≠ 0 := by
    intro h
    have h' : eqMask T.Mc 5 = true := by
      unfold eqMask
      exact decide_eq_true (show T.Mc 2 = T.Mc 3 from (sub_eq_zero.mp h).symm)
    exact absurd ((hMm 5).mp h') (by decide)
  have hh : T.Pc 2 - T.Pc 0 ≠ 0 := by
    intro h
    have h' : eqMask T.Pc 1 = true := by
      unfold eqMask
      exact decide_eq_true (show T.Pc 0 = T.Pc 2 from (sub_eq_zero.mp h).symm)
    exact absurd ((hPm 1).mp h') (by decide)
  refine T.path_reduction_orders' hs0 hs1 hs5 hr0 hr1 hr5 hreg hp hk hh hvar ?_ ?_
  · intro h1 h5 hm
    rw [h1] at hr1
    rw [h5] at hr5
    exact halgCrit s0 hs0 hr0 hr1 hr5 hm
  · intro h5 h1 hm
    rw [h5] at hr5
    exact halgLog s0 s1 hs1 h1 hr0 hr1 hr5 hm

/-- **Sections 4.14-4.15 for an inertial tangential model, canonical labelling**: a path of three
zero edges is impossible, given the exclusions of the three open terminal cases (proved in
separate modules) and the named hypotheses of `path_reduction`. -/
theorem path_false' [DecidableEq F]
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.p 1 - T.p 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      P.d (T.Pc 2 - T.Pc 0) = 0 → P.d (T.Mc 1 - T.Mc 0) ≠ 0 →
      P.d (P.d (T.Mc 1 - T.Mc 0)) = 0 →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ)))
    (hadj : PathAdjacentCrit P → False) (hlog : PathEndsLog P → False)
    (hcrit : PathCriticalAlg P → False) : False := by
  rcases T.path_reduction' hPm hMm hvar halgCrit halgLog with h | h | h | h | h
  · exact pathCase_false P h
  · exact hadj h
  · exact hlog h
  · exact hcrit h
  · exact h.false

/-- (unconditional algebraicity hypotheses) Section 4.14 for explicit pole orders, `{2,3}` of order at most that of `{0,1}`. -/
theorem path_reduction_aux {s0 s1 s5 : ℕ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hs5 : 0 < s5)
    (hr0 : (T.rr 0).orderTop = ((-(s0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(s1 : ℤ) : ℤ) : WithTop ℤ))
    (hr5 : (T.rr 5).orderTop = ((-(s5 : ℤ) : ℤ) : WithTop ℤ))
    (hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hp : T.Mc 1 - T.Mc 0 ≠ 0) (hk : T.Mc 3 - T.Mc 2 ≠ 0) (hh : T.Pc 2 - T.Pc 0 ≠ 0)
    (hord : s5 ≤ s0)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : s1 = s0 → s5 = s0 → 2 * m = 5 * (s0 : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s0 : ℕ) : ℤ)))
    (halgLog : s5 = s0 → s1 < s0 → 2 * m = 2 * (s1 : ℤ) + 3 * (s0 : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * s1 : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P :=
  T.path_reduction_aux' hs0 hs1 hs5 hr0 hr1 hr5 hreg hp hk hh hord hvar
    (fun a b c _ _ _ _ => halgCrit a b c) (fun a b c _ _ _ _ => halgLog a b c)

/-- **Section 4.14 at the series level, explicit pole orders** (canonical labelling: zero edges
`{0,1}`, `{0,2}`, `{2,3}` with pole orders `s0, s1, s5`, large components `M₁ - M₀`, `M₃ - M₂`,
`P₂ - P₀`). -/
theorem path_reduction_orders {s0 s1 s5 : ℕ} (hs0 : 0 < s0) (hs1 : 0 < s1) (hs5 : 0 < s5)
    (hr0 : (T.rr 0).orderTop = ((-(s0 : ℤ) : ℤ) : WithTop ℤ))
    (hr1 : (T.rr 1).orderTop = ((-(s1 : ℤ) : ℤ) : WithTop ℤ))
    (hr5 : (T.rr 5).orderTop = ((-(s5 : ℤ) : ℤ) : WithTop ℤ))
    (hreg : ∀ e : Fin 6, e ≠ 0 → e ≠ 1 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hp : T.Mc 1 - T.Mc 0 ≠ 0) (hk : T.Mc 3 - T.Mc 2 ≠ 0) (hh : T.Pc 2 - T.Pc 0 ≠ 0)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : s1 = s0 → s5 = s0 → 2 * m = 5 * (s0 : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s0 : ℕ) : ℤ)))
    (halgLog : s5 = s0 → s1 < s0 → 2 * m = 2 * (s1 : ℤ) + 3 * (s0 : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * s1 : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P :=
  T.path_reduction_orders' hs0 hs1 hs5 hr0 hr1 hr5 hreg hp hk hh hvar
    (fun a b c _ _ _ _ => halgCrit a b c) (fun a b c _ _ _ _ => halgLog a b c)

/-- **Section 4.14 at the series level: the reduction `hred` of the path pattern** in the
canonical labelling (`eqMask T.Pc` = the end edges `{0,1}`, `{2,3}`; `eqMask T.Mc` = the middle
edge `{0,2}`), for an inertial tangential model. Named hypotheses: `hvar` (the limiting
configuration varies along the divisor), `halgCrit` and `halgLog` (algebraicity of the divided
leading coefficients over `C(p)`, `p = M₁ - M₀`, in the two cases where the TeX uses it). -/
theorem path_reduction [DecidableEq F]
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ))) :
    PathCase P ∨ PathAdjacentCrit P ∨ PathEndsLog P ∨ PathCriticalAlg P ∨ AdjacentLeading P :=
  T.path_reduction' hPm hMm hvar (fun s a b c d e _ _ _ _ => halgCrit s a b c d e)
    (fun s t a b c d e f' _ _ _ _ => halgLog s t a b c d e f')

/-- **Sections 4.14-4.15 for an inertial tangential model, canonical labelling**: a path of three
zero edges is impossible, given the exclusions of the three open terminal cases (proved in
separate modules) and the named hypotheses of `path_reduction`. -/
theorem path_false [DecidableEq F]
    (hPm : ∀ e : Fin 6, eqMask T.Pc e = true ↔ (e = 0 ∨ e = 5))
    (hMm : ∀ e : Fin 6, eqMask T.Mc e = true ↔ e = 1)
    (hvar : ¬(∀ i, P.d (T.Pc i) = 0 ∧ P.d (T.Mc i) = 0))
    (halgCrit : ∀ s : ℕ, 0 < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.p 1 - T.p 0).coeff ((2 * s : ℕ) : ℤ)))
    (halgLog : ∀ s t : ℕ, 0 < t → t < s →
      (T.rr 0).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 1).orderTop = ((-(t : ℤ) : ℤ) : WithTop ℤ) →
      (T.rr 5).orderTop = ((-(s : ℤ) : ℤ) : WithTop ℤ) → 2 * m = 2 * (t : ℤ) + 3 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Mc 1 - T.Mc 0})
        ((T.Pc 2 - T.Pc 0) * (T.q 2 - T.q 0).coeff ((2 * t : ℕ) : ℤ)))
    (hadj : PathAdjacentCrit P → False) (hlog : PathEndsLog P → False)
    (hcrit : PathCriticalAlg P → False) : False :=
  T.path_false' hPm hMm hvar (fun s a b c d e _ _ _ _ => halgCrit s a b c d e)
    (fun s t a b c d e f' _ _ _ _ => halgLog s t a b c d e f') hadj hlog hcrit

end TangentInertialModel

end

end DimTwoTangent
end Saari.EqualMass
