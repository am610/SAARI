import Saari.EqualMassDimTwo.TangentSeriesPathA

/-!
# Equal-Mass (`no_dim_two`): series level of Section 4.14, cases with both ends maximal (`0 sorry`)

`saari_equal_mass.tex` Section `sec:d2-tangent-path`, for the divided system `PathCore`:

* `PathCore.equal_case` (all three orders equal, TeX Section `sec:d2-tangent-path`): `δ ≥ 2s`; `δ > 2s` gives the sixth
  disjunct of `PathCase`, `δ = 2s` gives `PathCriticalAlg`;
* `PathCore.ends_case` (both end edges maximal, TeX Section `sec:d2-tangent-path`): `δ = 0` gives the third disjunct of
  `PathCase`; `j = δ - 2t > 0` with `δ < ℓ`, `δ = ℓ`, `δ > ℓ` gives disjuncts 1, 4, 5; `j = 0` gives
  `PathEndsLog`.
-/

set_option linter.unusedSimpArgs false

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

namespace PathCore

variable {P : FlowCoeff C F} {s0 s1 s5 d0 d1 d5 : ℕ} (K : PathCore P s0 s1 s5 d0 d1 d5)

omit [CharZero C] in
theorem rel_u0' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.pp 1 - K.pp 0)) =
    z ^ d0 * (-2 * K.r0 ^ 3) * (K.pp 1 - K.pp 0) + z ^ d1 * (-(K.r1 ^ 3 * (K.pp 2 - K.pp 0))) +
      z ^ (d0 + 3 * s0) * E :=
  ⟨K.x3 ^ 3 * (K.pp 2 - K.pp 1) + K.x4 ^ 3 * (K.pp 3 - K.pp 1) - K.x2 ^ 3 * (K.pp 3 - K.pp 0),
    by rw [K.rel_u0]; ring⟩

omit [CharZero C] in
theorem rel_v0' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.qq 1 - K.qq 0)) =
    z ^ d0 * (-2 * K.r0 ^ 3) * (K.qq 1 - K.qq 0) + z ^ d1 * (-(K.r1 ^ 3 * (K.qq 2 - K.qq 0))) +
      z ^ (d0 + 3 * s0) * E :=
  ⟨K.x3 ^ 3 * (K.qq 2 - K.qq 1) + K.x4 ^ 3 * (K.qq 3 - K.qq 1) - K.x2 ^ 3 * (K.qq 3 - K.qq 0),
    by rw [K.rel_v0]; ring⟩

omit [CharZero C] in
theorem rel_u5' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.pp 3 - K.pp 2)) =
    z ^ d5 * (-2 * K.r5 ^ 3) * (K.pp 3 - K.pp 2) + z ^ d1 * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) +
      z ^ (d0 + 3 * s0) * E := ⟨_, K.rel_u5⟩

omit [CharZero C] in
theorem rel_v5' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.qq 3 - K.qq 2)) =
    z ^ d5 * (-2 * K.r5 ^ 3) * (K.qq 3 - K.qq 2) + z ^ d1 * (K.r1 ^ 3 * (K.qq 2 - K.qq 0)) +
      z ^ (d0 + 3 * s0) * E := ⟨_, K.rel_v5⟩

omit [CharZero C] in
theorem rel_u1' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.pp 2 - K.pp 0)) =
    z ^ d1 * (-2 * K.r1 ^ 3) * (K.pp 2 - K.pp 0) + z ^ d5 * (K.r5 ^ 3 * (K.pp 3 - K.pp 2)) +
      z ^ d0 * (-(K.r0 ^ 3 * (K.pp 1 - K.pp 0))) + z ^ (d0 + 3 * s0) * E :=
  ⟨K.x3 ^ 3 * (K.pp 1 - K.pp 2) - K.x2 ^ 3 * (K.pp 3 - K.pp 0), by rw [K.rel_u1]; ring⟩

omit [CharZero C] in
theorem rel_v1' : ∃ E : PowerSeries F, psD P.d (psD P.d (K.qq 2 - K.qq 0)) =
    z ^ d1 * (-2 * K.r1 ^ 3) * (K.qq 2 - K.qq 0) + z ^ d5 * (K.r5 ^ 3 * (K.qq 3 - K.qq 2)) +
      z ^ d0 * (-(K.r0 ^ 3 * (K.qq 1 - K.qq 0))) + z ^ (d0 + 3 * s0) * E :=
  ⟨K.x3 ^ 3 * (K.qq 1 - K.qq 2) - K.x2 ^ 3 * (K.qq 3 - K.qq 0), by rw [K.rel_v1]; ring⟩

end PathCore

/-- **All three orders equal** (TeX Section `sec:d2-tangent-path`). The algebraicity clause is only requested in the
critical case and with the frame facts (`h` constant, `p` affine and nonconstant) as premises. -/
theorem PathCore.equal_case' {P : FlowCoeff C F} {s δ : ℕ} (K : PathCore P s s s δ δ δ)
    (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0))
    (halg : δ = 2 * s → P.d K.h = 0 → P.d K.p ≠ 0 → P.d (P.d K.p) = 0 →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (ev K.a)) :
    PathCase P ∨ PathCriticalAlg P := by
  have hs := K.hs0
  obtain ⟨ha1, ha2⟩ := K.ha
  obtain ⟨hc1, hc2⟩ := K.hc
  obtain ⟨hd1, hd2⟩ := K.hdd
  have hp_def : ev (K.qq 1 - K.qq 0) = K.p := rfl
  have hk_def : ev (K.qq 3 - K.qq 2) = K.k := rfl
  have hh_def : ev (K.pp 2 - K.pp 0) = K.h := rfl
  have hz2 : (z ^ (2 * s) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨E0, ru0⟩ := K.rel_u0'
  obtain ⟨E5, ru5⟩ := K.rel_u5'
  obtain ⟨E1, rv1⟩ := K.rel_v1'
  obtain ⟨Ev0, rv0⟩ := K.rel_v0'
  obtain ⟨Ev5, rv5⟩ := K.rel_v5'
  obtain ⟨Eu1, ru1⟩ := K.rel_u1'
  rw [ha1, psD_X_pow_mul, psD_X_pow_mul] at ru0
  rw [hc1, psD_X_pow_mul, psD_X_pow_mul] at ru5
  rw [hd1, psD_X_pow_mul, psD_X_pow_mul] at rv1
  have hδ : 2 * s ≤ δ := by
    by_contra hlt
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
    have hzδ : (z ^ δ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    rw [hi] at ru0
    have e : z ^ (i + 1) * psD P.d (psD P.d K.a) = (-2 * K.r0 ^ 3) * (z ^ (δ + i + 1) * K.a) +
        -(K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (3 * s) * E0 := by
      apply mul_left_cancel₀ hzδ
      linear_combination ru0
    have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
    have z2 : (0 : F) ^ (δ + i + 1) = 0 := zero_pow (by omega)
    have z3 : (0 : F) ^ (3 * s) = 0 := zero_pow (by omega)
    have h := congrArg ev e
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, PowerSeries.constantCoeff_X, z1, z2,
      z3, zero_mul, mul_zero, add_zero, zero_add, hh_def] at h
    exact mul_ne_zero (pow_ne_zero 3 K.hr1u) K.h_ne (by linear_combination h)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hδ
  have ea : psD P.d (psD P.d K.a) = z ^ (2 * s + j) * (-2 * K.r0 ^ 3) * K.a +
      z ^ j * (-(K.r1 ^ 3 * (K.pp 2 - K.pp 0))) + z ^ (j + 3 * s) * E0 := by
    apply mul_left_cancel₀ hz2; linear_combination ru0
  have ec : psD P.d (psD P.d K.c) = z ^ (2 * s + j) * (-2 * K.r5 ^ 3) * K.c +
      z ^ j * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (j + 3 * s) * E5 := by
    apply mul_left_cancel₀ hz2; linear_combination ru5
  have ed : psD P.d (psD P.d K.dd) = z ^ (2 * s + j) * (-2 * K.r1 ^ 3) * K.dd +
      z ^ j * (K.r5 ^ 3 * (K.qq 3 - K.qq 2) + -(K.r0 ^ 3 * (K.qq 1 - K.qq 0))) +
      z ^ (j + 3 * s) * E1 := by
    apply mul_left_cancel₀ hz2; linear_combination rv1
  have z1 : (0 : F) ^ (2 * s + j) = 0 := zero_pow (by omega)
  have z2 : (0 : F) ^ (2 * s + j + 3 * s) = 0 := zero_pow (by omega)
  have z3 : (0 : F) ^ (j + 3 * s) = 0 := zero_pow (by omega)
  have hp2 : P.d (P.d K.p) = 0 := by
    have h := congrArg ev rv0
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, z1, z2, zero_mul, mul_zero, add_zero, hp_def] at h
    exact h
  have hk2 : P.d (P.d K.k) = 0 := by
    have h := congrArg ev rv5
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, z1, z2, zero_mul, mul_zero, add_zero, hk_def] at h
    exact h
  have hh2 : P.d (P.d K.h) = 0 := by
    have h := congrArg ev ru1
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, z1, z2, zero_mul, mul_zero, add_zero, hh_def] at h
    exact h
  obtain ⟨hc, b, hc0, hb0, hhc, hkb⟩ := path_frame P K.inertia hh2 hp2 hk2
  have dh : P.d K.h = 0 := by rw [hhc]; exact P.d.map_algebraMap _
  have dkp : P.d (K.k - K.p) = 0 := by
    rw [hkb, add_sub_cancel_left]; exact P.d.map_algebraMap _
  have hp1 : P.d K.p ≠ 0 := K.dp_ne_zero hvar dh dkp
  obtain ⟨n0, q0⟩ := ev_div_sq ha2
  obtain ⟨n5, q5⟩ := ev_div_sq hc2
  obtain ⟨n1, q1⟩ := ev_div_sq hd2
  rw [hp_def] at q0
  rw [hk_def] at q5
  rw [hh_def, hhc] at q1
  have hsum : (ev K.r0)⁻¹⁻¹ + (ev K.r5)⁻¹⁻¹ + (ev K.r1)⁻¹⁻¹ = 0 := by
    have hU := K.hU
    have e : K.r0 + K.r1 + K.r5 = z ^ s *
        (PowerSeries.C (algebraMap C F K.U) - (K.x2 + K.x3 + K.x4)) := by
      apply mul_left_cancel₀ hz2; linear_combination hU
    have h := congrArg ev e
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X] at h
    rw [zero_pow (by omega), zero_mul] at h
    simp only [inv_inv]; linear_combination h
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    right
    have z1' : (0 : F) ^ (2 * s) = 0 := zero_pow (by omega)
    have z3' : (0 : F) ^ (3 * s) = 0 := zero_pow (by omega)
    have ha'' : P.d (P.d (ev K.a)) = -(algebraMap C F hc * (ev K.r1)⁻¹⁻¹ ^ 3) := by
      have h := congrArg ev ea
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1', z3', zero_mul, mul_zero, add_zero, zero_add, pow_zero,
        one_mul, hh_def] at h
      rw [h, inv_inv, hhc]; ring
    have hc'' : P.d (P.d (ev K.c)) = algebraMap C F hc * (ev K.r1)⁻¹⁻¹ ^ 3 := by
      have h := congrArg ev ec
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1', z3', zero_mul, mul_zero, add_zero, zero_add, pow_zero,
        one_mul, hh_def] at h
      rw [h, inv_inv, hhc]; ring
    have hd'' : P.d (P.d (ev K.dd)) =
        K.k * (ev K.r5)⁻¹⁻¹ ^ 3 - K.p * (ev K.r0)⁻¹⁻¹ ^ 3 := by
      have h := congrArg ev ed
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1', z3', zero_mul, mul_zero, add_zero, zero_add, pow_zero,
        one_mul, hp_def, hk_def] at h
      rw [h, inv_inv, inv_inv]; ring
    exact ⟨K.p, K.k, ev K.a, ev K.c, ev K.dd, (ev K.r0)⁻¹, (ev K.r5)⁻¹, (ev K.r1)⁻¹, hc, b,
      hc0, hb0, hp1, hp2, hkb, ha'', hc'', hd'', q0, q5, q1, inv_ne_zero n0, inv_ne_zero n5,
      inv_ne_zero n1, hsum, halg (by omega) dh hp1 hp2⟩
  · left
    have zj : (0 : F) ^ j = 0 := zero_pow (by omega)
    have ha'' : P.d (P.d (ev K.a)) = 0 := by
      have h := congrArg ev ea
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1, z3, zj, zero_mul, mul_zero, add_zero] at h
      exact h
    have hc'' : P.d (P.d (ev K.c)) = 0 := by
      have h := congrArg ev ec
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1, z3, zj, zero_mul, mul_zero, add_zero] at h
      exact h
    have hd'' : P.d (P.d (ev K.dd)) = 0 := by
      have h := congrArg ev ed
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, z1, z3, zj, zero_mul, mul_zero, add_zero] at h
      exact h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨K.p, K.k, ev K.a, ev K.c, ev K.dd, (ev K.r0)⁻¹, (ev K.r5)⁻¹, (ev K.r1)⁻¹, hc, b,
        hb0, hp1, hp2, hkb, ha'', hc'', hd'', q0, q5, q1, inv_ne_zero n0, inv_ne_zero n5,
        inv_ne_zero n1, hsum⟩))))

/-- **All three orders equal** (TeX Section `sec:d2-tangent-path`), unconditional algebraicity hypothesis. -/
theorem PathCore.equal_case {P : FlowCoeff C F} {s δ : ℕ} (K : PathCore P s s s δ δ δ)
    (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0))
    (halg : δ = 2 * s → IsAlgebraic (IntermediateField.adjoin C {K.p}) (ev K.a)) :
    PathCase P ∨ PathCriticalAlg P :=
  K.equal_case' hvar (fun h _ _ _ => halg h)

omit [CharZero C] in
theorem dd_mul (D : Derivation C F F) (f g : F) :
    D (D (f * g)) = D (D f) * g + 2 * D f * D g + f * D (D g) := by
  simp only [D.leibniz, map_add, smul_eq_mul]; ring

/-- **Both end edges maximal, the middle edge of smaller order** (TeX Section `sec:d2-tangent-path`):
`s0 = s5 = t + ℓ`, `s1 = t`, `ℓ > 0`. -/
theorem PathCore.ends_case' {P : FlowCoeff C F} {t ℓ δ : ℕ} (hℓ : 0 < ℓ)
    (K : PathCore P (t + ℓ) t (t + ℓ) δ (δ + 3 * ℓ) δ)
    (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0))
    (halg : δ = 2 * t → P.d K.h = 0 → P.d K.p ≠ 0 → P.d (P.d K.p) = 0 →
      IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.h * ev K.dd)) :
    PathCase P ∨ PathEndsLog P := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have ht := K.hs1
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
      W = z ^ t * (PowerSeries.C (algebraMap C F K.U) - (K.x2 + K.x3 + K.x4)) - K.r1 := ⟨_, rfl⟩
  have hW : K.r0 + K.r5 = z ^ ℓ * W := by
    have hz : (z ^ (t + t + ℓ) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    apply mul_left_cancel₀ hz
    rw [hWdef]
    linear_combination K.hU
  have h50 : ev K.r5 = -ev K.r0 := by
    have h := congrArg ev hW
    simp only [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, zl, zero_mul] at h
    linear_combination h
  have hevW : ev W = -ev K.r1 := by
    rw [hWdef]
    simp only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zt, zero_mul, zero_sub]
  have z3l : (0 : F) ^ (3 * ℓ) = 0 := zero_pow (by omega)
  have z3tl : (0 : F) ^ (3 * (t + ℓ)) = 0 := zero_pow (by omega)
  have hr03 : ev K.r0 ^ 3 ≠ 0 := pow_ne_zero 3 K.hr0u
  rcases Nat.eq_zero_or_pos δ with h0 | hδpos
  · left
    have hp2 : P.d (P.d K.p) = -2 * K.p * ev K.r0 ^ 3 := by
      have h := congrArg ev rv0
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, h0, pow_zero, one_mul, zero_add, z3l, z3tl, zero_mul,
        add_zero, hp_def] at h
      rw [h]; ring
    have hk2 : P.d (P.d K.k) = 2 * K.k * ev K.r0 ^ 3 := by
      have h := congrArg ev rv5
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, h0, pow_zero, one_mul, zero_add, z3l, z3tl, zero_mul,
        add_zero, hk_def] at h
      rw [h, h50]; ring
    have hkp : K.k = -K.p := by
      have h := congrArg ev rv1
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, h0, pow_zero, one_mul, zero_add, z3l, z3tl, zero_mul,
        add_zero, hp_def, hk_def, K.ev_v1, map_zero] at h
      rw [h50] at h
      have h' : ev K.r0 ^ 3 * (K.k + K.p) = 0 := by linear_combination h
      have := (mul_eq_zero.mp h').resolve_left hr03
      linear_combination this
    exact Or.inr (Or.inr (Or.inl ⟨K.p, K.k, ev K.r0 ^ 3, hr03, K.p_ne, hp2, hk2, hkp⟩))
  have zd : (0 : F) ^ δ = 0 := zero_pow (by omega)
  have zd3 : (0 : F) ^ (δ + 3 * ℓ) = 0 := zero_pow (by omega)
  have zdN : (0 : F) ^ (δ + 3 * (t + ℓ)) = 0 := zero_pow (by omega)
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
  obtain ⟨hc, b, hc0, hb0, hhc, hkb⟩ := path_frame P K.inertia hh2 hp2 hk2
  have dh : P.d K.h = 0 := by rw [hhc]; exact P.d.map_algebraMap _
  have dkp : P.d (K.k - K.p) = 0 := by
    rw [hkb, add_sub_cancel_left]; exact P.d.map_algebraMap _
  have hp1 : P.d K.p ≠ 0 := K.dp_ne_zero hvar dh dkp
  have dk : P.d K.k = P.d K.p := by
    rw [hkb, map_add, P.d.map_algebraMap, add_zero]
  have hpk : K.p + K.k ≠ 0 := by
    intro h
    have h' := congrArg P.d h
    rw [map_add, dk, map_zero] at h'
    exact hp1 ((mul_eq_zero.mp (by linear_combination h' : 2 * P.d K.p = 0)).resolve_left h2F)
  rw [hd1, psD_X_pow_mul, psD_X_pow_mul] at rv1
  have hδ : 2 * t ≤ δ := by
    by_contra hlt
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
    have hzδ : (z ^ δ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    rw [hi] at rv1
    have e : z ^ (i + 1) * psD P.d (psD P.d K.dd) =
        z ^ (3 * ℓ) * ((-2 * K.r1 ^ 3) * (z ^ (δ + i + 1) * K.dd)) +
        K.r5 ^ 3 * (K.qq 3 - K.qq 2) + -(K.r0 ^ 3 * (K.qq 1 - K.qq 0)) +
        z ^ (3 * (t + ℓ)) * E1 := by
      apply mul_left_cancel₀ hzδ
      linear_combination rv1
    have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
    have h := congrArg ev e
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, PowerSeries.constantCoeff_X, z1,
      z3l, z3tl, zero_mul, mul_zero, add_zero, zero_add, hp_def, hk_def] at h
    rw [h50] at h
    have h' : ev K.r0 ^ 3 * (K.p + K.k) = 0 := by linear_combination h
    exact mul_ne_zero hr03 hpk h'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hδ
  rw [ha1, psD_X_pow_mul, psD_X_pow_mul] at ru0
  rw [hc1, psD_X_pow_mul, psD_X_pow_mul] at ru5
  have hz2t : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hz2s : (z ^ (2 * (t + ℓ)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have ed : psD P.d (psD P.d K.dd) = z ^ (2 * t + j + 3 * ℓ) * (-2 * K.r1 ^ 3) * K.dd +
      z ^ j * (K.r5 ^ 3 * (K.qq 3 - K.qq 2) + -(K.r0 ^ 3 * (K.qq 1 - K.qq 0))) +
      z ^ (j + 3 * (t + ℓ)) * E1 := by
    apply mul_left_cancel₀ hz2t; linear_combination rv1
  have ea : psD P.d (psD P.d K.a) = z ^ (2 * t + j) * (-2 * K.r0 ^ 3) * K.a +
      z ^ (j + ℓ) * (-(K.r1 ^ 3 * (K.pp 2 - K.pp 0))) + z ^ (j + 3 * t + ℓ) * E0 := by
    apply mul_left_cancel₀ hz2s; linear_combination ru0
  have ec : psD P.d (psD P.d K.c) = z ^ (2 * t + j) * (-2 * K.r5 ^ 3) * K.c +
      z ^ (j + ℓ) * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (j + 3 * t + ℓ) * E5 := by
    apply mul_left_cancel₀ hz2s; linear_combination ru5
  have zjl : (0 : F) ^ (j + ℓ) = 0 := zero_pow (by omega)
  have zj3 : (0 : F) ^ (j + 3 * t + ℓ) = 0 := zero_pow (by omega)
  have ha'' : P.d (P.d (ev K.a)) = 0 := by
    have h := congrArg ev ea
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zjl, zj3, zero_mul, add_zero] at h
    exact h
  have hc'' : P.d (P.d (ev K.c)) = 0 := by
    have h := congrArg ev ec
    simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
      PowerSeries.constantCoeff_X, zd, zjl, zj3, zero_mul, add_zero] at h
    exact h
  obtain ⟨n0, q0⟩ := ev_div_sq ha2
  obtain ⟨n5, q5⟩ := ev_div_sq hc2
  obtain ⟨n1, q1⟩ := ev_div_sq hd2
  rw [hp_def] at q0
  rw [hk_def, h50, inv_neg, neg_sq] at q5
  rw [hh_def] at q1
  have hβ : (ev K.r0)⁻¹ ≠ 0 := inv_ne_zero n0
  -- the divided end components differ by a constant
  have hbF : algebraMap C F b ≠ 0 := (_root_.map_ne_zero _).mpr hb0
  have e : K.p * (ev K.a - ev K.c) = algebraMap C F b * ev K.c := by
    rw [hkb] at q5; linear_combination q5 - q0
  have dw : P.d (ev K.a - ev K.c) = 0 := by
    have h : P.d (P.d (K.p * (ev K.a - ev K.c))) = P.d (P.d (algebraMap C F b * ev K.c)) := by
      rw [e]
    have ddw : P.d (P.d (ev K.a - ev K.c)) = 0 := by rw [map_sub, map_sub, ha'', hc'', sub_zero]
    have ddbc : P.d (P.d (algebraMap C F b * ev K.c)) = 0 := by
      rw [d_mul_of_const P.d (P.d.map_algebraMap b), d_mul_of_const P.d (P.d.map_algebraMap b),
        hc'', mul_zero]
    rw [dd_mul, hp2, ddw, ddbc] at h
    have h' : 2 * P.d K.p * P.d (ev K.a - ev K.c) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2F hp1)
  obtain ⟨w0, hw0⟩ := P.const _ dw
  have hB : (ev K.r0)⁻¹ ^ 2 = algebraMap C F (w0 / b) * K.p * K.k := by
    rw [map_div₀, hw0, q0]
    field_simp
    rw [hkb]
    linear_combination -K.p * e
  have hc0' : w0 / b ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, zero_mul] at hB
    exact hβ (pow_eq_zero_iff two_ne_zero |>.mp hB)
  have hdB : P.d ((ev K.r0)⁻¹ ^ 2) = algebraMap C F (w0 / b) * P.d K.p * (K.p + K.k) := by
    rw [hB, mul_assoc, d_mul_of_const P.d (P.d.map_algebraMap _), P.d.leibniz, dk]
    simp only [smul_eq_mul]; ring
  have hdB0 : P.d ((ev K.r0)⁻¹ ^ 2) ≠ 0 := by
    rw [hdB]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr hc0') hp1) hpk
  rcases Nat.eq_zero_or_pos j with hj | hj
  · right
    have z1' : (0 : F) ^ (2 * t + 3 * ℓ) = 0 := zero_pow (by omega)
    have hd'' : P.d (P.d (ev K.dd)) = ev K.r5 ^ 3 * K.k + -(ev K.r0 ^ 3 * K.p) := by
      have h := congrArg ev ed
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, hj, pow_zero, one_mul, zero_add, add_zero, z1', z3tl,
        zero_mul, hp_def, hk_def] at h
      exact h
    have hR'' : P.d (P.d (K.h * ev K.dd)) =
        algebraMap C F (-hc) * (K.p + K.k) * (ev K.r0)⁻¹⁻¹ ^ 3 := by
      rw [d_mul_of_const P.d dh, d_mul_of_const P.d dh, hd'', h50, inv_inv, map_neg, hhc]; ring
    exact ⟨K.p, K.k, (ev K.r0)⁻¹ ^ 2, (ev K.r0)⁻¹, K.h * ev K.dd, w0 / b, b, -hc, hc0', hb0,
      neg_ne_zero.mpr hc0, hp1, hp2, hkb, hB, rfl, hR'', halg (by omega) dh hp1 hp2⟩
  · left
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have zj : (0 : F) ^ (j' + 1) = 0 := zero_pow (by omega)
    have zjN : (0 : F) ^ (j' + 1 + 3 * (t + ℓ)) = 0 := zero_pow (by omega)
    have hd'' : P.d (P.d (ev K.dd)) = 0 := by
      have h := congrArg ev ed
      simp only [constantCoeff_psD, map_add, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, zd3, zj, zjN, zero_mul, add_zero] at h
      exact h
    have hR'' : P.d (P.d (K.h * ev K.dd)) = 0 := by
      rw [d_mul_of_const P.d dh, d_mul_of_const P.d dh, hd'', mul_zero]
    -- third derivatives of the two divided end squares
    obtain ⟨S0, hS0def⟩ : ∃ S0 : PowerSeries F, S0 = (K.qq 1 - K.qq 0) * K.a := ⟨_, rfl⟩
    obtain ⟨S5, hS5def⟩ : ∃ S5 : PowerSeries F, S5 = (K.qq 3 - K.qq 2) * K.c := ⟨_, rfl⟩
    have hS0 : S0 * K.r0 ^ 2 = 1 := by rw [hS0def]; exact ha2
    have hS5 : S5 * K.r5 ^ 2 = 1 := by rw [hS5def]; exact hc2
    have T0 : ∃ Err : PowerSeries F, psD P.d (psD P.d (psD P.d S0)) =
        z ^ (2 * t + (j' + 1)) * (-2 * K.r0 ^ 3) * psD P.d S0 + z ^ (ℓ + 1) * Err := by
      rw [hS0def]
      exact ⟨_, binary_third_err P.d (2 * t + (j' + 1)) (ℓ + 1)
        (EH := z ^ (2 * t + j' + 2 * ℓ) * (-(K.r1 ^ 3 * (K.qq 2 - K.qq 0))) +
          z ^ (2 * t + j' + 3 * t + 2 * ℓ) * Ev0)
        (EG := z ^ j' * (-(K.r1 ^ 3 * (K.pp 2 - K.pp 0))) + z ^ (j' + 3 * t) * E0)
        (by rw [rv0]; ring) (by rw [ea]; ring) ha2⟩
    have T5 : ∃ Err : PowerSeries F, psD P.d (psD P.d (psD P.d S5)) =
        z ^ (2 * t + (j' + 1)) * (-2 * K.r5 ^ 3) * psD P.d S5 + z ^ (ℓ + 1) * Err := by
      rw [hS5def]
      exact ⟨_, binary_third_err P.d (2 * t + (j' + 1)) (ℓ + 1)
        (EH := z ^ (2 * t + j' + 2 * ℓ) * (K.r1 ^ 3 * (K.qq 2 - K.qq 0)) +
          z ^ (2 * t + j' + 3 * t + 2 * ℓ) * Ev5)
        (EG := z ^ j' * (K.r1 ^ 3 * (K.pp 2 - K.pp 0)) + z ^ (j' + 3 * t) * E5)
        (by rw [rv5]; ring) (by rw [ec]; ring) hc2⟩
    obtain ⟨Er0, T0⟩ := T0
    obtain ⟨Er5, T5⟩ := T5
    have PD := pair_diff P.d hS0 hS5 hW T0 T5
    have evT := ev_pair_T (V := W) hS0 hS5 h50
    obtain ⟨TT, hTT⟩ : ∃ TT : PowerSeries F, TT = W * (K.r5 - K.r0) * S0 * S5 := ⟨_, rfl⟩
    rw [← hTT] at PD evT
    obtain ⟨G, hG⟩ : ∃ G : F, G = (ev K.r0)⁻¹ ^ 3 * ev K.r1 := ⟨_, rfl⟩
    have hTG : ev TT = G + G := by rw [evT, hevW, hG]; ring
    have hGR : G ^ 2 * (K.h * ev K.dd) = ((ev K.r0)⁻¹ ^ 2) ^ 3 := by
      rw [hG, ← q1]; field_simp
    have hevS0 : ev S0 = (ev K.r0)⁻¹ ^ 2 := by rw [hS0def, map_mul, hp_def]; exact q0.symm
    have hevS5 : ev S5 = (ev K.r0)⁻¹ ^ 2 := by rw [hS5def, map_mul, hk_def]; exact q5.symm
    have hzl : (z ^ ℓ : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have hzd : (z ^ (2 * t + (j' + 1)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    rcases lt_trichotomy (2 * t + (j' + 1)) ℓ with hlt | heq | hgt
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hlt
      have hzz : (z ^ ℓ : PowerSeries F) = z ^ (2 * t + (j' + 1)) * z ^ (i + 1) := by
        rw [hi]; ring
      have hzz' : (z ^ (ℓ + 1) : PowerSeries F) = z ^ (2 * t + (j' + 1)) * z ^ (i + 2) := by
        rw [hi]; ring
      have e3 : z ^ (i + 1) * psD P.d (psD P.d (psD P.d TT)) =
          ((-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r5 ^ 3) * psD P.d S5) +
            z ^ (i + 2) * (Er0 - Er5) := by
        apply mul_left_cancel₀ hzd
        linear_combination PD - psD P.d (psD P.d (psD P.d TT)) * hzz + (Er0 - Er5) * hzz'
      have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
      have z2 : (0 : F) ^ (i + 2) = 0 := zero_pow (by omega)
      have h := congrArg ev e3
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, constantCoeff_psD, z1, z2, zero_mul, add_zero, hevS0,
        hevS5, h50] at h
      refine Or.inl ⟨(ev K.r0)⁻¹ ^ 2, (ev K.r0)⁻¹, -4, by norm_num, hβ, hdB0, ?_⟩
      rw [inv_inv, map_neg, map_ofNat]
      linear_combination -h
    · have e3 : psD P.d (psD P.d (psD P.d TT)) =
          ((-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r5 ^ 3) * psD P.d S5) + z * (Er0 - Er5) := by
        have hzz : (z ^ (2 * t + (j' + 1)) : PowerSeries F) = z ^ ℓ := by rw [heq]
        apply mul_left_cancel₀ hzl
        linear_combination PD +
          ((-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r5 ^ 3) * psD P.d S5) * hzz
      have h := congrArg ev e3
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, constantCoeff_psD, zero_mul, add_zero, hevS0,
        hevS5, h50, hTG] at h
      have h3 : P.d (P.d (P.d G)) =
          algebraMap C F (-2) * (ev K.r0)⁻¹⁻¹ ^ 3 * P.d ((ev K.r0)⁻¹ ^ 2) := by
        rw [inv_inv, map_neg, map_ofNat]
        apply mul_left_cancel₀ h2F
        linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨K.p, K.k, (ev K.r0)⁻¹ ^ 2, (ev K.r0)⁻¹, G,
        K.h * ev K.dd, w0 / b, b, -2, hc0', hb0, by norm_num, hp1, hp2, hkb, hB, rfl, hR'',
        hGR, h3⟩)))
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hgt
      have hzz : (z ^ (2 * t + (j' + 1)) : PowerSeries F) = z ^ ℓ * z ^ (i + 1) := by
        rw [hi]; ring
      have e3 : psD P.d (psD P.d (psD P.d TT)) =
          z ^ (i + 1) * ((-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r5 ^ 3) * psD P.d S5) +
            z * (Er0 - Er5) := by
        apply mul_left_cancel₀ hzl
        linear_combination PD +
          ((-2 * K.r0 ^ 3) * psD P.d S0 - (-2 * K.r5 ^ 3) * psD P.d S5) * hzz
      have z1 : (0 : F) ^ (i + 1) = 0 := zero_pow (by omega)
      have h := congrArg ev e3
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        PowerSeries.constantCoeff_X, constantCoeff_psD, z1, zero_mul, add_zero, hTG] at h
      have h3 : P.d (P.d (P.d G)) = 0 := by
        apply mul_left_cancel₀ h2F
        linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨K.p, K.k, G, K.h * ev K.dd, w0 / b, b,
        hc0', hb0, hp1, hp2, hkb, hR'', h3, by rw [← hB]; exact hGR⟩))))

/-- **Both end edges maximal, the middle edge of smaller order**, unconditional algebraicity
hypothesis. -/
theorem PathCore.ends_case {P : FlowCoeff C F} {t ℓ δ : ℕ} (hℓ : 0 < ℓ)
    (K : PathCore P (t + ℓ) t (t + ℓ) δ (δ + 3 * ℓ) δ)
    (hvar : ¬(∀ i, P.d (ev (K.pp i)) = 0 ∧ P.d (ev (K.qq i)) = 0))
    (halg : δ = 2 * t → IsAlgebraic (IntermediateField.adjoin C {K.p}) (K.h * ev K.dd)) :
    PathCase P ∨ PathEndsLog P :=
  K.ends_case' hℓ hvar (fun h _ _ _ => halg h)

end

end DimTwoTangent
end Saari.EqualMass
