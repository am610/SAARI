import Saari.EqualMassDimTwo.TangentSeriesTriangleCrit

/-!
# Equal-Mass (`no_dim_two`): the critical isolated triangle (`0 sorry`)

`TriCore.crit_false`: TeX Section 4.12 with `δ = 2m - 3t = 0`, for the divided series system
`TriCore P t 0 0 0` with the angular-momentum bound `∑ (p Dq - q Dp) = O(z^{t+1})`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset Polynomial

section CritMain

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)
local notation "ι" => algebraMap C F

/-- **TeX Section 4.12, `δ = 0`** (Section `sec:d2-tangent-finite-triangle`), from the divided series system and the
angular-momentum bound. -/
theorem TriCore.crit_false [IsAlgClosed C] {P : FlowCoeff C F} {t : ℕ} (K : TriCore P t 0 0 0)
    (hL : ∃ V : PowerSeries F,
      K.pp 0 * psD P.d (K.qq 0) - K.qq 0 * psD P.d (K.pp 0) +
      (K.pp 1 * psD P.d (K.qq 1) - K.qq 1 * psD P.d (K.pp 1)) +
      (K.pp 2 * psD P.d (K.qq 2) - K.qq 2 * psD P.d (K.pp 2)) +
      (K.pp 3 * psD P.d (K.qq 3) - K.qq 3 * psD P.d (K.pp 3)) = z ^ (t + 1) * V)
    (h10 : ev (K.pp 1 - K.pp 0) ≠ 0) (h20 : ev (K.pp 2 - K.pp 0) ≠ 0)
    (h21 : ev (K.pp 2 - K.pp 1) ≠ 0) (hvar : ¬ (∀ i, P.d (ev (K.pp i)) = 0)) : False := by
  obtain ⟨M, Y, hXsum, hMsum, hqA, hqB, hs0, hs1, hs2, hNX, hNM⟩ := K.high_star_ex h10 h20
  have ht := K.ht
  have h3F : (3 : F) ≠ 0 := three_ne_zero_F C
  have h4F : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 4]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have h2c : ι (2⁻¹ : C) * 2 = 1 := by rw [map_inv₀, map_ofNat, inv_mul_cancel₀ h2F]
  have h3' : (3 : F)⁻¹ = ι (3⁻¹ : C) := by rw [map_inv₀, map_ofNat]
  have hpot : ∃ V : PowerSeries F, K.τ 0 + K.τ 1 + K.τ 2 = z * V := by
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have := K.hU
    rw [pow_zero, one_mul, add_zero] at this
    exact ⟨z ^ t' * (PowerSeries.C (algebraMap C F K.U) - (K.ex 0 + K.ex 1 + K.ex 2)), by
      rw [this, show (z ^ t : PowerSeries F) = z * z ^ t' by rw [ht', pow_succ, mul_comm]]
      ring⟩
  have hkin0 := K.crit_kin hXsum hMsum hqA hqB hL
  have hkinS : ∃ V : PowerSeries F, psD P.d (cen K.pp 0) * psD P.d (M 0) +
      psD P.d (cen K.pp 1) * psD P.d (M 1) + psD P.d (cen K.pp 2) * psD P.d (M 2) = z * V := by
    obtain ⟨V, hV⟩ := PowerSeries.X_dvd_iff.mpr (show ev (psD P.d (cen K.pp 0) * psD P.d (M 0) +
      psD P.d (cen K.pp 1) * psD P.d (M 1) + psD P.d (cen K.pp 2) * psD P.d (M 2)) = 0 by
        simp only [map_add, map_mul, constantCoeff_psD]; exact hkin0)
    exact ⟨V, hV⟩
  obtain ⟨S1, hS1, hS1'⟩ : ∃ S : StarCore P 0 0, S.PP = cen K.pp ∧ S.MM = M :=
    ⟨⟨cen K.pp, M, K.τ, hXsum, hMsum, hs0, hs1, hs2, hpot, hNX.starNewton (by omega),
      hNM.starNewton ht⟩, rfl, rfl⟩
  obtain ⟨S2, hS2, hS2'⟩ : ∃ S : StarCore P 0 0, S.PP = M ∧ S.MM = cen K.pp :=
    ⟨⟨M, cen K.pp, K.τ, hMsum, hXsum, by rw [mul_comm (M 0 - M 1)]; exact hs0,
      by rw [mul_comm (M 0 - M 2)]; exact hs1, by rw [mul_comm (M 1 - M 2)]; exact hs2, hpot,
      hNM.starNewton ht, hNX.starNewton (by omega)⟩, rfl, rfl⟩
  obtain ⟨u, c, hu, hc⟩ := S1.centered_const (S1.ratio_const_of_crit (criticalStarExclusion P)
    (by rw [hS1, hS1']; exact hkinS))
  obtain ⟨u', c', hu', hc'⟩ := S2.centered_const (S2.ratio_const_of_crit (criticalStarExclusion P)
    (by rw [hS2, hS2']; obtain ⟨V, hV⟩ := hkinS; exact ⟨V, by rw [← hV]; ring⟩))
  have hcX : ∀ i, ev (cen K.pp i) = algebraMap C F (c i) * u := fun i => by
    have := hc i
    unfold StarCore.Pc at this
    rw [hS1] at this; exact this
  have hcM : ∀ i, ev (M i) = algebraMap C F (c' i) * u' := fun i => by
    have := hc' i
    unfold StarCore.Pc at this
    rw [hS2] at this; exact this
  obtain ⟨ec0, ec1, ec2⟩ := ev_cen K.pp
  have eQ1 : ev (K.qq 1) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hqA
    rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul] at e
    exact e
  have eQ2 : ev (K.qq 2) - ev (K.qq 0) = 0 := by
    have e := congrArg ev hqB
    rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega),
      zero_mul] at e
    exact e
  have hP3dd : P.d (P.d (ev (K.pp 3))) = 0 := by
    have e := congrArg ev (K.hNp 3)
    rw [pow_zero, one_mul, one_mul, constantCoeff_psD, constantCoeff_psD] at e
    rw [e]
    simp only [triForce, map_mul, map_pow, PowerSeries.constantCoeff_X]
    rw [zero_pow (by omega), zero_mul]
  have hQ0dd : P.d (P.d (ev (K.qq 0))) = 0 := by
    have e := congrArg ev (K.hNq 0)
    rw [pow_zero, one_mul, one_mul, triT_one, constantCoeff_psD, constantCoeff_psD] at e
    rw [e]
    simp only [triForce, map_add, map_mul, map_pow, map_sub, PowerSeries.constantCoeff_X]
    rw [eQ1, eQ2, zero_pow (by omega)]
    ring
  have hps := congrArg ev K.hp_sum
  have hqs := congrArg ev K.hq_sum
  have hin := congrArg ev K.hinertia
  simp only [map_add, map_mul, map_zero, map_one] at hps hqs hin
  have h4 : -4 * (ev (K.pp 3) * ev (K.qq 0)) = 1 := by
    linear_combination hin - ev (K.qq 0) * hps - (ev (K.pp 1) - ev (K.pp 3)) * eQ1 -
      (ev (K.pp 2) - ev (K.pp 3)) * eQ2 - ev (K.pp 3) * hqs
  have hP3 : ev (K.pp 3) ≠ 0 := by
    intro h; rw [h, zero_mul, mul_zero] at h4; exact zero_ne_one h4
  have hQ0 : ev (K.qq 0) ≠ 0 := by
    intro h; rw [h, mul_zero, mul_zero] at h4; exact zero_ne_one h4
  have hPQ : ev (K.pp 3) * ev (K.qq 0) = algebraMap C F (-(4 : C)⁻¹) := by
    rw [map_neg, map_inv₀, map_ofNat, eq_neg_iff_add_eq_zero]
    apply mul_left_cancel₀ h4F
    rw [mul_add, mul_inv_cancel₀ h4F, mul_zero]
    linear_combination (-1 : F) * h4
  have dP3 : P.d (ev (K.pp 3)) = 0 :=
    const_of_affine_mul_const P.d hQ0 hP3dd hQ0dd (by rw [hPQ, P.d.map_algebraMap])
  have dQ0 : P.d (ev (K.qq 0)) = 0 :=
    const_of_affine_mul_const P.d hP3 hQ0dd hP3dd (by rw [mul_comm, hPQ, P.d.map_algebraMap])
  obtain ⟨π0, hπ0⟩ := P.const _ dP3
  obtain ⟨κ, hκ⟩ := P.const _ dQ0
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hκ; exact hQ0 hκ.symm
  have hX0 : ev (K.pp 0) = algebraMap C F (c 0) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 0 - ec0
  have hX1 : ev (K.pp 1) = algebraMap C F (c 1) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 1 - ec1
  have hX2 : ev (K.pp 2) = algebraMap C F (c 2) * u - 3⁻¹ * ev (K.pp 3) := by
    linear_combination hcX 2 - ec2
  have c01 : c 0 ≠ c 1 := fun h => h10 (by rw [map_sub, hX1, hX0, h, sub_self])
  have c02 : c 0 ≠ c 2 := fun h => h20 (by rw [map_sub, hX2, hX0, h, sub_self])
  have c12 : c 1 ≠ c 2 := fun h => h21 (by rw [map_sub, hX2, hX1, h, sub_self])
  have hdu : P.d u ≠ 0 := by
    intro h0
    apply hvar
    obtain ⟨b', hb'⟩ := P.const u h0
    intro i
    fin_cases i
    · show P.d (ev (K.pp 0)) = 0
      rw [hX0, ← hb', ← hπ0, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · show P.d (ev (K.pp 1)) = 0
      rw [hX1, ← hb', ← hπ0, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · show P.d (ev (K.pp 2)) = 0
      rw [hX2, ← hb', ← hπ0, h3', ← map_mul, ← map_mul, ← map_sub, P.d.map_algebraMap]
    · exact dP3
  have evs0 := congrArg ev hs0
  have evs1 := congrArg ev hs1
  have evs2 := congrArg ev hs2
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, map_one] at evs0 evs1 evs2
  have c01' : c' 0 ≠ c' 1 := fun h => by
    rw [hcM 0, hcM 1, h, sub_self, mul_zero, mul_zero] at evs0; exact zero_ne_one evs0
  have c02' : c' 0 ≠ c' 2 := fun h => by
    rw [hcM 0, hcM 2, h, sub_self, mul_zero, mul_zero] at evs1; exact zero_ne_one evs1
  have c12' : c' 1 ≠ c' 2 := fun h => by
    rw [hcM 1, hcM 2, h, sub_self, mul_zero, mul_zero] at evs2; exact zero_ne_one evs2
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((4 : C) / 3) (n := 2) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hw2 : algebraMap C F w ^ 2 = 4 / 3 := by
    rw [← map_pow, hw, map_div₀, map_ofNat, map_ofNat]
  have hQd : ∀ i : Fin 3, ev (K.qq 3) - ev (K.qq 0) = -4 * ev (K.qq 0) := fun _ => by
    linear_combination hqs - eQ1 - eQ2
  have hp : ∀ i, algebraMap C F w * algebraMap C F (4 * κ * c i / w) =
      4 * ev (K.qq 0) * algebraMap C F (c i) := fun i => by
    rw [← map_mul, ← hκ, show w * (4 * κ * c i / w) = 4 * κ * c i by field_simp, map_mul,
      map_mul, map_ofNat]
  have hex0 := congrArg ev K.hex0
  have hex1 := congrArg ev K.hex1
  have hex2 := congrArg ev K.hex2
  rw [map_mul, map_pow, map_mul, map_sub, map_sub, map_one] at hex0 hex1 hex2
  have hρ : ∀ i, ((ev (K.ex i))⁻¹) ^ 2 = ι w * (ι w + u * ι (4 * κ * c i / w)) := by
    refine fin3_forall ?_ ?_ ?_
    · rw [inv_sq_eq' hex0]
      exact ext_sq' h3F (hQd 0) hX0 h4 hw2 (hp 0)
    · rw [inv_sq_eq' hex1]
      exact ext_sq' h3F (by linear_combination hQd 0 - eQ1) hX1 h4 hw2 (hp 1)
    · rw [inv_sq_eq' hex2]
      exact ext_sq' h3F (by linear_combination hQd 0 - eQ2) hX2 h4 hw2 (hp 2)
  have hex_ne : ∀ l, ev (K.ex l) ≠ 0 := by
    refine fin3_forall ?_ ?_ ?_
    · intro h; rw [h, zero_pow two_ne_zero, zero_mul] at hex0; exact zero_ne_one hex0
    · intro h; rw [h, zero_pow two_ne_zero, zero_mul] at hex1; exact zero_ne_one hex1
    · intro h; rw [h, zero_pow two_ne_zero, zero_mul] at hex2; exact zero_ne_one hex2
  -- the constants of the closed form
  have hcsum : c 0 + c 1 + c 2 = 0 := by
    have e := congrArg ev hXsum
    simp only [map_add, map_zero] at e
    rw [hcX 0, hcX 1, hcX 2] at e
    have h' : ι (c 0 + c 1 + c 2) * u = 0 := by
      simp only [map_add]; linear_combination e
    exact (_root_.map_eq_zero _).mp ((mul_eq_zero.mp h').resolve_right hu)
  have hcsum' : c' 0 + c' 1 + c' 2 = 0 := by
    have e := congrArg ev hMsum
    simp only [map_add, map_zero] at e
    rw [hcM 0, hcM 1, hcM 2] at e
    have h' : ι (c' 0 + c' 1 + c' 2) * u' = 0 := by
      simp only [map_add]; linear_combination e
    exact (_root_.map_eq_zero _).mp ((mul_eq_zero.mp h').resolve_right hu')
  obtain ⟨p, hp_def⟩ : ∃ p : Fin 3 → C, p = fun i => 4 * κ * c i / w := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : Fin 3 → C, q = fun i => c' i * w / (4 * κ) := ⟨_, rfl⟩
  have hpi : ∀ i, p i = 4 * κ * c i / w := fun i => by rw [hp_def]
  have hqi : ∀ i, q i = c' i * w / (4 * κ) := fun i => by rw [hq_def]
  have hpsum : p 0 + p 1 + p 2 = 0 := by
    have : p 0 + p 1 + p 2 = 4 * κ * (c 0 + c 1 + c 2) / w := by rw [hpi, hpi, hpi]; ring
    rw [this, hcsum, mul_zero, zero_div]
  have hqsum : q 0 + q 1 + q 2 = 0 := by
    have : q 0 + q 1 + q 2 = (c' 0 + c' 1 + c' 2) * w / (4 * κ) := by rw [hqi, hqi, hqi]; ring
    rw [this, hcsum', zero_mul, zero_div]
  have hpq : ∀ i j, (p i - p j) * (q i - q j) = (c i - c j) * (c' i - c' j) := fun i j => by
    rw [hpi, hpi, hqi, hqi]; field_simp
  have hιpq : ∀ i j, ι ((p i - p j) * (q i - q j)) =
      (ι (c i) - ι (c j)) * (ι (c' i) - ι (c' j)) := fun i j => by
    rw [hpq, map_mul, map_sub, map_sub]
  have hpinj : Function.Injective p := by
    intro i j h
    rw [hpi, hpi] at h
    have h' : 4 * κ * c i = 4 * κ * c j := by
      have := congrArg (fun x => x * w) h
      simpa [div_mul_cancel₀ _ hw0] using this
    exact inj3 c01 c02 c12 (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : C) ≠ 0) hκ0) h')
  obtain ⟨γ01, h01⟩ := IsAlgClosed.exists_pow_nat_eq ((p 0 - p 1) * (q 0 - q 1)) (n := 2)
    (by norm_num)
  have n01 : γ01 ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, hpq] at h01
    rcases mul_eq_zero.mp h01.symm with h | h
    · exact c01 (sub_eq_zero.mp h)
    · exact c01' (sub_eq_zero.mp h)
  have hτ0n := K.hτ_unit 0
  have hτ1n := K.hτ_unit 1
  have hτ2n := K.hτ_unit 2
  obtain ⟨uT, huT⟩ : ∃ uT : F, uT = (ev (K.τ 0) * ι γ01)⁻¹ := ⟨_, rfl⟩
  have hγ01F : ι γ01 ≠ 0 := (_root_.map_ne_zero _).mpr n01
  have huT0 : uT ≠ 0 := by rw [huT]; exact inv_ne_zero (mul_ne_zero hτ0n hγ01F)
  have t0 : ev (K.τ 0) * (ι γ01 * uT) = 1 := by
    rw [huT]; field_simp
  have A01 : ι γ01 ^ 2 = (ι (c 0) - ι (c 1)) * (ι (c' 0) - ι (c' 1)) := by
    rw [← map_pow, h01, hιpq]
  have huu : uT ^ 2 = u * u' := by
    have e : ev (K.τ 0) ^ 2 * (ι γ01 ^ 2 * (u * u')) = 1 := by
      rw [A01]; rw [hcX 0, hcX 1, hcM 0, hcM 1] at evs0; linear_combination evs0
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hτ0n) (pow_ne_zero 2 hγ01F))
    linear_combination (ev (K.τ 0) * (ι γ01 * uT) + 1) * t0 - e
  obtain ⟨γ02, e02, h02⟩ := const_of_sq_const (x := (ev (K.τ 1) * uT)⁻¹)
    (a := (p 0 - p 2) * (q 0 - q 2)) (inv_sq_eq' (by
      rw [hιpq, mul_pow, huu]; rw [hcX 0, hcX 2, hcM 0, hcM 2] at evs1; linear_combination evs1))
  have t1 : ev (K.τ 1) * (ι γ02 * uT) = 1 := by
    rw [← e02]; field_simp
  have n02 : γ02 ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, mul_zero] at t1; exact zero_ne_one t1
  obtain ⟨γ12, e12, h12⟩ := const_of_sq_const (x := (ev (K.τ 2) * uT)⁻¹)
    (a := (p 1 - p 2) * (q 1 - q 2)) (inv_sq_eq' (by
      rw [hιpq, mul_pow, huu]; rw [hcX 1, hcX 2, hcM 1, hcM 2] at evs2; linear_combination evs2))
  have t2 : ev (K.τ 2) * (ι γ12 * uT) = 1 := by
    rw [← e12]; field_simp
  have n12 : γ12 ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, mul_zero] at t2; exact zero_ne_one t2
  have hγ02F : ι γ02 ≠ 0 := (_root_.map_ne_zero _).mpr n02
  have hγ12F : ι γ12 ≠ 0 := (_root_.map_ne_zero _).mpr n12
  have hs0e : ev (K.τ 0) = ι γ01⁻¹ * uT⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left t0, mul_inv, map_inv₀]
  have hs1e : ev (K.τ 1) = ι γ02⁻¹ * uT⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left t1, mul_inv, map_inv₀]
  have hs2e : ev (K.τ 2) = ι γ12⁻¹ * uT⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left t2, mul_inv, map_inv₀]
  have hrec : γ01⁻¹ + γ02⁻¹ + γ12⁻¹ = 0 := by
    obtain ⟨V, hV⟩ := hpot
    have e := congrArg ev hV
    simp only [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul] at e
    rw [hs0e, hs1e, hs2e] at e
    have h' : ι (γ01⁻¹ + γ02⁻¹ + γ12⁻¹) * uT⁻¹ = 0 := by
      simp only [map_add]; linear_combination e
    exact (_root_.map_eq_zero _).mp ((mul_eq_zero.mp h').resolve_right (inv_ne_zero huT0))
  obtain ⟨E, hEdef⟩ : ∃ E : F, E = uT⁻¹ ^ 3 := ⟨_, rfl⟩
  have hE : E * uT ^ 3 = 1 := by rw [hEdef, ← mul_pow, inv_mul_cancel₀ huT0, one_pow]
  have hc0e : ev (K.τ 0) ^ 3 = ι (γ01 ^ 3)⁻¹ * E := by
    rw [hs0e, hEdef, mul_pow, map_inv₀, map_inv₀, map_pow, inv_pow]
  have hc1e : ev (K.τ 1) ^ 3 = ι (γ02 ^ 3)⁻¹ * E := by
    rw [hs1e, hEdef, mul_pow, map_inv₀, map_inv₀, map_pow, inv_pow]
  have hc2e : ev (K.τ 2) ^ 3 = ι (γ12 ^ 3)⁻¹ * E := by
    rw [hs2e, hEdef, mul_pow, map_inv₀, map_inv₀, map_pow, inv_pow]
  obtain ⟨nx0, nx1, nx2⟩ := (hNX.starNewton (by omega : 0 < 3 * t)).ev_crit
  obtain ⟨nm0, nm1, nm2⟩ := (hNM.starNewton ht).ev_crit
  simp only [hcX, hcM, hc0e, hc1e, hc2e, d_const_mul] at nx0 nx1 nx2 nm0 nm1 nm2
  have hNP : ∀ i, P.d (P.d u) * ι (p i) =
      ι (-1) * E * u * ι (triF (γ01 ^ 3)⁻¹ (γ02 ^ 3)⁻¹ (γ12 ^ 3)⁻¹ p i) := by
    refine fin3_forall ?_ ?_ ?_
    · show _ = ι (-1) * E * u * ι ((p 0 - p 1) * (γ01 ^ 3)⁻¹ + (p 0 - p 2) * (γ02 ^ 3)⁻¹)
      rw [hpi 0, hpi 1, hpi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (4 * ι κ / ι w) * nx0
    · show _ = ι (-1) * E * u * ι ((p 1 - p 0) * (γ01 ^ 3)⁻¹ + (p 1 - p 2) * (γ12 ^ 3)⁻¹)
      rw [hpi 0, hpi 1, hpi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (4 * ι κ / ι w) * nx1
    · show _ = ι (-1) * E * u * ι ((p 2 - p 0) * (γ02 ^ 3)⁻¹ + (p 2 - p 1) * (γ12 ^ 3)⁻¹)
      rw [hpi 0, hpi 1, hpi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (4 * ι κ / ι w) * nx2
  have hNM' : ∀ i, P.d (P.d u') * ι (q i) =
      ι (-1) * E * u' * ι (triF (γ01 ^ 3)⁻¹ (γ02 ^ 3)⁻¹ (γ12 ^ 3)⁻¹ q i) := by
    refine fin3_forall ?_ ?_ ?_
    · show _ = ι (-1) * E * u' * ι ((q 0 - q 1) * (γ01 ^ 3)⁻¹ + (q 0 - q 2) * (γ02 ^ 3)⁻¹)
      rw [hqi 0, hqi 1, hqi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (ι w / (4 * ι κ)) * nm0
    · show _ = ι (-1) * E * u' * ι ((q 1 - q 0) * (γ01 ^ 3)⁻¹ + (q 1 - q 2) * (γ12 ^ 3)⁻¹)
      rw [hqi 0, hqi 1, hqi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (ι w / (4 * ι κ)) * nm1
    · show _ = ι (-1) * E * u' * ι ((q 2 - q 0) * (γ02 ^ 3)⁻¹ + (q 2 - q 1) * (γ12 ^ 3)⁻¹)
      rw [hqi 0, hqi 1, hqi 2]
      simp only [map_mul, map_sub, map_add, map_div₀, map_neg, map_one, map_ofNat]
      linear_combination (ι w / (4 * ι κ)) * nm2
  -- eigen-relations and constants (as in `triangle_critical`)
  have hγm : (-1 : C) ≠ 0 := by norm_num
  have hE0 : E ≠ 0 := by rintro rfl; simp at hE
  have hpx : ∃ i, p i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon 0, hcon 1, sub_zero, zero_mul] at h01
    exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  have hqx : ∃ i, q i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon 0, hcon 1, sub_zero, mul_zero] at h01
    exact n01 (pow_eq_zero_iff two_ne_zero |>.mp h01)
  obtain ⟨lp, hlp, hh⟩ := eigen_of_newton P hγm hE0 hu hpx hNP
  obtain ⟨lq, hlq, hk⟩ := eigen_of_newton P hγm hE0 hu' hqx hNM'
  have eP : triN (γ01 ^ 3)⁻¹ (γ02 ^ 3)⁻¹ (γ12 ^ 3)⁻¹ (p 0) (p 1) (p 2) =
      (lp * p 0, lp * p 1, lp * p 2) := by
    have a0 := hlp 0
    have a1 := hlp 1
    have a2 := hlp 2
    simp only [triF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2
    exact Prod.ext a0 (Prod.ext a1 a2)
  have eQ : triN (γ01 ^ 3)⁻¹ (γ02 ^ 3)⁻¹ (γ12 ^ 3)⁻¹ (q 0) (q 1) (q 2) =
      (lq * q 0, lq * q 1, lq * q 2) := by
    have a0 := hlq 0
    have a1 := hlq 1
    have a2 := hlq 2
    simp only [triF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2
    exact Prod.ext a0 (Prod.ext a1 a2)
  obtain ⟨hlpq, hlp0, ⟨z0, z1, z2⟩, -⟩ :=
    critical_triangle_constants hpsum hqsum h01 h02 h12 n01 n02 n12 hrec eP eQ
  have hp0 : ∀ i, p i ≠ 0 := fin3_forall z0 z1 z2
  rw [← hlpq] at hk
  have hρ' : ∀ i, ((ev (K.ex i))⁻¹) ^ 2 = ι w * (ι w + u * ι (p i)) := fun i => by
    rw [hpi]; exact hρ i
  refine triangle_delta_zero P (mul_ne_zero hγm hlp0) hw0 hpinj hp0 huu hE hh hk hdu
    (fun i => (ev (K.ex i))⁻¹) hρ' K.U ?_
  -- the continuation statement: a regular target point is impossible (pole argument)
  rintro c0 ⟨s, hs⟩ ⟨V, hCV, hhc, hVu, hVdh⟩
  exfalso
  have hc0 : c0 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hs
    exact hw0 (by simpa using hs.symm)
  have hρ2 : ∀ l, ((ev (K.ex l))⁻¹) ^ 2 =
      ι (w * p l) * (u - ι c0) + ι (w * (w + c0 * p l)) := fun l => by
    rw [hρ' l]; simp only [map_mul, map_add]; ring
  have h1e : ∀ l, ev (K.ex l) ^ 2 * (ι (w * p l) * (u - ι c0) + ι (w * (w + c0 * p l))) = 1 :=
    fun l => by
      rw [← hρ2 l, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (hex_ne l))]
  have hde : ∀ l, P.d (ev (K.ex l)) =
      -(ι (2⁻¹ : C)) * ev (K.ex l) ^ 3 * ι (w * p l) * P.d u := fun l => by
    have e1 := congrArg P.d (h1e l)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, Derivation.map_algebraMap,
      Derivation.map_one_eq_zero, pow_two] at e1
    linear_combination ι (2⁻¹ : C) * (ev (K.ex l) * e1 - 2 * P.d (ev (K.ex l)) * h1e l) -
      P.d (ev (K.ex l)) * h2c
  obtain ⟨ω, hω⟩ := P.const (u * P.d u' - u' * P.d u) (by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    rw [hh, hk]; ring)
  -- the differential ring
  obtain ⟨Sgen, hSgen⟩ : ∃ S : Set F, S = {u, u⁻¹, uT, uT⁻¹, P.d u, (P.d u)⁻¹} ∪
      ((fun l => ev (K.ex l)) '' {l | l ≠ s} ∪ (fun l => (ev (K.ex l))⁻¹) '' {l | l ≠ s}) :=
    ⟨_, rfl⟩
  have hfin : Sgen.Finite := by
    rw [hSgen]
    exact (Set.toFinite _).union (((Set.toFinite _).image _).union ((Set.toFinite _).image _))
  obtain ⟨O, hOdef⟩ : ∃ O : Subalgebra C F, O = Algebra.adjoin C Sgen := ⟨_, rfl⟩
  have : IsNoetherianRing O := by rw [hOdef]; exact isNoetherianRing_adjoin_finite Sgen hfin
  have gen : ∀ x ∈ Sgen, x ∈ O := fun x hx => by rw [hOdef]; exact Algebra.subset_adjoin hx
  have huO : u ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have huiO : u⁻¹ ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have huTO : uT ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have huTiO : uT⁻¹ ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have hduO : P.d u ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have hduiO : (P.d u)⁻¹ ∈ O := gen _ (by rw [hSgen]; exact Or.inl (by simp))
  have heO : ∀ l, l ≠ s → ev (K.ex l) ∈ O := fun l hl =>
    gen _ (by rw [hSgen]; exact Or.inr (Or.inl ⟨l, hl, rfl⟩))
  have heiO : ∀ l, l ≠ s → (ev (K.ex l))⁻¹ ∈ O := fun l hl =>
    gen _ (by rw [hSgen]; exact Or.inr (Or.inr ⟨l, hl, rfl⟩))
  have hιO : ∀ a : C, ι a ∈ O := O.algebraMap_mem
  have hu'O : u' ∈ O := by
    have : u' = uT ^ 2 * u⁻¹ := by rw [huu]; field_simp
    rw [this]; exact O.mul_mem (pow_mem huTO 2) huiO
  have hdu'O : P.d u' ∈ O := by
    have : P.d u' = (ι ω + u' * P.d u) * u⁻¹ := by
      rw [hω, eq_mul_inv_iff_mul_eq₀ hu]; ring
    rw [this]; exact O.mul_mem (O.add_mem (hιO _) (O.mul_mem hu'O hduO)) huiO
  have hEO : E ∈ O := by rw [hEdef]; exact pow_mem huTiO 3
  have hdduO : P.d (P.d u) ∈ O := by
    rw [hh]; exact O.mul_mem (O.mul_mem (hιO _) hEO) huO
  have hduTO : P.d uT ∈ O := by
    have e := congrArg P.d huu
    rw [pow_two, Derivation.leibniz, Derivation.leibniz] at e
    simp only [smul_eq_mul] at e
    have : P.d uT = ι (2⁻¹ : C) * uT⁻¹ * (u * P.d u' + u' * P.d u) := by
      have hi : uT⁻¹ * uT = 1 := inv_mul_cancel₀ huT0
      linear_combination (ι (2⁻¹ : C) * uT⁻¹) * e - (P.d uT * (uT⁻¹ * uT)) * h2c -
        P.d uT * hi
    rw [this]
    exact O.mul_mem (O.mul_mem (hιO _) huTiO)
      (O.add_mem (O.mul_mem huO hdu'O) (O.mul_mem hu'O hduO))
  have hdeO : ∀ l, l ≠ s → P.d (ev (K.ex l)) ∈ O := fun l hl => by
    rw [hde l]
    exact O.mul_mem (O.mul_mem (O.mul_mem (O.neg_mem (hιO _)) (pow_mem (heO l hl) 3)) (hιO _))
      hduO
  have hOd : ∀ x ∈ O, P.d x ∈ O := by
    rw [hOdef]
    refine adjoin_deriv_stable P.d Sgen ?_
    rw [← hOdef]
    intro x hx
    rw [hSgen] at hx
    rcases hx with hx | hx | hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hduO
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        exact O.mul_mem (O.neg_mem (pow_mem huiO 2)) hduO
      · exact hduTO
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        exact O.mul_mem (O.neg_mem (pow_mem huTiO 2)) hduTO
      · exact hdduO
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        exact O.mul_mem (O.neg_mem (pow_mem hduiO 2)) hdduO
    · obtain ⟨l, hl, rfl⟩ := hx
      exact hdeO l hl
    · obtain ⟨l, hl, rfl⟩ := hx
      show P.d ((ev (K.ex l))⁻¹) ∈ O
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact O.mul_mem (O.neg_mem (pow_mem (heiO l hl) 2)) (hdeO l hl)
  -- `O` lies in the valuation ring
  have hvc : V.valuation (ι c0) = 1 := val_const_eq_one V hCV hc0
  have hvu : V.valuation u = 1 := by
    have := Valuation.map_add_eq_of_lt_right V.valuation (x := u - ι c0) (y := ι c0)
      (by rw [hvc]; exact hhc)
    rwa [sub_add_cancel, hvc] at this
  have hve : ∀ l, l ≠ s → V.valuation (ev (K.ex l)) = 1 := by
    intro l hl
    have hne : w * (w + c0 * p l) ≠ 0 := by
      refine mul_ne_zero hw0 ?_
      intro h0
      apply hl; apply hpinj
      have : c0 * (p l - p s) = 0 := by linear_combination h0 - hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc0)
    have h1 := val_const_eq_one V hCV hne
    have hsmall : V.valuation (ι (w * p l) * (u - ι c0)) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' ((V.valuation_le_one_iff _).mpr (hCV _)) le_rfl)
        (by rw [one_mul]; exact hhc)
    have h2 : V.valuation (((ev (K.ex l))⁻¹) ^ 2) = 1 := by
      rw [hρ2 l, ← h1]
      exact Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact hsmall)
    rw [map_pow, map_inv₀] at h2
    exact inv_eq_one.mp ((pow_eq_one_iff.mp h2).resolve_right two_ne_zero)
  obtain ⟨Vs, hVs⟩ : ∃ Vs : Subalgebra C F, ∀ x, x ∈ Vs ↔ x ∈ V :=
    ⟨{ V.toSubring with algebraMap_mem' := hCV }, fun x => Iff.rfl⟩
  have hOV : ∀ x ∈ O, x ∈ V := by
    intro x hx
    rw [hOdef] at hx
    refine (hVs x).mp (Algebra.adjoin_le (S := Vs) ?_ hx)
    intro g hg
    rw [hSgen] at hg
    refine (hVs g).mpr ?_
    rcases hg with hg | hg | hg
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (val_one_mem V hvu).1
      · exact (val_one_mem V hvu).2
      · exact (val_one_mem V hVu).1
      · exact (val_one_mem V hVu).2
      · exact (val_one_mem V hVdh).1
      · exact (val_one_mem V hVdh).2
    · obtain ⟨l, hl, rfl⟩ := hg
      exact (val_one_mem V (hve l hl)).1
    · obtain ⟨l, hl, rfl⟩ := hg
      exact (val_one_mem V (hve l hl)).2
  have hπ0' : u - ι c0 ≠ 0 := by
    intro h; apply hdu; rw [sub_eq_zero.mp h]; exact P.d_algebraMap _
  have hπu : (u - ι c0)⁻¹ ∉ O := by
    intro h
    have h1 := (V.valuation_le_one_iff _).mpr (hOV _ h)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.mpr ((one_lt_inv₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff _).mpr hπ0'))).mpr hhc))
  have hγπ : (P.d u)⁻¹ * P.d (u - ι c0) = 1 := by
    rw [map_sub, P.d_algebraMap, sub_zero, inv_mul_cancel₀ hdu]
  have hz : w * (w + c0 * p s) = 0 := by rw [hs]; ring
  have h1s : ev (K.ex s) ^ 2 * (ι (w * p s) * (u - ι c0)) = 1 := by
    have := h1e s
    rwa [hz, map_zero, add_zero] at this
  have hdy : 2 * ((u - ι c0) * (P.d u)⁻¹ * P.d (ev (K.ex s))) = -ev (K.ex s) := by
    have hdd : (P.d u)⁻¹ * P.d u = 1 := inv_mul_cancel₀ hdu
    rw [hde s]
    linear_combination (-ev (K.ex s) * (((P.d u)⁻¹ * P.d u) *
      (ev (K.ex s) ^ 2 * (ι (w * p s) * (u - ι c0))))) * h2c -
      ev (K.ex s) * (ev (K.ex s) ^ 2 * (ι (w * p s) * (u - ι c0))) * hdd - ev (K.ex s) * h1s
  -- the exterior force at order `t`
  obtain ⟨q4, hq4⟩ : ∃ q4 : F, q4 = ι (-4 * κ) := ⟨_, rfl⟩
  have hq4O : q4 ∈ O := by rw [hq4]; exact hιO _
  have hD0 : ev (K.qq 3) - ev (K.qq 0) = q4 := by
    rw [hq4, map_mul, map_neg, map_ofNat, hκ]; exact hQd 0
  have hD1 : ev (K.qq 3) - ev (K.qq 1) = q4 := by linear_combination hD0 - eQ1
  have hD2 : ev (K.qq 3) - ev (K.qq 2) = q4 := by linear_combination hD0 - eQ2
  have hYev : ∀ i, ev (extY K.ex K.qq i) = ι (3⁻¹ : C) * q4 *
      (3 * ev (K.ex i) ^ 3 - (ev (K.ex 0) ^ 3 + ev (K.ex 1) ^ 3 + ev (K.ex 2) ^ 3)) := by
    rw [← h3']
    refine fin3_forall ?_ ?_ ?_
    · simp only [extY, vec3, map_mul, map_sub, map_add, map_pow, PowerSeries.constantCoeff_C,
        map_ofNat]
      linear_combination (3 : F)⁻¹ * (3 * ev (K.ex 0) ^ 3 * hD0 - ev (K.ex 0) ^ 3 * hD0 -
        ev (K.ex 1) ^ 3 * hD1 - ev (K.ex 2) ^ 3 * hD2)
    · simp only [extY, vec3, map_mul, map_sub, map_add, map_pow, PowerSeries.constantCoeff_C,
        map_ofNat]
      linear_combination (3 : F)⁻¹ * (3 * ev (K.ex 1) ^ 3 * hD1 - ev (K.ex 0) ^ 3 * hD0 -
        ev (K.ex 1) ^ 3 * hD1 - ev (K.ex 2) ^ 3 * hD2)
    · simp only [extY, vec3, map_mul, map_sub, map_add, map_pow, PowerSeries.constantCoeff_C,
        map_ofNat]
      linear_combination (3 : F)⁻¹ * (3 * ev (K.ex 2) ^ 3 * hD2 - ev (K.ex 0) ^ 3 * hD0 -
        ev (K.ex 1) ^ 3 * hD1 - ev (K.ex 2) ^ 3 * hD2)
  have hpiece : ∀ l, ∃ a ∈ O, ∃ o ∈ O,
      (u - ι c0) * ev (K.ex l) ^ 3 = a * ev (K.ex s) + (u - ι c0) * o := by
    intro l
    by_cases hl : l = s
    · subst hl
      have hAinv : ι (w * p l)⁻¹ * ι (w * p l) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hw0 (hp0 l)), map_one]
      refine ⟨ι (w * p l)⁻¹, hιO _, 0, O.zero_mem, ?_⟩
      linear_combination (ι (w * p l)⁻¹ * ev (K.ex l)) * h1s -
        ((u - ι c0) * ev (K.ex l) ^ 3) * hAinv
    · exact ⟨0, O.zero_mem, ev (K.ex l) ^ 3, pow_mem (heO l hl) 3, by rw [zero_mul, zero_add]⟩
  choose aL haL oL hoL ePiece using hpiece
  have h3O : (3 : F) ∈ O := by rw [← map_ofNat ι 3]; exact hιO 3
  have hY' : ∀ i, ∃ a ∈ O, ∃ o ∈ O,
      (u - ι c0) * ev (extY K.ex K.qq i) = a * ev (K.ex s) + (u - ι c0) * o := by
    intro i
    rw [hYev i]
    refine ⟨ι (3⁻¹ : C) * q4 * (3 * aL i - (aL 0 + aL 1 + aL 2)),
      O.mul_mem (O.mul_mem (hιO _) hq4O) (O.sub_mem (O.mul_mem h3O (haL i))
        (O.add_mem (O.add_mem (haL 0) (haL 1)) (haL 2))),
      ι (3⁻¹ : C) * q4 * (3 * oL i - (oL 0 + oL 1 + oL 2)),
      O.mul_mem (O.mul_mem (hιO _) hq4O) (O.sub_mem (O.mul_mem h3O (hoL i))
        (O.add_mem (O.add_mem (hoL 0) (hoL 1)) (hoL 2))), ?_⟩
    linear_combination ι (3⁻¹ : C) * q4 *
      (3 * ePiece i - ePiece 0 - ePiece 1 - ePiece 2)
  -- the exterior reciprocal is the order-`t` coefficient of the interior reciprocal sum
  have hsum : ∀ s' : Fin 3, ∑ l, (if l = s' then (0 : F) else ev (K.ex l)) =
      ev (K.ex 0) + ev (K.ex 1) + ev (K.ex 2) - ev (K.ex s') := by
    intro s'
    fin_cases s' <;> simp [Fin.sum_univ_three] <;> ring
  have hy : ∃ o ∈ O, ev (K.ex s) = o - PowerSeries.coeff t (K.τ 0 + K.τ 1 + K.τ 2) := by
    have e := congrArg (PowerSeries.coeff t) K.hU
    rw [pow_zero, one_mul, add_zero, PowerSeries.coeff_X_pow_mul'] at e
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_sub, map_add, PowerSeries.constantCoeff_C] at e
    refine ⟨ι K.U - ∑ l, (if l = s then (0 : F) else ev (K.ex l)),
      O.sub_mem (hιO _) (O.sum_mem fun l _ => by
        split_ifs with h
        · exact O.zero_mem
        · exact heO l h), ?_⟩
    rw [map_add, map_add, e, hsum]; ring
  have hX0O : ∀ i, ev (cen K.pp i) ∈ O := fun i => by
    rw [hcX i]; exact O.mul_mem (hιO _) huO
  have hM0O : ∀ i, ev (M i) ∈ O := fun i => by
    rw [hcM i]; exact O.mul_mem (hιO _) hu'O
  have hτ0O : ∀ i, ev (K.τ i) ∈ O := by
    refine fin3_forall ?_ ?_ ?_
    · rw [hs0e]; exact O.mul_mem (hιO _) huTiO
    · rw [hs1e]; exact O.mul_mem (hιO _) huTiO
    · rw [hs2e]; exact O.mul_mem (hιO _) huTiO
  exact crit_pole_false O hOd ht hNX hNM hs0 hs1 hs2 hX0O hM0O hτ0O
    (O.sub_mem huO (hιO c0)) hπu hduiO hγπ (hex_ne s) hdy hY' hy

end CritMain

end DimTwoTangent
end Saari.EqualMass
