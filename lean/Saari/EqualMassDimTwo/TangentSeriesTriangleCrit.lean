import Saari.EqualMassDimTwo.TangentSeriesTriangleCritPole
import Saari.EqualMassDimTwo.TangentCriticalStar

/-!
# Equal-Mass (`no_dim_two`, D2.6): TeX Section 4.12 with `δ = 0` (`0 sorry`)

The critical isolated triangle (`TriCore P t 0 0 0`), with the angular-momentum bound that the
flow-box model supplies (`∑ (p Dq - q Dp) = O(z^{t+1})`):

* `TriCore.kinetic_crit`: Lagrange-Jacobi, `∑ Dp_i Dq_i = z^{3t} U`;
* `TriCore.crit_kin`: the divided centred triangle has zero leading kinetic product;
* `TriCore.crit_false`: Section 4.10 (`criticalStarExclusion`) gives constant ratios, the closed
  form `triangle_critical` reduces to its continuation statement, which is proved by the pole
  argument `crit_pole_false`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset Polynomial

section Crit

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)
local notation "ι" => algebraMap C F

/-- the exterior forces on the centred triangle. -/
noncomputable def extY (ex : Fin 3 → PowerSeries F) (x : Fin 4 → PowerSeries F) :
    Fin 3 → PowerSeries F :=
  vec3
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 0 ^ 3 * (x 3 - x 0)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))))
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 1 ^ 3 * (x 3 - x 1)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))))
    (PowerSeries.C (3⁻¹ : F) * (3 * (ex 2 ^ 3 * (x 3 - x 2)) -
      (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))))

/-- `center_newton` with its explicit exterior remainder. -/
theorem center_newton_ex (d : Derivation C F F) {x : Fin 4 → PowerSeries F}
    {X τ ex : Fin 3 → PowerSeries F} {k r b : ℕ}
    (hN : ∀ i, psD d (psD d (x i)) = z ^ b * triForce τ ex (z ^ (k + r)) x i)
    (h0 : (x 0 - x 1) + (x 0 - x 2) = z ^ k * (X 0 + X 0 + X 0))
    (hA : x 1 - x 0 = z ^ k * (X 1 - X 0)) (hB : x 2 - x 0 = z ^ k * (X 2 - X 0)) :
    StarNewtonEx d b r τ X (extY ex x) := by
  have hc3 := c3_mul C (F := F)
  have h3 : (3 : PowerSeries F) ≠ 0 := fun h => by
    rw [h, mul_zero] at hc3; exact zero_ne_one hc3
  have hz : (z ^ k : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have h1 : (x 1 - x 0) + (x 1 - x 2) = z ^ k * (X 1 + X 1 + X 1) := by
    linear_combination h0 + 3 * hA
  have h2 : (x 2 - x 0) + (x 2 - x 1) = z ^ k * (X 2 + X 2 + X 2) := by
    linear_combination h0 + 3 * hB
  have E0 := congrArg (fun f => psD d (psD d f)) h0
  have E1 := congrArg (fun f => psD d (psD d f)) h1
  have E2 := congrArg (fun f => psD d (psD d f)) h2
  simp only [map_add, map_sub, psD_X_pow_mul, hN, triForce] at E0 E1 E2
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [extY, vec3]
    linear_combination (-1 : PowerSeries F) * E0 + z ^ b * 3 * τ 0 ^ 3 * hA +
      z ^ b * 3 * τ 1 ^ 3 * hB - z ^ b * z ^ k * z ^ r * (3 * (ex 0 ^ 3 * (x 3 - x 0)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [extY, vec3]
    linear_combination (-1 : PowerSeries F) * E1 - z ^ b * 3 * τ 0 ^ 3 * hA +
      z ^ b * 3 * τ 2 ^ 3 * (hB - hA) - z ^ b * z ^ k * z ^ r * (3 * (ex 1 ^ 3 * (x 3 - x 1)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3
  · apply mul_left_cancel₀ (mul_ne_zero h3 hz)
    simp only [extY, vec3]
    linear_combination (-1 : PowerSeries F) * E2 - z ^ b * 3 * τ 1 ^ 3 * hB +
      z ^ b * 3 * τ 2 ^ 3 * (hA - hB) - z ^ b * z ^ k * z ^ r * (3 * (ex 2 ^ 3 * (x 3 - x 2)) -
        (ex 0 ^ 3 * (x 3 - x 0) + ex 1 ^ 3 * (x 3 - x 1) + ex 2 ^ 3 * (x 3 - x 2))) * hc3

/-- `TriCore.high_star` with the explicit exterior force on the minus columns. -/
theorem TriCore.high_star_ex {P : FlowCoeff C F} {t b : ℕ} (K : TriCore P t 0 0 b)
    (h10 : ev (K.pp 1 - K.pp 0) ≠ 0) (h20 : ev (K.pp 2 - K.pp 0) ≠ 0) :
    ∃ M Y : Fin 3 → PowerSeries F,
      cen K.pp 0 + cen K.pp 1 + cen K.pp 2 = 0 ∧ M 0 + M 1 + M 2 = 0 ∧
      K.qq 1 - K.qq 0 = z ^ (2 * t) * (M 1 - M 0) ∧ K.qq 2 - K.qq 0 = z ^ (2 * t) * (M 2 - M 0) ∧
      K.τ 0 ^ 2 * ((cen K.pp 0 - cen K.pp 1) * (M 0 - M 1)) = 1 ∧
      K.τ 1 ^ 2 * ((cen K.pp 0 - cen K.pp 2) * (M 0 - M 2)) = 1 ∧
      K.τ 2 ^ 2 * ((cen K.pp 1 - cen K.pp 2) * (M 1 - M 2)) = 1 ∧
      StarNewtonEx P.d b (3 * t) K.τ (cen K.pp) Y ∧
      StarNewtonEx P.d b t K.τ M (extY K.ex K.qq) := by
  have hc3 := c3_mul C (F := F)
  have hz : (z ^ (2 * t) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have hX0 : cen K.pp 0 = K.pp 0 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  have hX1 : cen K.pp 1 = K.pp 1 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  have hX2 : cen K.pp 2 = K.pp 2 + PowerSeries.C (3⁻¹ : F) * K.pp 3 := rfl
  obtain ⟨G0, hG0⟩ : ∃ G, K.τ 0 ^ 2 * (K.pp 1 - K.pp 0) * G = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 (K.hτ_unit 0)) h10)⟩
  obtain ⟨G1, hG1⟩ : ∃ G, K.τ 1 ^ 2 * (K.pp 2 - K.pp 0) * G = 1 :=
    ⟨_, PowerSeries.mul_inv_cancel _ (by
      rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 (K.hτ_unit 1)) h20)⟩
  have hτ0 := K.hτ0
  have hτ1 := K.hτ1
  rw [add_zero] at hτ0 hτ1
  have hq0 : K.qq 1 - K.qq 0 = z ^ (2 * t) * G0 := by
    linear_combination (-(K.qq 1 - K.qq 0)) * hG0 + G0 * hτ0
  have hq1 : K.qq 2 - K.qq 0 = z ^ (2 * t) * G1 := by
    linear_combination (-(K.qq 2 - K.qq 0)) * hG1 + G1 * hτ1
  have hs2 : K.τ 2 ^ 2 * ((K.pp 2 - K.pp 1) * (G1 - G0)) = 1 := by
    apply mul_left_cancel₀ hz
    linear_combination K.hτ2 - K.τ 2 ^ 2 * (K.pp 2 - K.pp 1) * (hq1 - hq0)
  obtain ⟨M, hM0, hM1, hM2⟩ : ∃ M : Fin 3 → PowerSeries F,
      M 0 = -(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) ∧ M 1 = M 0 + G0 ∧ M 2 = M 0 + G1 :=
    ⟨vec3 (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1))) (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) + G0)
      (-(PowerSeries.C (3⁻¹ : F) * (G0 + G1)) + G1), rfl, rfl, rfl⟩
  have hNp : ∀ i, psD P.d (psD P.d (K.pp i)) =
      z ^ b * triForce K.τ K.ex (z ^ (0 + 3 * t)) K.pp i := fun i => by
    have := K.hNp i
    rw [pow_zero, one_mul, triT_one, add_zero] at this
    rw [zero_add]; exact this
  have hNq : ∀ i, psD P.d (psD P.d (K.qq i)) =
      z ^ b * triForce K.τ K.ex (z ^ (2 * t + t)) K.qq i := fun i => by
    have := K.hNq i
    rw [pow_zero, one_mul, triT_one, add_zero] at this
    rw [show 2 * t + t = 3 * t by ring]; exact this
  obtain ⟨Y, hY⟩ := center_newton P.d (X := cen K.pp) hNp
    (by rw [hX0, pow_zero, one_mul]; linear_combination (-1 : PowerSeries F) * K.hp_sum -
      K.pp 3 * hc3)
    (by rw [hX0, hX1]; ring) (by rw [hX0, hX2]; ring)
  have hY' := center_newton_ex P.d (X := M) hNq
    (by rw [hM0]; linear_combination (-1 : PowerSeries F) * hq0 - hq1 +
      z ^ (2 * t) * (G0 + G1) * hc3)
    (by rw [hM1]; linear_combination hq0) (by rw [hM2]; linear_combination hq1)
  refine ⟨M, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hY, hY'⟩
  · rw [hX0, hX1, hX2]; linear_combination K.hp_sum + K.pp 3 * hc3
  · rw [hM1, hM2, hM0]; linear_combination (-(G0 + G1)) * hc3
  · rw [hM1]; linear_combination hq0
  · rw [hM2]; linear_combination hq1
  · rw [hX0, hX1, hM1]; linear_combination hG0
  · rw [hX0, hX2, hM2]; linear_combination hG1
  · rw [hX1, hX2, hM1, hM2]; linear_combination hs2

/-- **Lagrange-Jacobi for the critical divided system**: `∑ Dp_i Dq_i = z^{3t} U`. -/
theorem TriCore.kinetic_crit {P : FlowCoeff C F} {t : ℕ} (K : TriCore P t 0 0 0) :
    psD P.d (K.pp 0) * psD P.d (K.qq 0) + psD P.d (K.pp 1) * psD P.d (K.qq 1) +
      psD P.d (K.pp 2) * psD P.d (K.qq 2) + psD P.d (K.pp 3) * psD P.d (K.qq 3) =
      z ^ (3 * t) * PowerSeries.C (ι K.U) := by
  have hNp : ∀ i, psD P.d (psD P.d (K.pp i)) = triForce K.τ K.ex (z ^ (3 * t)) K.pp i :=
    fun i => by
      have := K.hNp i
      rw [pow_zero, one_mul, one_mul, triT_one, add_zero] at this
      exact this
  have hNq : ∀ i, psD P.d (psD P.d (K.qq i)) = triForce K.τ K.ex (z ^ (3 * t)) K.qq i :=
    fun i => by
      have := K.hNq i
      rw [pow_zero, one_mul, one_mul, triT_one, add_zero] at this
      exact this
  have hτ0 := K.hτ0
  have hτ1 := K.hτ1
  have hU := K.hU
  rw [add_zero] at hτ0 hτ1 hU
  rw [pow_zero, one_mul] at hU
  have e := congrArg (fun f => psD P.d (psD P.d f)) K.hinertia
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, map_zero,
    hNp, hNq, triForce] at e
  have hc2 : PowerSeries.C (2⁻¹ : F) * 2 = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := F)) 2, ← map_mul, inv_mul_cancel₀, map_one]
    rw [← map_ofNat (algebraMap C F) 2]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  have E : 2 * (psD P.d (K.pp 0) * psD P.d (K.qq 0) + psD P.d (K.pp 1) * psD P.d (K.qq 1) +
      psD P.d (K.pp 2) * psD P.d (K.qq 2) + psD P.d (K.pp 3) * psD P.d (K.qq 3)) -
      2 * (z ^ (3 * t) * PowerSeries.C (ι K.U)) = 0 := by
    linear_combination e + 2 * K.τ 0 * hτ0 + 2 * K.τ 1 * hτ1 + 2 * K.τ 2 * K.hτ2 +
      2 * z ^ (3 * t) * (K.ex 0 * K.hex0 + K.ex 1 * K.hex1 + K.ex 2 * K.hex2) +
      2 * z ^ (2 * t) * hU
  linear_combination PowerSeries.C (2⁻¹ : F) * E -
    (psD P.d (K.pp 0) * psD P.d (K.qq 0) + psD P.d (K.pp 1) * psD P.d (K.qq 1) +
      psD P.d (K.pp 2) * psD P.d (K.qq 2) + psD P.d (K.pp 3) * psD P.d (K.qq 3) -
      z ^ (3 * t) * PowerSeries.C (ι K.U)) * hc2

omit [CharZero C] [Algebra C F] in
/-- the algebra behind `TriCore.crit_kin`: kinetic, inertia and angular identities of a
four-body column whose first three bodies are `X_i - c a`, `zz M_i - c b` (`3 c = 1`,
`∑ X = ∑ M = 0`). -/
theorem crit_kin_alg {R : Type*} [CommRing R]
    {c zz a b Da Db X0 X1 M0 M1 DX0 DX1 DM0 DM1 W L : R} (hc : c * 3 = 1)
    (Kin : (DX0 - c * Da) * (zz * DM0 - c * Db) + (DX1 - c * Da) * (zz * DM1 - c * Db) +
      ((-DX0 - DX1) - c * Da) * (zz * (-DM0 - DM1) - c * Db) + Da * Db = W)
    (Iner : (X0 - c * a) * (zz * DM0 - c * Db) + (zz * M0 - c * b) * (DX0 - c * Da) +
      ((X1 - c * a) * (zz * DM1 - c * Db) + (zz * M1 - c * b) * (DX1 - c * Da)) +
      (((-X0 - X1) - c * a) * (zz * (-DM0 - DM1) - c * Db) +
        (zz * (-M0 - M1) - c * b) * ((-DX0 - DX1) - c * Da)) + (a * Db + b * Da) = 0)
    (Ang : (X0 - c * a) * (zz * DM0 - c * Db) - (zz * M0 - c * b) * (DX0 - c * Da) +
      ((X1 - c * a) * (zz * DM1 - c * Db) - (zz * M1 - c * b) * (DX1 - c * Da)) +
      (((-X0 - X1) - c * a) * (zz * (-DM0 - DM1) - c * Db) -
        (zz * (-M0 - M1) - c * b) * ((-DX0 - DX1) - c * Da)) + (a * Db - b * Da) = L) :
    16 * (a * b) * (W - zz * (DX0 * DM0 + DX1 * DM1 + (-DX0 - DX1) * (-DM0 - DM1))) =
      3 * (L - zz * (X0 * DM0 - M0 * DX0 + (X1 * DM1 - M1 * DX1) +
          ((-X0 - X1) * (-DM0 - DM1) - (-M0 - M1) * (-DX0 - DX1))) -
        zz * (X0 * DM0 + M0 * DX0 + (X1 * DM1 + M1 * DX1) +
          ((-X0 - X1) * (-DM0 - DM1) + (-M0 - M1) * (-DX0 - DX1)))) *
      (-L + zz * (X0 * DM0 - M0 * DX0 + (X1 * DM1 - M1 * DX1) +
          ((-X0 - X1) * (-DM0 - DM1) - (-M0 - M1) * (-DX0 - DX1))) -
        zz * (X0 * DM0 + M0 * DX0 + (X1 * DM1 + M1 * DX1) +
          ((-X0 - X1) * (-DM0 - DM1) + (-M0 - M1) * (-DX0 - DX1)))) := by
  subst Kin
  subst Ang
  linear_combination (3 * (2 * (1 + 3 * c ^ 2) * (a * Db + b * Da) -
      (zz * (X0 * DM0 + M0 * DX0 + (X1 * DM1 + M1 * DX1) +
          ((-X0 - X1) * (-DM0 - DM1) + (-M0 - M1) * (-DX0 - DX1))) +
        (1 + 3 * c ^ 2) * (a * Db + b * Da)))) * Iner -
    (4 * (1 + 3 * c ^ 2) * a * b * Da * Db * (3 * c + 1)) * hc

/-- **zero leading kinetic product of the divided centred triangle** in the critical case, from
the kinetic identity, the inertia normalisation and the angular-momentum bound. -/
theorem TriCore.crit_kin {P : FlowCoeff C F} {t : ℕ} (K : TriCore P t 0 0 0)
    {M : Fin 3 → PowerSeries F}
    (hXs : cen K.pp 0 + cen K.pp 1 + cen K.pp 2 = 0) (hMs : M 0 + M 1 + M 2 = 0)
    (hqA : K.qq 1 - K.qq 0 = z ^ (2 * t) * (M 1 - M 0))
    (hqB : K.qq 2 - K.qq 0 = z ^ (2 * t) * (M 2 - M 0))
    (hL : ∃ V : PowerSeries F,
      K.pp 0 * psD P.d (K.qq 0) - K.qq 0 * psD P.d (K.pp 0) +
      (K.pp 1 * psD P.d (K.qq 1) - K.qq 1 * psD P.d (K.pp 1)) +
      (K.pp 2 * psD P.d (K.qq 2) - K.qq 2 * psD P.d (K.pp 2)) +
      (K.pp 3 * psD P.d (K.qq 3) - K.qq 3 * psD P.d (K.pp 3)) = z ^ (t + 1) * V) :
    P.d (ev (cen K.pp 0)) * P.d (ev (M 0)) + P.d (ev (cen K.pp 1)) * P.d (ev (M 1)) +
      P.d (ev (cen K.pp 2)) * P.d (ev (M 2)) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := K.ht; omega⟩
  obtain ⟨c, hc⟩ : ∃ c : PowerSeries F, c = PowerSeries.C (3⁻¹ : F) := ⟨_, rfl⟩
  have hc3 : c * 3 = 1 := by rw [hc]; exact c3_mul C
  have hDc : psD P.d c = 0 := by
    rw [hc, psD_C, show (3⁻¹ : F) = ι (3⁻¹ : C) by rw [map_inv₀, map_ofNat],
      P.d.map_algebraMap, map_zero]
  have hp0 : K.pp 0 = cen K.pp 0 - c * K.pp 3 := by
    rw [hc]; show _ = K.pp 0 + PowerSeries.C (3⁻¹ : F) * K.pp 3 - _; ring
  have hp1 : K.pp 1 = cen K.pp 1 - c * K.pp 3 := by
    rw [hc]; show _ = K.pp 1 + PowerSeries.C (3⁻¹ : F) * K.pp 3 - _; ring
  have hp2 : K.pp 2 = cen K.pp 2 - c * K.pp 3 := by
    rw [hc]; show _ = K.pp 2 + PowerSeries.C (3⁻¹ : F) * K.pp 3 - _; ring
  have hq0 : K.qq 0 = z ^ (2 * (t + 1)) * M 0 - c * K.qq 3 := by
    linear_combination c * (K.hq_sum - hqA - hqB - z ^ (2 * (t + 1)) * hMs) -
      (K.qq 0 - z ^ (2 * (t + 1)) * M 0) * hc3
  have hq1 : K.qq 1 = z ^ (2 * (t + 1)) * M 1 - c * K.qq 3 := by
    linear_combination hq0 + hqA
  have hq2 : K.qq 2 = z ^ (2 * (t + 1)) * M 2 - c * K.qq 3 := by
    linear_combination hq0 + hqB
  have Kin := K.kinetic_crit
  have Iner := congrArg (psD P.d) K.hinertia
  obtain ⟨V, Ang⟩ := hL
  -- the leading product `P₃ Q₃ ≠ 0`
  have hab : ev (K.pp 3) * ev (K.qq 3) ≠ 0 := by
    have e0 := congrArg ev hq0
    have e1 := congrArg ev hq1
    have e2 := congrArg ev hq2
    have es := congrArg ev K.hp_sum
    have ei := congrArg ev K.hinertia
    have ec := congrArg ev hc3
    simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, map_zero,
      map_one, zero_pow (by omega : 2 * (t + 1) ≠ 0), zero_mul, zero_sub] at e0 e1 e2 es ei ec
    intro h0
    rw [e0, e1, e2] at ei
    have : (1 : F) = 0 := by
      linear_combination (-1 : F) * ei - ev c * ev (K.qq 3) * es + (1 + ev c) * h0
    exact one_ne_zero this
  generalize cen K.pp = X at hXs hp0 hp1 hp2 ⊢
  have hX2 : X 2 = -X 0 - X 1 := by linear_combination hXs
  have hM2 : M 2 = -M 0 - M 1 := by linear_combination hMs
  rw [hp0, hp1, hp2, hq0, hq1, hq2, hX2, hM2] at Kin Iner Ang
  simp only [map_sub, map_add, map_neg, Derivation.leibniz, smul_eq_mul, psD_X_pow, hDc,
    Derivation.map_one_eq_zero, mul_zero, add_zero] at Kin Iner Ang
  have G0 := crit_kin_alg (c := c) (zz := z ^ (2 * (t + 1))) (a := K.pp 3) (b := K.qq 3)
    (Da := psD P.d (K.pp 3)) (Db := psD P.d (K.qq 3)) (X0 := X 0) (X1 := X 1) (M0 := M 0)
    (M1 := M 1) (DX0 := psD P.d (X 0)) (DX1 := psD P.d (X 1)) (DM0 := psD P.d (M 0))
    (DM1 := psD P.d (M 1)) (W := z ^ (3 * (t + 1)) * PowerSeries.C (ι K.U))
    (L := z ^ (t + 1 + 1) * V) hc3 (by linear_combination Kin) (by linear_combination Iner)
    (by linear_combination Ang)
  have hz : (z ^ (2 * (t + 1)) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  obtain ⟨J, hJ⟩ : ∃ J : PowerSeries F, J = X 0 * psD P.d (M 0) - M 0 * psD P.d (X 0) +
          (X 1 * psD P.d (M 1) - M 1 * psD P.d (X 1)) +
          ((-X 0 - X 1) * (-psD P.d (M 0) - psD P.d (M 1)) -
            (-M 0 - M 1) * (-psD P.d (X 0) - psD P.d (X 1))) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : PowerSeries F, I = X 0 * psD P.d (M 0) + M 0 * psD P.d (X 0) +
          (X 1 * psD P.d (M 1) + M 1 * psD P.d (X 1)) +
          ((-X 0 - X 1) * (-psD P.d (M 0) - psD P.d (M 1)) +
            (-M 0 - M 1) * (-psD P.d (X 0) - psD P.d (X 1))) := ⟨_, rfl⟩
  have G2 := mul_left_cancel₀ hz (b := 16 * (K.pp 3 * K.qq 3) *
      (z ^ (t + 1) * PowerSeries.C (ι K.U) - (psD P.d (X 0) * psD P.d (M 0) +
        psD P.d (X 1) * psD P.d (M 1) +
        (-psD P.d (X 0) - psD P.d (X 1)) * (-psD P.d (M 0) - psD P.d (M 1)))))
    (c := z * (z * (3 * (V - z ^ t * J - z ^ t * I) * (-V + z ^ t * J - z ^ t * I))))
    (by rw [hJ, hI]; linear_combination G0)
  have e := congrArg ev G2
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, constantCoeff_psD, map_ofNat, zero_mul,
    zero_pow (by omega : t + 1 ≠ 0), zero_sub] at e
  have h16 : (16 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 16]
    exact (_root_.map_ne_zero _).mpr (by norm_num)
  rw [hX2, hM2]
  simp only [map_sub, map_neg]
  apply mul_left_cancel₀ (mul_ne_zero h16 hab)
  linear_combination (-1 : F) * e

theorem inv_sq_eq' {x y : F} (h : x ^ 2 * y = 1) : x⁻¹ ^ 2 = y := by
  rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h

theorem ext_sq' {P3 Pi Q3 Qi Q0 ci u w pw : F} (h3 : (3 : F) ≠ 0)
    (hQ : Q3 - Qi = -4 * Q0)
    (hX : Pi = ci * u - 3⁻¹ * P3) (h4 : -4 * (P3 * Q0) = 1) (hw : w ^ 2 = 4 / 3)
    (hp : w * pw = 4 * Q0 * ci) : (P3 - Pi) * (Q3 - Qi) = w * (w + u * pw) := by
  have e3 : (3 : F)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
  linear_combination (P3 - Pi) * hQ + 4 * Q0 * hX + (4 / 3 : F) * h4 - hw - u * hp +
    4 * P3 * Q0 * e3

omit [CharZero C] in
/-- an element with constant square is constant. -/
theorem const_of_sq_const [IsAlgClosed C] {x : F} {a : C} (h : x ^ 2 = ι a) :
    ∃ g : C, x = ι g ∧ g ^ 2 = a := by
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by norm_num)
  have h1 : (x - ι g) * (x + ι g) = 0 := by
    rw [← hg, map_pow] at h; linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact ⟨g, by linear_combination h2, hg⟩
  · exact ⟨-g, by rw [map_neg]; linear_combination h2, by rw [neg_sq]; exact hg⟩

omit [CharZero C] in
theorem d_const_mul (d : Derivation C F F) (a : C) (x : F) :
    d (ι a * x) = ι a * d x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

omit [CharZero C] in
theorem val_one_mem (V : ValuationSubring F) {x : F} (h : V.valuation x = 1) :
    x ∈ V ∧ x⁻¹ ∈ V :=
  ⟨(V.valuation_le_one_iff _).mp h.le, (V.valuation_le_one_iff _).mp (by rw [map_inv₀, h, inv_one])⟩

end Crit

end DimTwoTangent
end Saari.EqualMass
