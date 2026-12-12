import Saari.EqualMassDimTwo.TangentSeriesFourAdjCore
import Saari.EqualMassDimTwo.TangentSeriesFourAdjOrders

/-!
# Equal-Mass (`no_dim_two`): four maximal poles with adjacent zeros, from the pole
model to the divided series core (TeX Section 4.8, `sec:d2-tangent-four-adjacent`) (`0 sorry`)

* `adj_rel_newton`: Newton's equations of the three rescaled relative positions of a column;
* `TangentPoleModel.adj_alg`: squares, potential and inertia in rescaled relative coordinates;
* `TangentPoleModel.exists_adjCore`: a pole model with the orders of `FourAdjType` (canonical
  labelling: zeros at `{0,1}`, `{0,2}`) gives `j` and an `AdjCore P s n j` (`δ ≥ r` is proved from
  the equation of the small component of the edge `{0,1}`).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset _root_.Saari.EqualMass.DimTwoTangent.Ord

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "z" => (PowerSeries.X : PowerSeries F)

omit [CharZero C] in
/-- Newton's equations of the rescaled relative positions `w_j = z^n (f_j - f_0)` of a column. -/
theorem adj_rel_newton (d : Derivation C F F) (m : ℤ) {s n δ : ℕ}
    (hδ : (δ : ℤ) + 3 * s = 2 * m) (rr : Fin 6 → LaurentSeries F) (σ0 σ1 : PowerSeries F)
    (xx : Fin 4 → PowerSeries F)
    (hr0 : HahnSeries.single (s : ℤ) (1 : F) * rr 0 = ofPS σ0)
    (hr1 : HahnSeries.single (s : ℤ) (1 : F) * rr 1 = ofPS σ1)
    (hx3 : rr 3 = ofPS (z ^ n * xx 0)) (hx2 : rr 2 = ofPS (z ^ n * xx 1))
    (hx4 : rr 4 = ofPS (z ^ n * xx 2)) (hx5 : rr 5 = ofPS (z ^ n * xx 3))
    (f : Fin 4 → LaurentSeries F) (w1 w2 w3 : PowerSeries F)
    (h1 : HahnSeries.single (n : ℤ) (1 : F) * (f 1 - f 0) = ofPS w1)
    (h2 : HahnSeries.single (n : ℤ) (1 : F) * (f 2 - f 0) = ofPS w2)
    (h3 : HahnSeries.single (n : ℤ) (1 : F) * (f 3 - f 0) = ofPS w3)
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    psD d (psD d w1) = z ^ δ * (-2 * σ0 ^ 3 * w1 - σ1 ^ 3 * w2 + z ^ (3 * s + 3 * n) *
      (-(xx 1 ^ 3 * w3) + xx 0 ^ 3 * (w2 - w1) + xx 2 ^ 3 * (w3 - w1))) ∧
    psD d (psD d w2) = z ^ δ * (-2 * σ1 ^ 3 * w2 - σ0 ^ 3 * w1 + z ^ (3 * s + 3 * n) *
      (-(xx 1 ^ 3 * w3) + xx 3 ^ 3 * (w3 - w2) + xx 0 ^ 3 * (w1 - w2))) ∧
    psD d (psD d w3) = z ^ δ * (-(σ0 ^ 3 * w1) - σ1 ^ 3 * w2 + z ^ (3 * s + 3 * n) *
      (-2 * xx 1 ^ 3 * w3 + xx 2 ^ 3 * (w1 - w3) + xx 3 ^ 3 * (w2 - w3))) := by
  obtain ⟨Zs, hZs⟩ : ∃ Zs : LaurentSeries F, Zs = HahnSeries.single (s : ℤ) (1 : F) := ⟨_, rfl⟩
  obtain ⟨Zn, hZn⟩ : ∃ Zn : LaurentSeries F, Zn = HahnSeries.single (n : ℤ) (1 : F) := ⟨_, rfl⟩
  obtain ⟨Zd, hZd⟩ : ∃ Zd : LaurentSeries F, Zd = HahnSeries.single (δ : ℤ) (1 : F) := ⟨_, rfl⟩
  obtain ⟨zd, hzd⟩ : ∃ zd : PowerSeries F, zd = z ^ δ := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ z3 : PowerSeries F, z3 = z ^ (3 * s + 3 * n) := ⟨_, rfl⟩
  have hzd' : ofPS zd = Zd := by rw [hzd, hZd, single_nat]
  have hz3' : ofPS z3 = Zs ^ 3 * Zn ^ 3 := by
    rw [hz3, hZs, hZn, single_nat, single_nat, ← map_pow, ← map_pow, ← map_mul, ← pow_mul,
      ← pow_mul, ← pow_add]
    congr 2
    ring
  have hk : HahnSeries.single (2 * m) (1 : F) = Zd * Zs ^ 3 := by
    rw [hZd, hZs, pow_three']
    simp only [HahnSeries.single_mul_single, mul_one]
    refine congrArg (fun k : ℤ => (HahnSeries.single k (1 : F) : LaurentSeries F)) ?_
    linarith
  have hXn : ofPS (z ^ n) = Zn := by rw [hZn, single_nat]
  rw [map_mul, hXn] at hx3 hx2 hx4 hx5
  rw [← hZs] at hr0 hr1
  rw [← hZn] at h1 h2 h3
  rw [← hzd, ← hz3]
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  refine ⟨?_, ?_, ?_⟩
  · apply ofPS_injective (F := F)
    rw [← serD2_ofPS, ← h1, hZn, serD_single_mul, serD_single_mul, ← hZn, map_sub, map_sub,
      hN 1, hN 0, F1, F0]
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat]
    rw [← hr0, ← hr1, ← h1, ← h2, ← h3, hzd', hz3', hk]
    simp only [hx3, hx2, hx4]
    ring
  · apply ofPS_injective (F := F)
    rw [← serD2_ofPS, ← h2, hZn, serD_single_mul, serD_single_mul, ← hZn, map_sub, map_sub,
      hN 2, hN 0, F2, F0]
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat]
    rw [← hr0, ← hr1, ← h1, ← h2, ← h3, hzd', hz3', hk]
    simp only [hx3, hx2, hx5]
    ring
  · apply ofPS_injective (F := F)
    rw [← serD2_ofPS, ← h3, hZn, serD_single_mul, serD_single_mul, ← hZn, map_sub, map_sub,
      hN 3, hN 0, F3, F0]
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat]
    rw [← hr0, ← hr1, ← h1, ← h2, ← h3, hzd', hz3', hk]
    simp only [hx2, hx4, hx5]
    ring

namespace TangentPoleModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentPoleModel P m)

omit [CharZero C] in
/-- Squares, potential and inertia in rescaled relative coordinates. -/
theorem adj_alg {s n : ℕ} (σ0 σ1 : PowerSeries F) (xx : Fin 4 → PowerSeries F)
    (hr0 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 0 = ofPS σ0)
    (hr1 : HahnSeries.single (s : ℤ) (1 : F) * T.rr 1 = ofPS σ1)
    (hx3 : T.rr 3 = ofPS (z ^ n * xx 0)) (hx2 : T.rr 2 = ofPS (z ^ n * xx 1))
    (hx4 : T.rr 4 = ofPS (z ^ n * xx 2)) (hx5 : T.rr 5 = ofPS (z ^ n * xx 3))
    (w1p w2p w3p w1q w2q w3q : PowerSeries F)
    (h1p : HahnSeries.single (n : ℤ) (1 : F) * (T.p 1 - T.p 0) = ofPS w1p)
    (h2p : HahnSeries.single (n : ℤ) (1 : F) * (T.p 2 - T.p 0) = ofPS w2p)
    (h3p : HahnSeries.single (n : ℤ) (1 : F) * (T.p 3 - T.p 0) = ofPS w3p)
    (h1q : HahnSeries.single (n : ℤ) (1 : F) * (T.q 1 - T.q 0) = ofPS w1q)
    (h2q : HahnSeries.single (n : ℤ) (1 : F) * (T.q 2 - T.q 0) = ofPS w2q)
    (h3q : HahnSeries.single (n : ℤ) (1 : F) * (T.q 3 - T.q 0) = ofPS w3q) :
    σ0 ^ 2 * (w1p * w1q) = z ^ (2 * s + 2 * n) ∧
    σ1 ^ 2 * (w2p * w2q) = z ^ (2 * s + 2 * n) ∧
    xx 0 ^ 2 * ((w2p - w1p) * (w2q - w1q)) = 1 ∧
    xx 1 ^ 2 * (w3p * w3q) = 1 ∧
    xx 2 ^ 2 * ((w3p - w1p) * (w3q - w1q)) = 1 ∧
    xx 3 ^ 2 * ((w3p - w2p) * (w3q - w2q)) = 1 ∧
    σ0 + σ1 + z ^ (s + n) * (xx 0 + xx 1 + xx 2 + xx 3) =
      z ^ s * PowerSeries.C (algebraMap C F T.U) ∧
    w1p * w1q + w2p * w2q + w3p * w3q + (w2p - w1p) * (w2q - w1q) +
      (w3p - w1p) * (w3q - w1q) + (w3p - w2p) * (w3q - w2q) = 4 * z ^ (2 * n) := by
  obtain ⟨Zs, hZs⟩ : ∃ Zs : LaurentSeries F, Zs = HahnSeries.single (s : ℤ) (1 : F) := ⟨_, rfl⟩
  obtain ⟨Zn, hZn⟩ : ∃ Zn : LaurentSeries F, Zn = HahnSeries.single (n : ℤ) (1 : F) := ⟨_, rfl⟩
  obtain ⟨zr, hzr⟩ : ∃ zr : PowerSeries F, zr = z ^ (2 * s + 2 * n) := ⟨_, rfl⟩
  obtain ⟨zsn, hzsn⟩ : ∃ zsn : PowerSeries F, zsn = z ^ (s + n) := ⟨_, rfl⟩
  obtain ⟨zs, hzs⟩ : ∃ zs : PowerSeries F, zs = z ^ s := ⟨_, rfl⟩
  obtain ⟨z2n, hz2n⟩ : ∃ z2n : PowerSeries F, z2n = z ^ (2 * n) := ⟨_, rfl⟩
  have hzr' : ofPS zr = Zs ^ 2 * Zn ^ 2 := by
    rw [hzr, hZs, hZn, single_nat, single_nat, ← map_pow, ← map_pow, ← map_mul, ← pow_mul,
      ← pow_mul, ← pow_add]
    congr 2
    ring
  have hzsn' : ofPS zsn = Zs * Zn := by
    rw [hzsn, hZs, hZn, single_nat, single_nat, ← map_mul, ← pow_add]
  have hzs' : ofPS zs = Zs := by rw [hzs, hZs, single_nat]
  have hz2n' : ofPS z2n = Zn ^ 2 := by
    rw [hz2n, hZn, single_nat, ← map_pow, ← pow_mul]
    congr 2
    ring
  have hXn : ofPS (z ^ n) = Zn := by rw [hZn, single_nat]
  rw [map_mul, hXn] at hx3 hx2 hx4 hx5
  rw [← hZs] at hr0 hr1
  rw [← hZn] at h1p h2p h3p h1q h2q h3q
  rw [← hzr, ← hzsn, ← hzs, ← hz2n]
  have e0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have e1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have e2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have e3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have e4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have e5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hU := T.hU
  have hp := T.hp_sum
  have hI := T.hinertia
  rw [Fin.sum_univ_six] at hU
  rw [Fin.sum_univ_four] at hp hI
  rw [hx2] at e2
  rw [hx3] at e3
  rw [hx4] at e4
  rw [hx5] at e5
  rw [hx2, hx3, hx4, hx5] at hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow]
    rw [← hr0, ← h1p, ← h1q, hzr']
    linear_combination (Zs ^ 2 * Zn ^ 2) * e0
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow]
    rw [← hr1, ← h2p, ← h2q, hzr']
    linear_combination (Zs ^ 2 * Zn ^ 2) * e1
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow, map_sub, map_one]
    rw [← h1p, ← h2p, ← h1q, ← h2q]
    linear_combination e3
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow, map_one]
    rw [← h3p, ← h3q]
    linear_combination e2
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow, map_sub, map_one]
    rw [← h1p, ← h3p, ← h1q, ← h3q]
    linear_combination e4
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_pow, map_sub, map_one]
    rw [← h2p, ← h3p, ← h2q, ← h3q]
    linear_combination e5
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_add, HahnSeries.ofPowerSeries_C]
    rw [← hr0, ← hr1, hzsn', hzs']
    linear_combination Zs * hU
  · apply ofPS_injective (F := F)
    simp only [map_mul, map_add, map_sub, map_ofNat]
    rw [← h1p, ← h2p, ← h3p, ← h1q, ← h2q, ← h3q, hz2n']
    linear_combination Zn ^ 2 * (4 * hI - (T.q 0 + T.q 1 + T.q 2 + T.q 3) * hp)

set_option maxHeartbeats 1600000 in
/-- **The divided series core from a pole model** (canonical labelling). -/
theorem exists_adjCore {s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (o0 : Ex (T.rr 0) (-(s : ℤ))) (o1 : Ex (T.rr 1) (-(s : ℤ)))
    (o2 : Ex (T.rr 2) n) (o3 : Ex (T.rr 3) n) (o4 : Ex (T.rr 4) n) (o5 : Ex (T.rr 5) n)
    (ty : FourAdjType T.p T.q s n) :
    ∃ (j : ℕ) (K : AdjCore P s n j), K.U = T.U ∧ T.rr 3 = ofPS (z ^ n * K.xx 0) ∧
      T.rr 2 = ofPS (z ^ n * K.xx 1) ∧ T.rr 4 = ofPS (z ^ n * K.xx 2) ∧
      T.rr 5 = ofPS (z ^ n * K.xx 3) := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hm := (rot_regular P.d (w := 0) hs hn o0 o1 o2 o3 o4 o5 ty
    (fun i => by simp only [map_zero]; linear_combination T.hNp i)
    (fun i => by simp only [map_zero]; linear_combination T.hNq i)).2
  obtain ⟨x0, y0, x1, y1, gA, gB, -⟩ := ty
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, (δ : ℤ) = 2 * m - 3 * s :=
    ⟨(2 * m - 3 * s).toNat, Int.toNat_of_nonneg (by omega)⟩
  have Sn := Ex.single (F := F) (n : ℤ)
  have Ss := Ex.single (F := F) (s : ℤ)
  -- the series
  obtain ⟨u1, hu1⟩ := ((Sn.mul x0).ge.mono (by omega : (0 : ℤ) ≤ n + -n)).exists_ofPS
  obtain ⟨vt1, hvt1⟩ := Ge.exists_X_pow_mul (k := 2 * s + 2 * n)
    ((Sn.mul y0).ge.mono (by push_cast; omega))
  obtain ⟨ut2, hut2⟩ := Ge.exists_X_pow_mul (k := 2 * s + 2 * n)
    ((Sn.mul x1).ge.mono (by push_cast; omega))
  obtain ⟨v2, hv2⟩ := ((Sn.mul y1).ge.mono (by omega : (0 : ℤ) ≤ n + -n)).exists_ofPS
  obtain ⟨u3, hu3⟩ := ((Sn.ge.mul ((gA 3).sub (gA 0))).mono
    (by omega : (0 : ℤ) ≤ n + -n)).exists_ofPS
  obtain ⟨v3, hv3⟩ := ((Sn.ge.mul ((gB 3).sub (gB 0))).mono
    (by omega : (0 : ℤ) ≤ n + -n)).exists_ofPS
  have q0 : Ex (HahnSeries.single (s : ℤ) (1 : F) * T.rr 0) 0 := (Ss.mul o0).cast (by omega)
  have q1 : Ex (HahnSeries.single (s : ℤ) (1 : F) * T.rr 1) 0 := (Ss.mul o1).cast (by omega)
  obtain ⟨σ0, hσ0⟩ := q0.ge.exists_ofPS
  obtain ⟨σ1, hσ1⟩ := q1.ge.exists_ofPS
  obtain ⟨X0, hX0⟩ := o3.ge.exists_X_pow_mul
  obtain ⟨X1, hX1⟩ := o2.ge.exists_X_pow_mul
  obtain ⟨X2, hX2⟩ := o4.ge.exists_X_pow_mul
  obtain ⟨X3, hX3⟩ := o5.ge.exists_X_pow_mul
  have evσ1 : ev σ1 ≠ 0 := ev_ne_zero_of_ex (hσ1 ▸ q1)
  have evv2 : ev v2 ≠ 0 := ev_ne_zero_of_ex (hv2 ▸ (Sn.mul y1).cast (by omega))
  obtain ⟨xx, hxx⟩ : ∃ xx : Fin 4 → PowerSeries F, xx = ![X0, X1, X2, X3] := ⟨_, rfl⟩
  have hx3 : T.rr 3 = ofPS (z ^ n * xx 0) := by rw [hxx]; exact hX0
  have hx2 : T.rr 2 = ofPS (z ^ n * xx 1) := by rw [hxx]; exact hX1
  have hx4 : T.rr 4 = ofPS (z ^ n * xx 2) := by rw [hxx]; exact hX2
  have hx5 : T.rr 5 = ofPS (z ^ n * xx 3) := by rw [hxx]; exact hX3
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8⟩ := T.adj_alg σ0 σ1 xx hσ0 hσ1 hx3 hx2 hx4 hx5
    u1 (z ^ (2 * s + 2 * n) * ut2) u3 (z ^ (2 * s + 2 * n) * vt1) v2 v3 hu1 hut2 hu3 hvt1 hv2 hv3
  obtain ⟨Np1, Np2, Np3⟩ := adj_rel_newton P.d m (δ := δ) (by omega) T.rr σ0 σ1 xx hσ0 hσ1
    hx3 hx2 hx4 hx5 T.p u1 (z ^ (2 * s + 2 * n) * ut2) u3 hu1 hut2 hu3 T.hNp
  obtain ⟨Nq1, Nq2, Nq3⟩ := adj_rel_newton P.d m (δ := δ) (by omega) T.rr σ0 σ1 xx hσ0 hσ1
    hx3 hx2 hx4 hx5 T.q (z ^ (2 * s + 2 * n) * vt1) v2 v3 hvt1 hv2 hv3 T.hNq
  have hzr : (z ^ (2 * s + 2 * n) : PowerSeries F) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  -- `δ ≥ r`
  have hδr : 2 * s + 2 * n ≤ δ := by
    by_contra hlt
    rw [not_le] at hlt
    have h := congrArg (PowerSeries.coeff δ) Nq1
    rw [psD_X_pow_mul, psD_X_pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt),
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    have hr0' : 2 * s + 2 * n ≠ 0 := by omega
    have h30 : 3 * s + 3 * n ≠ 0 := by omega
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, PowerSeries.constantCoeff_X,
      zero_pow hr0', zero_pow h30, mul_zero, zero_mul, add_zero, zero_sub] at h
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 evσ1) evv2) h.symm
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, δ = j + (2 * s + 2 * n) := ⟨δ - (2 * s + 2 * n), by omega⟩
  have hsplit : (z ^ (j + (2 * s + 2 * n)) : PowerSeries F) = z ^ (2 * s + 2 * n) * z ^ j := by
    rw [pow_add, mul_comm]
  have A1 : σ0 ^ 2 * (u1 * vt1) = 1 := by
    apply mul_left_cancel₀ hzr
    linear_combination B1
  have A2 : σ1 ^ 2 * (ut2 * v2) = 1 := by
    apply mul_left_cancel₀ hzr
    linear_combination B2
  have A3 : z ^ (2 * s + 2 * n) * (u1 * vt1) + z ^ (2 * s + 2 * n) * (ut2 * v2) + u3 * v3 +
      (z ^ (2 * s + 2 * n) * ut2 - u1) * (v2 - z ^ (2 * s + 2 * n) * vt1) +
      (u3 - u1) * (v3 - z ^ (2 * s + 2 * n) * vt1) +
      (u3 - z ^ (2 * s + 2 * n) * ut2) * (v3 - v2) = 4 * z ^ (2 * n) := by
    linear_combination B8
  have A4 : ∃ E : PowerSeries F, psD P.d (psD P.d vt1) =
      z ^ j * (-2 * σ0 ^ 3 * (z ^ (2 * s + 2 * n) * vt1) - σ1 ^ 3 * v2 +
        z ^ (3 * s + 3 * n) * E) := by
    refine ⟨-(xx 1 ^ 3 * v3) + xx 0 ^ 3 * (v2 - z ^ (2 * s + 2 * n) * vt1) +
      xx 2 ^ 3 * (v3 - z ^ (2 * s + 2 * n) * vt1), ?_⟩
    apply mul_left_cancel₀ hzr
    rw [psD_X_pow_mul, psD_X_pow_mul, hsplit] at Nq1
    rw [Nq1]
    ring
  have A5 : ∃ E : PowerSeries F, psD P.d (psD P.d ut2) =
      z ^ j * (-2 * σ1 ^ 3 * (z ^ (2 * s + 2 * n) * ut2) - σ0 ^ 3 * u1 +
        z ^ (3 * s + 3 * n) * E) := by
    refine ⟨-(xx 1 ^ 3 * u3) + xx 3 ^ 3 * (u3 - z ^ (2 * s + 2 * n) * ut2) +
      xx 0 ^ 3 * (u1 - z ^ (2 * s + 2 * n) * ut2), ?_⟩
    apply mul_left_cancel₀ hzr
    rw [psD_X_pow_mul, psD_X_pow_mul, hsplit] at Np2
    rw [Np2]
    ring
  exact ⟨j, ⟨u1, vt1, ut2, v2, u3, v3, σ0, σ1, xx, T.U, hs, hn, A1, A2, B3, B4, B5, B6, B7, A3,
      ⟨_, Np1⟩, A4, A5, ⟨_, Nq2⟩, ⟨_, Np3⟩, ⟨_, Nq3⟩⟩, rfl, hx3, hx2, hx4, hx5⟩

end TangentPoleModel

end

end DimTwoTangent
end Saari.EqualMass
