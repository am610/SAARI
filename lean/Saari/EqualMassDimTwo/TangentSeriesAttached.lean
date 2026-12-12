import Saari.EqualMassDimTwo.TangentSeriesAttachedA

/-!
# Equal-Mass (`no_dim_two`): Section 4.16 for an inertial tangential model (`0 sorry`)

Series-level reduction `hred` of the attached nontrue triangle (pattern C) for a raw
`TangentInertialModel`, in the canonical labelling: triangle `{0,1,2}` (edges `0, 1, 3`) with equal
limiting minus coordinates, attached edge `{0,3}` (edge `2`) with equal limiting plus coordinates.

* `TangentInertialModel.exists_attachedCore`: order bookkeeping, existence of the divided system
  `AttachedCore` when the triangle orders are all `t + l` and the attached order is `t`;
* `TangentInertialModel.attached_reduction_orders`: the reduction for that order pattern
  (TeX Section `sec:d2-tangent-attached` for `l > 0`, TeX Section `sec:d2-tangent-attached` for `l = 0`);
* `TangentInertialModel.attached_order_cases`: the order trichotomy of TeX Section `sec:d2-tangent-attached` (potential
  cancellation + closure of the triangle small differences);
* `TangentInertialModel.attached_reduction`: the reduction for all order patterns; the three
  patterns "attached edge and exactly one triangle edge maximal" (TeX Section `sec:d2-tangent-attached`) enter as named
  hypotheses `hinc01`, `hinc02`, `hcomp`.
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset DimTwoGraphs

/-- Bodies realising pattern C: triangle `{i,j,k}` in the mask `cM`, attached edge `{i,l}` in the
mask `cP`. -/
lemma exists_attached_labels : ∀ cP cM : Fin 64, maskCount (maskOfCode cM) = 3 →
    IsTransMask (maskOfCode cM) → maskCount (maskOfCode cP) = 1 →
    (∀ e, maskOfCode cP e = true → maskOfCode cM e = false) →
    ∃ i j k l : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
      maskOfCode cM (edgeOfPair i j) = true ∧ maskOfCode cM (edgeOfPair i k) = true ∧
      maskOfCode cM (edgeOfPair j k) = true ∧ maskOfCode cM (edgeOfPair i l) = false ∧
      maskOfCode cP (edgeOfPair i l) = true ∧ maskOfCode cP (edgeOfPair i j) = false ∧
      maskOfCode cP (edgeOfPair i k) = false ∧ maskOfCode cP (edgeOfPair j k) = false := by
  decide +kernel

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)
local notation "ζ" => (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F)

omit [CharZero C] [Algebra C F] in
theorem zeta_pow (n : ℕ) : ζ ^ n = HahnSeries.single (n : ℤ) (1 : F) := by
  rw [← HahnSeries.ofPowerSeries_X_pow, map_pow, HahnSeries.ofPowerSeries_X]

omit [CharZero C] [Algebra C F] in
/-- A Laurent series of order exactly `-n` is `z^{-n}` times a power series with nonzero constant
coefficient. -/
theorem scaled_unit {f : LaurentSeries F} {n : ℕ}
    (h : f.orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ s : PowerSeries F, ofPS s = ζ ^ n * f ∧ ev s ≠ 0 := by
  have hne : f ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
  have ho : f.order = -(n : ℤ) := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [h] at this; exact_mod_cast this
  have hreg : 0 ≤ (HahnSeries.single (n : ℤ) (1 : F) * f).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, h, ← WithTop.coe_add]
    simp
  obtain ⟨s, hs⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hreg
  refine ⟨s, by rw [zeta_pow]; exact hs.symm, ?_⟩
  rw [← coeff_zero_ofPowerSeries, ← hs, HahnSeries.coeff_single_mul, one_mul, zero_sub, ← ho]
  exact fun h => hne (HahnSeries.coeff_order_eq_zero.mp h)

set_option linter.unusedSimpArgs false in
omit [CharZero C] in
/-- Newton's equations of the raw model in the divided form of `AttachedCore`. -/
theorem attached_transfer (d : Derivation C F F) (m : ℤ) (t l a b : ℕ)
    (hk : ζ ^ a * HahnSeries.single (2 * m) (1 : F) = ζ ^ (b + 3 * (t + l)))
    (rr : Fin 6 → LaurentSeries F) (s01 s02 s12 s03 x13 x23 : PowerSeries F)
    (h0 : ofPS s01 = ζ ^ (t + l) * rr 0) (h1 : ofPS s02 = ζ ^ (t + l) * rr 1)
    (h3 : ofPS s12 = ζ ^ (t + l) * rr 3) (h2 : ofPS s03 = ζ ^ t * rr 2)
    (h4 : ofPS x13 = rr 4) (h5 : ofPS x23 = rr 5)
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, ofPS (ff i) = f i)
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    (PowerSeries.X ^ a * psD d (psD d (ff 0)) =
      PowerSeries.X ^ b * (s01 ^ 3 * (ff 1 - ff 0) + s02 ^ 3 * (ff 2 - ff 0)) +
        PowerSeries.X ^ (b + 3 * l) * (s03 ^ 3 * (ff 3 - ff 0))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 1)) =
      PowerSeries.X ^ b * (s01 ^ 3 * (ff 0 - ff 1) + s12 ^ 3 * (ff 2 - ff 1)) +
        PowerSeries.X ^ (b + 3 * (t + l)) * (x13 ^ 3 * (ff 3 - ff 1))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 2)) =
      PowerSeries.X ^ b * (s02 ^ 3 * (ff 0 - ff 2) + s12 ^ 3 * (ff 1 - ff 2)) +
        PowerSeries.X ^ (b + 3 * (t + l)) * (x23 ^ 3 * (ff 3 - ff 2))) ∧
    (PowerSeries.X ^ a * psD d (psD d (ff 3)) =
      PowerSeries.X ^ (b + 3 * l) * (s03 ^ 3 * (ff 0 - ff 3)) +
        PowerSeries.X ^ (b + 3 * (t + l)) * (x13 ^ 3 * (ff 1 - ff 3) + x23 ^ 3 * (ff 2 - ff 3))) := by
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 0, hN 0, F0]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 0 ^ 3 * (f 1 - f 0) + rr 1 ^ 3 * (f 2 - f 0) + rr 2 ^ 3 * (f 3 - f 0)) * hk
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 1, hN 1, F1]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 0 ^ 3 * (f 0 - f 1) + rr 3 ^ 3 * (f 2 - f 1) + rr 4 ^ 3 * (f 3 - f 1)) * hk
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 2, hN 2, F2]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 5 ^ 3 * (f 3 - f 2) + rr 1 ^ 3 * (f 0 - f 2) + rr 3 ^ 3 * (f 1 - f 2)) * hk
  · apply ofPS_injective
    rw [map_mul, ← serD2_ofPS, hf 3, hN 3, F3]
    simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hf, h0, h1, h2, h3,
      h4, h5]
    linear_combination (rr 5 ^ 3 * (f 2 - f 3) + rr 2 ^ 3 * (f 0 - f 3) + rr 4 ^ 3 * (f 1 - f 3)) * hk

omit [CharZero C] [Algebra C F] in
theorem lt_orderTop_sum {ι : Type*} (S : Finset ι) (g : ι → LaurentSeries F) (c : WithTop ℤ)
    (hc : c < ⊤) (h : ∀ i ∈ S, c < (g i).orderTop) : c < (∑ i ∈ S, g i).orderTop := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact hc
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self i S))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) HahnSeries.min_orderTop_le_orderTop_add

omit [CharZero C] [Algebra C F] in
/-- the coefficients below `z^n` of a series divisible by `z^n` vanish. -/
theorem att_coeff_lt_of_div {f g : PowerSeries F} {u : LaurentSeries F} {n : ℕ} (hu : ofPS f = u)
    (h : f = PowerSeries.X ^ n * g) : ∀ k < ((n : ℕ) : ℤ), u.coeff k = 0 := by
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

/-- the reciprocal distance of edge `e` has a pole of order exactly `n`. -/
def OrdIs (e : Fin 6) (n : ℕ) : Prop := (T.rr e).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ)

/-- leading divided small minus difference of the edge `{0,1}` of order `s` (TeX `A`). -/
noncomputable def attA (s : ℕ) : F := (T.q 1 - T.q 0).coeff ((2 * s : ℕ) : ℤ)
/-- leading divided small minus difference of the edge `{0,2}` of order `s` (TeX `B`). -/
noncomputable def attB (s : ℕ) : F := (T.q 2 - T.q 0).coeff ((2 * s : ℕ) : ℤ)

omit [CharZero C] in
/-- **Order bookkeeping of Section 4.16**: triangle orders `t + l`, attached order `t`. -/
theorem exists_attachedCore {t l : ℕ} (ht : 0 < t)
    (hr0 : T.OrdIs 0 (t + l)) (hr1 : T.OrdIs 1 (t + l)) (hr3 : T.OrdIs 3 (t + l))
    (hr2 : T.OrdIs 2 t) (hr4 : 0 ≤ (T.rr 4).orderTop) (hr5 : 0 ≤ (T.rr 5).orderTop)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0) :
    ∃ (a b : ℕ) (K : AttachedCore P t l a b), 2 * m + (a : ℤ) = (b : ℤ) + 3 * ((t : ℤ) + l) ∧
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
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (3 * ((t : ℤ) + l) - 2 * m).toNat := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (2 * m - 3 * ((t : ℤ) + l)).toNat := ⟨_, rfl⟩
  have hrel : 2 * m + (a : ℤ) = (b : ℤ) + 3 * ((t : ℤ) + l) := by omega
  have hab : a = 0 ∨ b = 0 := by omega
  have hk : ζ ^ a * HahnSeries.single (2 * m) (1 : F) = ζ ^ (b + 3 * (t + l)) := by
    have e : (a : ℤ) + 2 * m = ((b + 3 * (t + l) : ℕ) : ℤ) := by push_cast; linarith
    rw [zeta_pow, zeta_pow, HahnSeries.single_mul_single, mul_one, e]
  obtain ⟨np0, np1, np2, np3⟩ := attached_transfer P.d m t l a b hk T.rr s01 s02 s12 s03 x13 x23
    hs01 hs02 hs12 hs03 hx13 hx23 T.p pp hpp T.hNp
  obtain ⟨nq0, nq1, nq2, nq3⟩ := attached_transfer P.d m t l a b hk T.rr s01 s02 s12 s03 x13 x23
    hs01 hs02 hs12 hs03 hx13 hx23 T.q qq hqq T.hNq
  have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
  have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
  have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
  have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
  have hZ4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
  have hZ5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
  have hsum_p := T.hp_sum
  have hsum_q := T.hq_sum
  have hI := T.hinertia
  have hU := T.hU
  rw [Fin.sum_univ_four] at hsum_p hsum_q hI
  rw [Fin.sum_univ_six] at hU
  refine ⟨a, b,
    { pp := pp, qq := qq, s01 := s01, s02 := s02, s12 := s12, s03 := s03, x13 := x13, x23 := x23,
      U := T.U, ht := ht, hab := hab,
      hp_sum := ofPS_injective (by simp only [map_add, map_zero, hpp]; exact hsum_p),
      hq_sum := ofPS_injective (by simp only [map_add, map_zero, hqq]; exact hsum_q),
      hinertia := ofPS_injective (by simp only [map_add, map_mul, map_one, hpp, hqq]; exact hI),
      h01 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs01]
        linear_combination (ζ ^ (t + l)) ^ 2 * hZ0),
      h02 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs02]
        linear_combination (ζ ^ (t + l)) ^ 2 * hZ1),
      h12 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs12]
        linear_combination (ζ ^ (t + l)) ^ 2 * hZ3),
      h03 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X, hpp, hqq, hs03]
        linear_combination (ζ ^ t) ^ 2 * hZ2),
      h13 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, map_one, hpp, hqq, hx13]; exact hZ4),
      h23 := ofPS_injective (by
        simp only [map_mul, map_pow, map_sub, map_one, hpp, hqq, hx23]; exact hZ5),
      hu01 := hu01, hu02 := hu02, hu12 := hu12, hu03 := hu03,
      hp1 := by rw [map_sub, T.ev_eq_Pc (hpp 1), T.ev_eq_Pc (hpp 0)]; exact sub_ne_zero.mpr hp1,
      hp2 := by rw [map_sub, T.ev_eq_Pc (hpp 2), T.ev_eq_Pc (hpp 0)]; exact sub_ne_zero.mpr hp2,
      hp12 := by rw [map_sub, T.ev_eq_Pc (hpp 2), T.ev_eq_Pc (hpp 1)]; exact sub_ne_zero.mpr hp12,
      hw := by rw [map_sub, T.ev_eq_Mc (hqq 3), T.ev_eq_Mc (hqq 0)]; exact sub_ne_zero.mpr hw,
      hU := ofPS_injective (by
        simp only [map_add, map_mul, map_pow, map_sub, HahnSeries.ofPowerSeries_X,
          HahnSeries.ofPowerSeries_C, hs01, hs02, hs12, hs03, hx13, hx23]
        linear_combination ζ ^ (t + l) * hU),
      hNp0 := np0, hNp1 := np1, hNp2 := np2, hNp3 := np3,
      hNq0 := nq0, hNq1 := nq1, hNq2 := nq2, hNq3 := nq3 },
    hrel, hpp, hqq⟩

omit [CharZero C] in
/-- regularity of the reciprocal of an edge with nonzero limiting squared distance. -/
theorem reg_of_ne (e : Fin 6)
    (h : (T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1) *
      (T.Mc (sqDistPair e).2 - T.Mc (sqDistPair e).1) ≠ 0) : 0 ≤ (T.rr e).orderTop := by
  by_contra hlt
  rw [not_le] at hlt
  exact h (by rw [← T.coeff_Zs]; exact (T.pole_iff_coeff e).mp hlt)

omit [CharZero C] in
theorem pole_of_eq (e : Fin 6)
    (h : (T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1) *
      (T.Mc (sqDistPair e).2 - T.Mc (sqDistPair e).1) = 0) : (T.rr e).orderTop < 0 :=
  (T.pole_iff_coeff e).mpr (by rw [T.coeff_Zs]; exact h)

/-- **Section 4.16 for the raw model, triangle orders `t + l`, attached order `t`**
(`l = 0`: TeX Section `sec:d2-tangent-attached`; `l > 0`: TeX Section `sec:d2-tangent-attached`). Named hypotheses: `hvar` (the shape varies) and
the algebraicity clauses `halgA`, `halgB` of the critical system (`l = 0`, `δ = 2m - 3t = 2t`). -/
theorem attached_reduction_orders' {t l : ℕ} (ht : 0 < t)
    (hr0 : T.OrdIs 0 (t + l)) (hr1 : T.OrdIs 1 (t + l)) (hr3 : T.OrdIs 3 (t + l))
    (hr2 : T.OrdIs 2 t)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (halgA : l = 0 → 2 * m = 5 * (t : ℤ) →
      P.d (T.Mc 3 - T.Mc 0) = 0 → P.d (T.Pc 1 - T.Pc 0) ≠ 0 →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0) →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attA t / (T.attB t - T.attA t)))
    (halgB : l = 0 → 2 * m = 5 * (t : ℤ) →
      P.d (T.Mc 3 - T.Mc 0) = 0 → P.d (T.Pc 1 - T.Pc 0) ≠ 0 →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0) →
      (∀ k < ((2 * t : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attB t / (T.attB t - T.attA t))) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P := by
  have hr4 : 0 ≤ (T.rr 4).orderTop := T.reg_of_ne 4 (by
    show (T.Pc 3 - T.Pc 1) * (T.Mc 3 - T.Mc 1) ≠ 0
    rw [hP3, hM1]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (sub_ne_zero.mpr hw))
  have hr5 : 0 ≤ (T.rr 5).orderTop := T.reg_of_ne 5 (by
    show (T.Pc 3 - T.Pc 2) * (T.Mc 3 - T.Mc 2) ≠ 0
    rw [hP3, hM2]
    exact mul_ne_zero (sub_ne_zero.mpr hp2.symm) (sub_ne_zero.mpr hw))
  obtain ⟨a, b, K, hm, hp, hq⟩ := T.exists_attachedCore ht hr0 hr1 hr3 hr2 hr4 hr5 hp1 hp2 hp12 hw
  have eP : K.p = T.Pc 1 - T.Pc 0 := by
    simp only [AttachedCore.p, map_sub, T.ev_eq_Pc (hp _)]
  have eQ : K.q = T.Pc 2 - T.Pc 0 := by
    simp only [AttachedCore.q, map_sub, T.ev_eq_Pc (hp _)]
  have eA : K.A = T.attA (t + l) := by
    rw [K.A_eq_coeff, attA, ← hq 1, ← hq 0, ← map_sub, HahnSeries.ofPowerSeries_apply_coeff]
  have eB : K.B = T.attB (t + l) := by
    rw [K.B_eq_coeff, attB, ← hq 2, ← hq 0, ← map_sub, HahnSeries.ofPowerSeries_apply_coeff]
  have eW : K.w = T.Mc 3 - T.Mc 0 := by
    simp only [AttachedCore.w, map_sub, T.ev_eq_Mc (hq _)]
  have low1 := att_coeff_lt_of_div (u := T.q 1 - T.q 0) (by rw [map_sub, hq, hq]) K.small01.1
  have low2 := att_coeff_lt_of_div (u := T.q 2 - T.q 0) (by rw [map_sub, hq, hq]) K.small02.1
  refine K.reduce' (by rw [eP, eQ]; exact hvar) (fun hl hb hdw hdp => ?_)
    (fun hl hb hdw hdp => ?_)
  · have ha := K.a_eq_zero hl
    subst hl
    rw [eW] at hdw
    rw [eP] at hdp
    rw [eP, eA, eB]
    exact halgA rfl (by subst ha hb; push_cast at hm; linarith) hdw hdp low1 low2
  · have ha := K.a_eq_zero hl
    subst hl
    rw [eW] at hdw
    rw [eP] at hdp
    rw [eP, eA, eB]
    exact halgB rfl (by subst ha hb; push_cast at hm; linarith) hdw hdp low1 low2

omit [CharZero C] in
/-- **Potential cancellation**: a pole of strictly maximal order is impossible. -/
theorem unique_min_false (e : Fin 6) (he : (T.rr e).orderTop < 0)
    (h : ∀ f, f ≠ e → (T.rr e).orderTop < (T.rr f).orderTop) : False := by
  have hU := T.hU
  rw [← Finset.add_sum_erase univ T.rr (mem_univ e)] at hU
  have h1 := lt_orderTop_sum (univ.erase e) T.rr _ (lt_of_lt_of_le he le_top)
    (fun f hf => h f (Finset.ne_of_mem_erase hf))
  have h2 := HahnSeries.orderTop_add_eq_left h1
  rw [hU] at h2
  have h3 : (0 : WithTop ℤ) ≤ (HahnSeries.C (algebraMap C F T.U) : LaurentSeries F).orderTop := by
    rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le
  rw [h2] at h3
  exact absurd h3 (not_le.mpr he)

omit [CharZero C] in
theorem ord_lt {e f : Fin 6} {n k : ℕ} (he : T.OrdIs e n) (hf : T.OrdIs f k) (h : k < n) :
    (T.rr e).orderTop < (T.rr f).orderTop := by
  rw [he, hf]; exact_mod_cast (by omega : -(n : ℤ) < -(k : ℤ))

omit [CharZero C] in
theorem ord_neg {e : Fin 6} {n : ℕ} (he : T.OrdIs e n) (h : 0 < n) : (T.rr e).orderTop < 0 := by
  rw [he]; exact_mod_cast (by omega : -(n : ℤ) < 0)

omit [CharZero C] in
/-- order of the small difference of a nontrue edge with large plus difference. -/
theorem orderTop_small {e : Fin 6} {n : ℕ} (hr : T.OrdIs e n)
    (hP : T.Pc (sqDistPair e).2 - T.Pc (sqDistPair e).1 ≠ 0) :
    (T.q (sqDistPair e).2 - T.q (sqDistPair e).1).orderTop = (((2 * n : ℕ) : ℤ) : WithTop ℤ) := by
  have hZ := congrArg HahnSeries.orderTop (T.hZr e)
  have hp : (T.p (sqDistPair e).2 - T.p (sqDistPair e).1).orderTop = 0 := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_)
      (orderTop_sub_nonneg (T.hp_reg _) (T.hp_reg _))
    rw [HahnSeries.coeff_sub]; exact hP
  rw [pow_two, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hr, hp,
    HahnSeries.orderTop_one] at hZ
  generalize (T.q (sqDistPair e).2 - T.q (sqDistPair e).1).orderTop = x at hZ ⊢
  induction x using WithTop.recTopCoe with
  | top => simp at hZ
  | coe k =>
    have h' : -(n : ℤ) + -(n : ℤ) + (0 + k) = 0 := by exact_mod_cast hZ
    exact_mod_cast (by push_cast; omega : k = ((2 * n : ℕ) : ℤ))

omit [CharZero C] in
/-- closure of the triangle small differences: a strictly smallest order is impossible. -/
theorem closure_false {x y w : LaurentSeries F} {a b c : ℕ} (hx : x.orderTop = ((a : ℤ) : WithTop ℤ))
    (hy : y.orderTop = ((b : ℤ) : WithTop ℤ)) (hw : w.orderTop = ((c : ℤ) : WithTop ℤ))
    (hxy : x = y - w) (h1 : a < b) (h2 : a < c) : False := by
  have h := HahnSeries.min_orderTop_le_orderTop_sub (x := y) (y := w)
  rw [← hxy, hx, hy, hw, ← WithTop.coe_min, WithTop.coe_le_coe] at h
  have := min_le_iff.mp h
  omega

omit [CharZero C] in
/-- **The order patterns of an attached nontrue triangle** (TeX Section `sec:d2-tangent-attached`): either the three
triangle edges have a common order `t + l` and the attached edge has order `t`, or the attached
edge and exactly one triangle edge have the maximal order `s` and the two other triangle edges
have a common smaller order `t`. -/
theorem attached_order_cases
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0) :
    (∃ t l : ℕ, 0 < t ∧ T.OrdIs 0 (t + l) ∧ T.OrdIs 1 (t + l) ∧ T.OrdIs 3 (t + l) ∧ T.OrdIs 2 t) ∨
    (∃ s t : ℕ, 0 < t ∧ t < s ∧ T.OrdIs 0 s ∧ T.OrdIs 2 s ∧ T.OrdIs 1 t ∧ T.OrdIs 3 t) ∨
    (∃ s t : ℕ, 0 < t ∧ t < s ∧ T.OrdIs 1 s ∧ T.OrdIs 2 s ∧ T.OrdIs 0 t ∧ T.OrdIs 3 t) ∨
    (∃ s t : ℕ, 0 < t ∧ t < s ∧ T.OrdIs 3 s ∧ T.OrdIs 2 s ∧ T.OrdIs 0 t ∧ T.OrdIs 1 t) := by
  have hr4 : 0 ≤ (T.rr 4).orderTop := T.reg_of_ne 4 (by
    show (T.Pc 3 - T.Pc 1) * (T.Mc 3 - T.Mc 1) ≠ 0
    rw [hP3, hM1]
    exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) (sub_ne_zero.mpr hw))
  have hr5 : 0 ≤ (T.rr 5).orderTop := T.reg_of_ne 5 (by
    show (T.Pc 3 - T.Pc 2) * (T.Mc 3 - T.Mc 2) ≠ 0
    rw [hP3, hM2]
    exact mul_ne_zero (sub_ne_zero.mpr hp2.symm) (sub_ne_zero.mpr hw))
  obtain ⟨n0, hn0, o0⟩ := T.exists_pole_order (T.pole_of_eq 0 (by
    show (T.Pc 1 - T.Pc 0) * (T.Mc 1 - T.Mc 0) = 0
    rw [hM1, sub_self, mul_zero]))
  obtain ⟨n1, hn1, o1⟩ := T.exists_pole_order (T.pole_of_eq 1 (by
    show (T.Pc 2 - T.Pc 0) * (T.Mc 2 - T.Mc 0) = 0
    rw [hM2, sub_self, mul_zero]))
  obtain ⟨n2, hn2, o2⟩ := T.exists_pole_order (T.pole_of_eq 2 (by
    show (T.Pc 3 - T.Pc 0) * (T.Mc 3 - T.Mc 0) = 0
    rw [hP3, sub_self, zero_mul]))
  obtain ⟨n3, hn3, o3⟩ := T.exists_pole_order (T.pole_of_eq 3 (by
    show (T.Pc 2 - T.Pc 1) * (T.Mc 2 - T.Mc 1) = 0
    rw [hM2, hM1, sub_self, mul_zero]))
  change T.OrdIs 0 n0 at o0
  change T.OrdIs 1 n1 at o1
  change T.OrdIs 2 n2 at o2
  change T.OrdIs 3 n3 at o3
  -- small-difference orders of the triangle
  have d0 : (T.q 1 - T.q 0).orderTop = (((2 * n0 : ℕ) : ℤ) : WithTop ℤ) :=
    T.orderTop_small o0 (sub_ne_zero.mpr hp1)
  have d1 : (T.q 2 - T.q 0).orderTop = (((2 * n1 : ℕ) : ℤ) : WithTop ℤ) :=
    T.orderTop_small o1 (sub_ne_zero.mpr hp2)
  have d3 : (T.q 2 - T.q 1).orderTop = (((2 * n3 : ℕ) : ℤ) : WithTop ℤ) :=
    T.orderTop_small o3 (sub_ne_zero.mpr hp12)
  have c0 : ¬(n0 < n1 ∧ n0 < n3) := fun ⟨h1, h2⟩ =>
    closure_false d0 d1 d3 (by ring) (by omega) (by omega)
  have c1 : ¬(n1 < n0 ∧ n1 < n3) := fun ⟨h1, h2⟩ =>
    closure_false d1 d3 (by rw [HahnSeries.orderTop_neg]; exact d0 :
      (-(T.q 1 - T.q 0)).orderTop = _) (by ring) (by omega) (by omega)
  have c3 : ¬(n3 < n0 ∧ n3 < n1) := fun ⟨h1, h2⟩ =>
    closure_false d3 d1 d0 (by ring) (by omega) (by omega)
  -- potential: the maximal order is attained twice
  have u0 : ¬(n1 < n0 ∧ n2 < n0 ∧ n3 < n0) := fun ⟨h1, h2, h3⟩ =>
    T.unique_min_false 0 (T.ord_neg o0 hn0) (fun f hf => by
      fin_cases f
      · exact absurd rfl hf
      · exact T.ord_lt o0 o1 h1
      · exact T.ord_lt o0 o2 h2
      · exact T.ord_lt o0 o3 h3
      · exact lt_of_lt_of_le (T.ord_neg o0 hn0) hr4
      · exact lt_of_lt_of_le (T.ord_neg o0 hn0) hr5)
  have u1 : ¬(n0 < n1 ∧ n2 < n1 ∧ n3 < n1) := fun ⟨h1, h2, h3⟩ =>
    T.unique_min_false 1 (T.ord_neg o1 hn1) (fun f hf => by
      fin_cases f
      · exact T.ord_lt o1 o0 h1
      · exact absurd rfl hf
      · exact T.ord_lt o1 o2 h2
      · exact T.ord_lt o1 o3 h3
      · exact lt_of_lt_of_le (T.ord_neg o1 hn1) hr4
      · exact lt_of_lt_of_le (T.ord_neg o1 hn1) hr5)
  have u2 : ¬(n0 < n2 ∧ n1 < n2 ∧ n3 < n2) := fun ⟨h1, h2, h3⟩ =>
    T.unique_min_false 2 (T.ord_neg o2 hn2) (fun f hf => by
      fin_cases f
      · exact T.ord_lt o2 o0 h1
      · exact T.ord_lt o2 o1 h2
      · exact absurd rfl hf
      · exact T.ord_lt o2 o3 h3
      · exact lt_of_lt_of_le (T.ord_neg o2 hn2) hr4
      · exact lt_of_lt_of_le (T.ord_neg o2 hn2) hr5)
  have u3 : ¬(n0 < n3 ∧ n1 < n3 ∧ n2 < n3) := fun ⟨h1, h2, h3⟩ =>
    T.unique_min_false 3 (T.ord_neg o3 hn3) (fun f hf => by
      fin_cases f
      · exact T.ord_lt o3 o0 h1
      · exact T.ord_lt o3 o1 h2
      · exact T.ord_lt o3 o2 h3
      · exact absurd rfl hf
      · exact lt_of_lt_of_le (T.ord_neg o3 hn3) hr4
      · exact lt_of_lt_of_le (T.ord_neg o3 hn3) hr5)
  by_cases hall : n0 = n1 ∧ n1 = n3
  · obtain ⟨e1, e3⟩ := hall
    subst e1 e3
    have hle : n2 ≤ n0 := by omega
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Or.inl ⟨n2, l, hn2, o0, o1, o3, o2⟩
  · have hcases : (n1 = n3 ∧ n1 < n0 ∧ n2 = n0) ∨ (n0 = n3 ∧ n0 < n1 ∧ n2 = n1) ∨
        (n0 = n1 ∧ n0 < n3 ∧ n2 = n3) := by omega
    rcases hcases with ⟨e, hlt, e2⟩ | ⟨e, hlt, e2⟩ | ⟨e, hlt, e2⟩
    · subst e e2
      exact Or.inr (Or.inl ⟨n2, n1, hn1, hlt, o0, o2, o1, o3⟩)
    · subst e e2
      exact Or.inr (Or.inr (Or.inl ⟨n2, n0, hn0, hlt, o1, o2, o0, o3⟩))
    · subst e e2
      exact Or.inr (Or.inr (Or.inr ⟨n2, n0, hn0, hlt, o3, o2, o0, o1⟩))

/-- (unconditional algebraicity hypotheses) **Section 4.16 for the raw model, triangle orders `t + l`, attached order `t`**
(`l = 0`: TeX Section `sec:d2-tangent-attached`; `l > 0`: TeX Section `sec:d2-tangent-attached`). Named hypotheses: `hvar` (the shape varies) and
the algebraicity clauses `halgA`, `halgB` of the critical system (`l = 0`, `δ = 2m - 3t = 2t`). -/
theorem attached_reduction_orders {t l : ℕ} (ht : 0 < t)
    (hr0 : T.OrdIs 0 (t + l)) (hr1 : T.OrdIs 1 (t + l)) (hr3 : T.OrdIs 3 (t + l))
    (hr2 : T.OrdIs 2 t)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (halgA : l = 0 → 2 * m = 5 * (t : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attA t / (T.attB t - T.attA t)))
    (halgB : l = 0 → 2 * m = 5 * (t : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attB t / (T.attB t - T.attA t))) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P :=
  T.attached_reduction_orders' ht hr0 hr1 hr3 hr2 hM1 hM2 hP3 hp1 hp2 hp12 hw hvar
    (fun a b _ _ _ _ => halgA a b) (fun a b _ _ _ _ => halgB a b)

/-- **Section 4.16, series-level reduction `hred` (canonical labelling).** Triangle `{0,1,2}` with
equal limiting minus coordinates, attached edge `{0,3}` with equal limiting plus coordinates.
Derived: the order trichotomy and the complete reduction when the three triangle orders agree.
Named hypotheses: `hvar` (the shape varies), `halgA/halgB` (algebraicity clauses of the critical
system, all four orders `s`, `2m = 5s`), and `hinc01`, `hinc02`, `hcomp` (TeX Section `sec:d2-tangent-attached`: the
attached edge and exactly one triangle edge have the maximal order). -/
theorem attached_reduction' (Other : Prop)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (halgA : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      P.d (T.Mc 3 - T.Mc 0) = 0 → P.d (T.Pc 1 - T.Pc 0) ≠ 0 →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0) →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attA s / (T.attB s - T.attA s)))
    (halgB : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      P.d (T.Mc 3 - T.Mc 0) = 0 → P.d (T.Pc 1 - T.Pc 0) ≠ 0 →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.q 1 - T.q 0).coeff k = 0) →
      (∀ k < ((2 * s : ℕ) : ℤ), (T.q 2 - T.q 0).coeff k = 0) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attB s / (T.attB s - T.attA s)))
    (hinc01 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 0 s → T.OrdIs 2 s → T.OrdIs 1 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other)
    (hinc02 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 1 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other)
    (hcomp : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 3 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 1 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      Other := by
  rcases T.attached_order_cases hM1 hM2 hP3 hp1 hp2 hp12 hw with
    ⟨t, l, ht, o0, o1, o3, o2⟩ | ⟨s, t, ht, hlt, a, b, c, d⟩ | ⟨s, t, ht, hlt, a, b, c, d⟩ |
    ⟨s, t, ht, hlt, a, b, c, d⟩
  · have h := T.attached_reduction_orders' ht o0 o1 o3 o2 hM1 hM2 hP3 hp1 hp2 hp12 hw hvar
      (fun hl hm => by subst hl; exact halgA t ht o0 o1 o3 o2 hm)
      (fun hl hm => by subst hl; exact halgB t ht o0 o1 o3 o2 hm)
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact hinc01 s t ht hlt a b c d
  · exact hinc02 s t ht hlt a b c d
  · exact hcomp s t ht hlt a b c d

/-- (unconditional algebraicity hypotheses) **Section 4.16, series-level reduction `hred`
(canonical labelling).** Triangle `{0,1,2}` with
equal limiting minus coordinates, attached edge `{0,3}` with equal limiting plus coordinates.
Derived: the order trichotomy and the complete reduction when the three triangle orders agree.
Named hypotheses: `hvar` (the shape varies), `halgA/halgB` (algebraicity clauses of the critical
system, all four orders `s`, `2m = 5s`), and `hinc01`, `hinc02`, `hcomp` (TeX Section `sec:d2-tangent-attached`: the
attached edge and exactly one triangle edge have the maximal order). -/
theorem attached_reduction (Other : Prop)
    (hM1 : T.Mc 1 = T.Mc 0) (hM2 : T.Mc 2 = T.Mc 0) (hP3 : T.Pc 3 = T.Pc 0)
    (hp1 : T.Pc 1 ≠ T.Pc 0) (hp2 : T.Pc 2 ≠ T.Pc 0) (hp12 : T.Pc 2 ≠ T.Pc 1)
    (hw : T.Mc 3 ≠ T.Mc 0)
    (hvar : P.d ((T.Pc 1 - T.Pc 0) / (T.Pc 2 - T.Pc 0)) ≠ 0)
    (halgA : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attA s / (T.attB s - T.attA s)))
    (halgB : ∀ s : ℕ, 0 < s → T.OrdIs 0 s → T.OrdIs 1 s → T.OrdIs 3 s → T.OrdIs 2 s →
      2 * m = 5 * (s : ℤ) →
      IsAlgebraic (IntermediateField.adjoin C {T.Pc 1 - T.Pc 0})
        (T.attB s / (T.attB s - T.attA s)))
    (hinc01 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 0 s → T.OrdIs 2 s → T.OrdIs 1 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other)
    (hinc02 : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 1 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 3 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other)
    (hcomp : ∀ s t : ℕ, 0 < t → t < s → T.OrdIs 3 s → T.OrdIs 2 s → T.OrdIs 0 t → T.OrdIs 1 t →
      AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
        Other) :
    AttachedCase P ∨ AttachedAffineTriangle P ∨ AttachedEqualGeneric P ∨ AttachedCritical P ∨
      Other :=
  T.attached_reduction' Other hM1 hM2 hP3 hp1 hp2 hp12 hw hvar
    (fun s a b c d e f' _ _ _ _ => halgA s a b c d e f')
    (fun s a b c d e f' _ _ _ _ => halgB s a b c d e f') hinc01 hinc02 hcomp

/-! ### Relabelling: from pattern C to the canonical labelling -/

omit [CharZero C] in
/-- **Canonical labelling of pattern C, second disjunct** (triangle in the minus mask, attached
edge in the plus mask): after a permutation of the bodies the triangle is `{0,1,2}` and the
attached edge is `{0,3}`. -/
theorem exists_attached_relabel [DecidableEq F]
    (h : maskCount (eqMask T.Mc) = 3 ∧ IsTransMask (eqMask T.Mc) ∧ maskCount (eqMask T.Pc) = 1 ∧
      ∀ e, eqMask T.Pc e = true → eqMask T.Mc e = false) :
    ∃ σ : Equiv.Perm (Fin 4),
      (T.relabel σ).Mc 1 = (T.relabel σ).Mc 0 ∧ (T.relabel σ).Mc 2 = (T.relabel σ).Mc 0 ∧
      (T.relabel σ).Pc 3 = (T.relabel σ).Pc 0 ∧ (T.relabel σ).Pc 1 ≠ (T.relabel σ).Pc 0 ∧
      (T.relabel σ).Pc 2 ≠ (T.relabel σ).Pc 0 ∧ (T.relabel σ).Pc 2 ≠ (T.relabel σ).Pc 1 ∧
      (T.relabel σ).Mc 3 ≠ (T.relabel σ).Mc 0 := by
  obtain ⟨h3, htr, h1, hdis⟩ := h
  have hPm : maskOfCode (codeOfMask (eqMask T.Pc)) = eqMask T.Pc :=
    funext (maskOfCode_codeOfMask _)
  have hMm : maskOfCode (codeOfMask (eqMask T.Mc)) = eqMask T.Mc :=
    funext (maskOfCode_codeOfMask _)
  have hl := exists_attached_labels (codeOfMask (eqMask T.Pc)) (codeOfMask (eqMask T.Mc))
  rw [hPm, hMm] at hl
  obtain ⟨i, j, k, l, ⟨hij, hik, hil, hjk, hjl, hkl⟩, m1, m2, m3, m4, p1, p2, p3, p4⟩ :=
    hl h3 htr h1 hdis
  obtain ⟨σ, s0, s1, s2, s3⟩ := exists_perm_of_ne i j k l hij hik hil hjk hjl hkl
  rw [eqMask_edgeOfPair _ hij, decide_eq_true_iff] at m1
  rw [eqMask_edgeOfPair _ hik, decide_eq_true_iff] at m2
  rw [eqMask_edgeOfPair _ hil, decide_eq_false_iff_not] at m4
  rw [eqMask_edgeOfPair _ hil, decide_eq_true_iff] at p1
  rw [eqMask_edgeOfPair _ hij, decide_eq_false_iff_not] at p2
  rw [eqMask_edgeOfPair _ hik, decide_eq_false_iff_not] at p3
  rw [eqMask_edgeOfPair _ hjk, decide_eq_false_iff_not] at p4
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [relabel_Mc, relabel_Mc, s0, s1]; exact m1.symm
  · rw [relabel_Mc, relabel_Mc, s0, s2]; exact m2.symm
  · rw [relabel_Pc, relabel_Pc, s0, s3]; exact p1.symm
  · rw [relabel_Pc, relabel_Pc, s0, s1]; exact fun h => p2 h.symm
  · rw [relabel_Pc, relabel_Pc, s0, s2]; exact fun h => p3 h.symm
  · rw [relabel_Pc, relabel_Pc, s1, s2]; exact fun h => p4 h.symm
  · rw [relabel_Mc, relabel_Mc, s0, s3]; exact fun h => m4 h.symm

omit [CharZero C] in
/-- **Canonical labelling of pattern C**: a model with `PatternC (eqMask Pc) (eqMask Mc)` is, after
possibly exchanging the two circular components (`swap`) and relabelling the bodies, in the
canonical labelling of `attached_reduction`. -/
theorem exists_attached_canonical [DecidableEq F] (h : PatternC (eqMask T.Pc) (eqMask T.Mc)) :
    ∃ T' : TangentInertialModel P m,
      (∃ σ : Equiv.Perm (Fin 4), T' = T.relabel σ ∨ T' = T.swap.relabel σ) ∧
      T'.Mc 1 = T'.Mc 0 ∧ T'.Mc 2 = T'.Mc 0 ∧ T'.Pc 3 = T'.Pc 0 ∧ T'.Pc 1 ≠ T'.Pc 0 ∧
      T'.Pc 2 ≠ T'.Pc 0 ∧ T'.Pc 2 ≠ T'.Pc 1 ∧ T'.Mc 3 ≠ T'.Mc 0 := by
  rcases h with h | h
  · obtain ⟨σ, hσ⟩ := T.swap.exists_attached_relabel h
    exact ⟨T.swap.relabel σ, ⟨σ, Or.inr rfl⟩, hσ⟩
  · obtain ⟨σ, hσ⟩ := T.exists_attached_relabel h
    exact ⟨T.relabel σ, ⟨σ, Or.inl rfl⟩, hσ⟩

end TangentInertialModel

end

end DimTwoTangent
end Saari.EqualMass
