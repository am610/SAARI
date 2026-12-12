import Saari.EqualMassDimTwo.TangentSeriesDisjoint

/-!
# Equal-Mass (`no_dim_two`): Section 4.3 for an inertial tangential model (`0 sorry`)

Order bookkeeping between the raw Laurent-series Newton system `TangentInertialModel` (`X = z^{-m} D`)
and the divided power-series system `DisjointCore` of `Saari.EqualMassDimTwo.TangentSeriesDisjoint`:

* `TangentInertialModel.exists_disjointCore`: if the binary `{0,1}` has signed length of order `n > 0`,
  the four exterior reciprocals are regular and the plus component of the binary is large, then
  `δ = 2m - 3n ≥ 0` (Section 4.3, `sec:d2-tangent-binaries`) and the divided system exists;
* `TangentInertialModel.false_disjoint_same_axis`, `false_disjoint_opposite_axes`: Section 4.3 for
  the raw model (no tangential divisor with two disjoint nontrue binaries and a curve as distance
  image), with the named hypotheses `hvar` (not both limiting components constant) and `halg`
  (`δ = 0`: algebraic dependence on the divisor curve).
-/

namespace Saari.EqualMass
namespace DimTwoTangent

open Finset

section

variable {C F : Type*} [Field C] [CharZero C] [Field F] [Algebra C F]

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ F
local notation "ev" => PowerSeries.constantCoeff (R := F)

omit [CharZero C] [Algebra C F] in
theorem ofPS_injective : Function.Injective ofPS := HahnSeries.ofPowerSeries_injective

omit [CharZero C] in
theorem serD2_ofPS (d : Derivation C F F) (g : PowerSeries F) :
    serD d (serD d (ofPS g)) = ofPS (psD d (psD d g)) := by
  rw [serD_ofPowerSeries, serD_ofPowerSeries]

/-- The four force sums, written out. -/
theorem force_sum {R : Type*} [CommRing R] (rr : Fin 6 → R) (f : Fin 4 → R) :
    (∑ j ∈ univ.erase (0 : Fin 4), rr (edgeOfPair 0 j) ^ 3 * (f j - f 0) =
      rr 0 ^ 3 * (f 1 - f 0) + rr 1 ^ 3 * (f 2 - f 0) + rr 2 ^ 3 * (f 3 - f 0)) ∧
    (∑ j ∈ univ.erase (1 : Fin 4), rr (edgeOfPair 1 j) ^ 3 * (f j - f 1) =
      rr 0 ^ 3 * (f 0 - f 1) + rr 3 ^ 3 * (f 2 - f 1) + rr 4 ^ 3 * (f 3 - f 1)) ∧
    (∑ j ∈ univ.erase (2 : Fin 4), rr (edgeOfPair 2 j) ^ 3 * (f j - f 2) =
      rr 5 ^ 3 * (f 3 - f 2) + rr 1 ^ 3 * (f 0 - f 2) + rr 3 ^ 3 * (f 1 - f 2)) ∧
    (∑ j ∈ univ.erase (3 : Fin 4), rr (edgeOfPair 3 j) ^ 3 * (f j - f 3) =
      rr 5 ^ 3 * (f 2 - f 3) + rr 2 ^ 3 * (f 0 - f 3) + rr 4 ^ 3 * (f 1 - f 3)) := by
  have e01 : edgeOfPair 0 1 = 0 := rfl
  have e02 : edgeOfPair 0 2 = 1 := rfl
  have e03 : edgeOfPair 0 3 = 2 := rfl
  have e10 : edgeOfPair 1 0 = 0 := rfl
  have e12 : edgeOfPair 1 2 = 3 := rfl
  have e13 : edgeOfPair 1 3 = 4 := rfl
  have e20 : edgeOfPair 2 0 = 1 := rfl
  have e21 : edgeOfPair 2 1 = 3 := rfl
  have e23 : edgeOfPair 2 3 = 5 := rfl
  have e30 : edgeOfPair 3 0 = 2 := rfl
  have e31 : edgeOfPair 3 1 = 4 := rfl
  have e32 : edgeOfPair 3 2 = 5 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four, e01, e02, e03]; ring
  · rw [Finset.sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four, e10, e12, e13]; ring
  · rw [Finset.sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four, e20, e21, e23]; ring
  · rw [Finset.sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four, e30, e31, e32]; ring

omit [CharZero C] in
/-- Newton's equations of the raw model in divided power-series form, up to the factor
`z^{2m - 3n}`. -/
theorem newton_transfer (d : Derivation C F F) (m : ℤ) (n : ℕ) (rr : Fin 6 → LaurentSeries F)
    (Xn s0 s1 x1 x2 x3 x4 : PowerSeries F)
    (hXn : HahnSeries.single (n : ℤ) (1 : F) = ofPS Xn)
    (h0 : HahnSeries.single (n : ℤ) (1 : F) * rr 0 = ofPS s0)
    (h5 : HahnSeries.single (n : ℤ) (1 : F) * rr 5 = ofPS s1)
    (h1 : rr 1 = ofPS x1) (h2 : rr 2 = ofPS x2) (h3 : rr 3 = ofPS x3) (h4 : rr 4 = ofPS x4)
    (f : Fin 4 → LaurentSeries F) (ff : Fin 4 → PowerSeries F) (hf : ∀ i, f i = ofPS (ff i))
    (hN : ∀ i, serD d (serD d (f i)) = HahnSeries.single (2 * m) (1 : F) *
      ∑ j ∈ univ.erase i, rr (edgeOfPair i j) ^ 3 * (f j - f i)) :
    ofPS (psD d (psD d (ff 0))) = HahnSeries.single (2 * m - 3 * n) (1 : F) *
      ofPS (s0 ^ 3 * (ff 1 - ff 0) + Xn ^ 3 * (x1 ^ 3 * (ff 2 - ff 0) + x2 ^ 3 * (ff 3 - ff 0))) ∧
    ofPS (psD d (psD d (ff 1))) = HahnSeries.single (2 * m - 3 * n) (1 : F) *
      ofPS (s0 ^ 3 * (ff 0 - ff 1) + Xn ^ 3 * (x3 ^ 3 * (ff 2 - ff 1) + x4 ^ 3 * (ff 3 - ff 1))) ∧
    ofPS (psD d (psD d (ff 2))) = HahnSeries.single (2 * m - 3 * n) (1 : F) *
      ofPS (s1 ^ 3 * (ff 3 - ff 2) + Xn ^ 3 * (x1 ^ 3 * (ff 0 - ff 2) + x3 ^ 3 * (ff 1 - ff 2))) ∧
    ofPS (psD d (psD d (ff 3))) = HahnSeries.single (2 * m - 3 * n) (1 : F) *
      ofPS (s1 ^ 3 * (ff 2 - ff 3) + Xn ^ 3 * (x2 ^ 3 * (ff 0 - ff 3) + x4 ^ 3 * (ff 1 - ff 3))) := by
  have hk : (HahnSeries.single (2 * m) (1 : F) : LaurentSeries F) =
      HahnSeries.single (2 * m - 3 * n) (1 : F) * (HahnSeries.single (n : ℤ) (1 : F)) ^ 3 := by
    have e : (2 * m : ℤ) = (2 * m - 3 * n) + ((n : ℤ) + n + n) := by ring
    rw [pow_three', HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      HahnSeries.single_mul_single, mul_one, mul_one, mul_one, ← e]
  obtain ⟨F0, F1, F2, F3⟩ := force_sum rr f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← serD2_ofPS, ← hf 0, hN 0, F0, hk]
    simp only [map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h1, ← h2, ← hXn]; ring
  · rw [← serD2_ofPS, ← hf 1, hN 1, F1, hk]
    simp only [map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h0, ← h3, ← h4, ← hXn]; ring
  · rw [← serD2_ofPS, ← hf 2, hN 2, F2, hk]
    simp only [map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h5, ← h1, ← h3, ← hXn]; ring
  · rw [← serD2_ofPS, ← hf 3, hN 3, F3, hk]
    simp only [map_add, map_mul, map_pow, map_sub]
    rw [← hf 0, ← hf 1, ← hf 2, ← hf 3, ← h5, ← h2, ← h4, ← hXn]; ring

namespace TangentInertialModel

variable {P : FlowCoeff C F} {m : ℤ} (T : TangentInertialModel P m)

/-- limiting large component of the binary `{0,1}` (plus) in the frame of `W`. -/
noncomputable def hh : F := -(T.Pc 1 - T.Pc 0) / (T.Pc 0 + T.Pc 1)
/-- limiting large component of the binary `{2,3}`, plus component. -/
noncomputable def kS : F := (T.Pc 3 - T.Pc 2) / (T.Pc 0 + T.Pc 1)
/-- limiting large component of the binary `{2,3}`, minus component. -/
noncomputable def kO : F := (T.Mc 3 - T.Mc 2) / (T.Mc 0 + T.Mc 1)

/-- **Order bookkeeping of Section 4.3** (Section `sec:d2-tangent-binaries`): for a binary `{0,1}` of length order
`n > 0` with large plus component and regular exterior reciprocals, `δ = 2m - 3n ≥ 0` and the
divided power-series system exists. -/
theorem exists_disjointCore {n : ℕ} (hn : 0 < n)
    (hr0 : (T.rr 0).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (hlarge : (T.p 1 - T.p 0).coeff 0 ≠ 0) :
    ∃ (δ : ℕ) (K : DisjointCore P n δ), 2 * m = (δ : ℤ) + 3 * n ∧
      (∀ i, ofPS (K.pp i) = T.p i) ∧ (∀ i, ofPS (K.qq i) = T.q i) := by
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap C F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  choose pp hpp using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.p i)).mp (T.hp_reg i)
  choose qq hqq using fun i => (zero_le_orderTop_iff_exists_powerSeries (T.q i)).mp (T.hq_reg i)
  obtain ⟨x1, hx1⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 1 (by decide) (by decide))
  obtain ⟨x2, hx2⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 2 (by decide) (by decide))
  obtain ⟨x3, hx3⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 3 (by decide) (by decide))
  obtain ⟨x4, hx4⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp (hext 4 (by decide) (by decide))
  obtain ⟨Xn, hXnd⟩ : ∃ Xn : PowerSeries F, Xn = PowerSeries.X ^ n := ⟨_, rfl⟩
  have hXn : HahnSeries.single (n : ℤ) (1 : F) = ofPS Xn := by
    rw [hXnd]; exact (HahnSeries.ofPowerSeries_X_pow n).symm
  have hevXn : ev Xn = 0 := by
    rw [hXnd, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
  have hne : T.rr 0 ≠ 0 := by
    intro h; rw [h, HahnSeries.orderTop_zero] at hr0; exact WithTop.top_ne_coe hr0
  have ho : (T.rr 0).order = -(n : ℤ) := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [hr0] at this; exact_mod_cast this
  have hreg0 : 0 ≤ (HahnSeries.single (n : ℤ) (1 : F) * T.rr 0).orderTop := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, hr0, ← WithTop.coe_add]
    simp
  obtain ⟨s0, hs0⟩ := (zero_le_orderTop_iff_exists_powerSeries _).mp hreg0
  have hs0u : ev s0 ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, ← hs0, HahnSeries.coeff_single_mul, one_mul, zero_sub, ← ho]
    exact fun h => hne (HahnSeries.coeff_order_eq_zero.mp h)
  obtain ⟨s1, hs1d⟩ : ∃ s1 : PowerSeries F,
      s1 = Xn * (PowerSeries.C (algebraMap C F T.U) - (x1 + x2 + x3 + x4)) - s0 := ⟨_, rfl⟩
  have hs1 : HahnSeries.single (n : ℤ) (1 : F) * T.rr 5 = ofPS s1 := by
    have hU := T.hU
    rw [Fin.sum_univ_six] at hU
    rw [hs1d, map_sub, map_mul, map_sub, map_add, map_add, map_add, HahnSeries.ofPowerSeries_C,
      ← hx1, ← hx2, ← hx3, ← hx4, ← hs0, ← hXn]
    linear_combination (HahnSeries.single (n : ℤ) (1 : F)) * hU
  obtain ⟨np0, np1, np2, np3⟩ :=
    newton_transfer P.d m n T.rr Xn s0 s1 x1 x2 x3 x4 hXn hs0 hs1 hx1 hx2 hx3 hx4 T.p pp hpp T.hNp
  obtain ⟨nq0, nq1, nq2, nq3⟩ :=
    newton_transfer P.d m n T.rr Xn s0 s1 x1 x2 x3 x4 hXn hs0 hs1 hx1 hx2 hx3 hx4 T.q qq hqq T.hNq
  have ha1 : ev (pp 1 - pp 0) ≠ 0 := by
    rw [← coeff_zero_ofPowerSeries, map_sub, ← hpp 1, ← hpp 0]; exact hlarge
  by_cases hk : 0 ≤ 2 * m - 3 * (n : ℤ)
  · obtain ⟨δ, hδ⟩ := Int.eq_ofNat_of_zero_le hk
    have hsδ : (HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) : LaurentSeries F) =
        ofPS (PowerSeries.X ^ δ) := by
      rw [hδ]; exact (HahnSeries.ofPowerSeries_X_pow δ).symm
    rw [hsδ, ← map_mul] at np0 np1 np2 np3 nq0 nq1 nq2 nq3
    have ep0 := ofPS_injective np0
    have ep1 := ofPS_injective np1
    have ep2 := ofPS_injective np2
    have ep3 := ofPS_injective np3
    have eq0 := ofPS_injective nq0
    have eq1 := ofPS_injective nq1
    have eq2 := ofPS_injective nq2
    have eq3 := ofPS_injective nq3
    have hZ0 : T.rr 0 ^ 2 * ((T.p 1 - T.p 0) * (T.q 1 - T.q 0)) = 1 := T.hZr 0
    have hZ1 : T.rr 1 ^ 2 * ((T.p 2 - T.p 0) * (T.q 2 - T.q 0)) = 1 := T.hZr 1
    have hZ2 : T.rr 2 ^ 2 * ((T.p 3 - T.p 0) * (T.q 3 - T.q 0)) = 1 := T.hZr 2
    have hZ3 : T.rr 3 ^ 2 * ((T.p 2 - T.p 1) * (T.q 2 - T.q 1)) = 1 := T.hZr 3
    have hZ4 : T.rr 4 ^ 2 * ((T.p 3 - T.p 1) * (T.q 3 - T.q 1)) = 1 := T.hZr 4
    have hZ5 : T.rr 5 ^ 2 * ((T.p 3 - T.p 2) * (T.q 3 - T.q 2)) = 1 := T.hZr 5
    have hX2 : (PowerSeries.X : PowerSeries F) ^ (2 * n) = Xn ^ 2 := by rw [hXnd]; ring
    have hX3 : ∀ a : ℕ, (PowerSeries.X : PowerSeries F) ^ (a + 3 * n) =
        PowerSeries.X ^ a * Xn ^ 3 := by intro a; rw [hXnd]; ring
    have hsum_p := T.hp_sum
    have hsum_q := T.hq_sum
    have hI := T.hinertia
    rw [Fin.sum_univ_four] at hsum_p hsum_q hI
    refine ⟨δ,
      { pp := pp, qq := qq, s := ![s0, s1], ex := ![![x1, x2], ![x3, x4]], U := T.U, hn := hn,
        hp_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3]; exact hsum_p),
        hq_sum := ofPS_injective (by
          simp only [map_add, map_zero]; rw [← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hsum_q),
        hinertia := ofPS_injective (by
          simp only [map_add, map_mul, map_one]
          rw [← hpp 0, ← hpp 1, ← hpp 2, ← hpp 3, ← hqq 0, ← hqq 1, ← hqq 2, ← hqq 3]; exact hI),
        hs0 := ofPS_injective (by
          show ofPS (s0 ^ 2 * ((pp 1 - pp 0) * (qq 1 - qq 0))) = ofPS (PowerSeries.X ^ (2 * n))
          rw [hX2]
          simp only [map_mul, map_pow, map_sub]
          rw [← hpp 0, ← hpp 1, ← hqq 0, ← hqq 1, ← hs0, ← hXn]
          linear_combination (HahnSeries.single (n : ℤ) (1 : F)) ^ 2 * hZ0),
        hs1 := ofPS_injective (by
          show ofPS (s1 ^ 2 * ((pp 3 - pp 2) * (qq 3 - qq 2))) = ofPS (PowerSeries.X ^ (2 * n))
          rw [hX2]
          simp only [map_mul, map_pow, map_sub]
          rw [← hpp 2, ← hpp 3, ← hqq 2, ← hqq 3, ← hs1, ← hXn]
          linear_combination (HahnSeries.single (n : ℤ) (1 : F)) ^ 2 * hZ5),
        hs0_unit := hs0u,
        hex00 := ofPS_injective (by
          show ofPS (x1 ^ 2 * ((pp 2 - pp 0) * (qq 2 - qq 0))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 0, ← hpp 2, ← hqq 0, ← hqq 2, ← hx1]; exact hZ1),
        hex01 := ofPS_injective (by
          show ofPS (x2 ^ 2 * ((pp 3 - pp 0) * (qq 3 - qq 0))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 0, ← hpp 3, ← hqq 0, ← hqq 3, ← hx2]; exact hZ2),
        hex10 := ofPS_injective (by
          show ofPS (x3 ^ 2 * ((pp 2 - pp 1) * (qq 2 - qq 1))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 2, ← hqq 1, ← hqq 2, ← hx3]; exact hZ3),
        hex11 := ofPS_injective (by
          show ofPS (x4 ^ 2 * ((pp 3 - pp 1) * (qq 3 - qq 1))) = ofPS 1
          simp only [map_mul, map_pow, map_sub, map_one]
          rw [← hpp 1, ← hpp 3, ← hqq 1, ← hqq 3, ← hx4]; exact hZ4),
        hU := by
          show s0 + s1 = PowerSeries.X ^ n *
            (PowerSeries.C (algebraMap C F T.U) - (x1 + x2 + x3 + x4))
          rw [hs1d, hXnd]; ring,
        hNp0 := by
          show psD P.d (psD P.d (pp 0)) = PowerSeries.X ^ δ * (s0 ^ 3 * (pp 1 - pp 0)) +
            PowerSeries.X ^ (δ + 3 * n) * (x1 ^ 3 * (pp 2 - pp 0) + x2 ^ 3 * (pp 3 - pp 0))
          rw [ep0, hX3]; ring,
        hNp1 := by
          show psD P.d (psD P.d (pp 1)) = PowerSeries.X ^ δ * (s0 ^ 3 * (pp 0 - pp 1)) +
            PowerSeries.X ^ (δ + 3 * n) * (x3 ^ 3 * (pp 2 - pp 1) + x4 ^ 3 * (pp 3 - pp 1))
          rw [ep1, hX3]; ring,
        hNp2 := by
          show psD P.d (psD P.d (pp 2)) = PowerSeries.X ^ δ * (s1 ^ 3 * (pp 3 - pp 2)) +
            PowerSeries.X ^ (δ + 3 * n) * (x1 ^ 3 * (pp 0 - pp 2) + x3 ^ 3 * (pp 1 - pp 2))
          rw [ep2, hX3]; ring,
        hNp3 := by
          show psD P.d (psD P.d (pp 3)) = PowerSeries.X ^ δ * (s1 ^ 3 * (pp 2 - pp 3)) +
            PowerSeries.X ^ (δ + 3 * n) * (x2 ^ 3 * (pp 0 - pp 3) + x4 ^ 3 * (pp 1 - pp 3))
          rw [ep3, hX3]; ring,
        hNq0 := by
          show psD P.d (psD P.d (qq 0)) = PowerSeries.X ^ δ * (s0 ^ 3 * (qq 1 - qq 0)) +
            PowerSeries.X ^ (δ + 3 * n) * (x1 ^ 3 * (qq 2 - qq 0) + x2 ^ 3 * (qq 3 - qq 0))
          rw [eq0, hX3]; ring,
        hNq1 := by
          show psD P.d (psD P.d (qq 1)) = PowerSeries.X ^ δ * (s0 ^ 3 * (qq 0 - qq 1)) +
            PowerSeries.X ^ (δ + 3 * n) * (x3 ^ 3 * (qq 2 - qq 1) + x4 ^ 3 * (qq 3 - qq 1))
          rw [eq1, hX3]; ring,
        hNq2 := by
          show psD P.d (psD P.d (qq 2)) = PowerSeries.X ^ δ * (s1 ^ 3 * (qq 3 - qq 2)) +
            PowerSeries.X ^ (δ + 3 * n) * (x1 ^ 3 * (qq 0 - qq 2) + x3 ^ 3 * (qq 1 - qq 2))
          rw [eq2, hX3]; ring,
        hNq3 := by
          show psD P.d (psD P.d (qq 3)) = PowerSeries.X ^ δ * (s1 ^ 3 * (qq 2 - qq 3)) +
            PowerSeries.X ^ (δ + 3 * n) * (x2 ^ 3 * (qq 0 - qq 3) + x4 ^ 3 * (qq 1 - qq 3))
          rw [eq3, hX3]; ring },
      by rw [← hδ]; ring, fun i => (hpp i).symm, fun i => (hqq i).symm⟩
  · exfalso
    rw [not_le] at hk
    obtain ⟨j, hj⟩ := Int.exists_eq_neg_ofNat hk.le
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0] at hj; simp at hj; omega
      · exact h0
    have hsj : (HahnSeries.single (j : ℤ) (1 : F) : LaurentSeries F) *
        HahnSeries.single (2 * m - 3 * (n : ℤ)) (1 : F) = 1 := by
      rw [HahnSeries.single_mul_single, hj, mul_one]; simp
    have hXj : (HahnSeries.single (j : ℤ) (1 : F) : LaurentSeries F) = ofPS (PowerSeries.X ^ j) :=
      (HahnSeries.ofPowerSeries_X_pow j).symm
    have e0 : PowerSeries.X ^ j * psD P.d (psD P.d (pp 0)) =
        s0 ^ 3 * (pp 1 - pp 0) + Xn ^ 3 * (x1 ^ 3 * (pp 2 - pp 0) + x2 ^ 3 * (pp 3 - pp 0)) := by
      apply ofPS_injective
      rw [map_mul, np0, ← hXj, ← mul_assoc, hsj, one_mul]
    have e1 : PowerSeries.X ^ j * psD P.d (psD P.d (pp 1)) =
        s0 ^ 3 * (pp 0 - pp 1) + Xn ^ 3 * (x3 ^ 3 * (pp 2 - pp 1) + x4 ^ 3 * (pp 3 - pp 1)) := by
      apply ofPS_injective
      rw [map_mul, np1, ← hXj, ← mul_assoc, hsj, one_mul]
    have h := congrArg ev (congrArg₂ (· - ·) e1 e0)
    simp only [map_sub, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X, hevXn] at h
    rw [zero_pow (by omega : j ≠ 0)] at h
    rw [map_sub] at ha1
    have h' : 2 * (ev s0 ^ 3 * (ev (pp 1) - ev (pp 0))) = 0 := by linear_combination h
    exact (mul_ne_zero h2F (mul_ne_zero (pow_ne_zero 3 hs0u) ha1)) h'

omit [CharZero C] in
theorem ev_eq_Pc {f : PowerSeries F} {i : Fin 4} (h : ofPS f = T.p i) : ev f = T.Pc i := by
  rw [← coeff_zero_ofPowerSeries, h]; rfl

omit [CharZero C] in
theorem ev_eq_Mc {f : PowerSeries F} {i : Fin 4} (h : ofPS f = T.q i) : ev f = T.Mc i := by
  rw [← coeff_zero_ofPowerSeries, h]; rfl

/-- **Section 4.3 for the raw inertial flow-box model, same axis.** Two disjoint binaries `{0,1}`,
`{2,3}`: the first has length order `n > 0`, the exterior reciprocals are regular, both binaries
are large in the plus component. With the limiting components `hh, kS` not both constant and (for
`2m = 3n`) `kS` algebraic over `C(hh)`: contradiction. -/
theorem false_disjoint_same_axis {n : ℕ} (hn : 0 < n)
    (hr0 : (T.rr 0).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (h1 : T.Pc 1 - T.Pc 0 ≠ 0) (h2 : T.Pc 3 - T.Pc 2 ≠ 0)
    (hvar : ¬(P.d T.hh = 0 ∧ P.d T.kS = 0))
    (halg : 2 * m = 3 * (n : ℤ) → IsAlgebraic (IntermediateField.adjoin C {T.hh}) T.kS) :
    False := by
  obtain ⟨δ, K, hm, hp, hq⟩ := T.exists_disjointCore hn hr0 hext
    (by rw [HahnSeries.coeff_sub]; exact h1)
  have eh : K.h = T.hh := by
    simp only [DisjointCore.h, DisjointCore.cp, map_sub, map_add, T.ev_eq_Pc (hp _), hh]
  have ek : K.kS = T.kS := by
    simp only [DisjointCore.kS, DisjointCore.cp, map_sub, map_add, T.ev_eq_Pc (hp _), kS]
  refine K.false_same_axis ?_ ?_ ?_ ?_
  · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h1
  · rw [map_sub, T.ev_eq_Pc (hp 3), T.ev_eq_Pc (hp 2)]; exact h2
  · rw [eh, ek]; exact hvar
  · intro hδ; rw [eh, ek]; exact halg (by rw [hm, hδ]; simp)

/-- **Section 4.3 for the raw inertial flow-box model, opposite axes** (second binary large in the
minus component). -/
theorem false_disjoint_opposite_axes {n : ℕ} (hn : 0 < n)
    (hr0 : (T.rr 0).orderTop = ((-(n : ℤ) : ℤ) : WithTop ℤ))
    (hext : ∀ e : Fin 6, e ≠ 0 → e ≠ 5 → 0 ≤ (T.rr e).orderTop)
    (h1 : T.Pc 1 - T.Pc 0 ≠ 0) (h2 : T.Mc 3 - T.Mc 2 ≠ 0)
    (hvar : ¬(P.d T.hh = 0 ∧ P.d T.kO = 0))
    (halg : 2 * m = 3 * (n : ℤ) → IsAlgebraic (IntermediateField.adjoin C {T.hh}) T.kO) :
    False := by
  obtain ⟨δ, K, hm, hp, hq⟩ := T.exists_disjointCore hn hr0 hext
    (by rw [HahnSeries.coeff_sub]; exact h1)
  have eh : K.h = T.hh := by
    simp only [DisjointCore.h, DisjointCore.cp, map_sub, map_add, T.ev_eq_Pc (hp _), hh]
  have ek : K.kO = T.kO := by
    simp only [DisjointCore.kO, DisjointCore.cq, map_sub, map_add, T.ev_eq_Mc (hq _), kO]
  refine K.false_opposite_axes ?_ ?_ ?_ ?_
  · rw [map_sub, T.ev_eq_Pc (hp 1), T.ev_eq_Pc (hp 0)]; exact h1
  · rw [map_sub, T.ev_eq_Mc (hq 3), T.ev_eq_Mc (hq 2)]; exact h2
  · rw [eh, ek]; exact hvar
  · intro hδ; rw [eh, ek]; exact halg (by rw [hm, hδ]; simp)

omit [CharZero C] in
/-- Exchange of the two circular components (complex conjugation of the frame): reduces a binary
that is large in the minus component to the plus case. -/
noncomputable def swap : TangentInertialModel P m where
  p := T.q
  q := T.p
  rr := T.rr
  U := T.U
  hp_reg := T.hq_reg
  hq_reg := T.hp_reg
  hp_sum := T.hq_sum
  hq_sum := T.hp_sum
  hinertia := by rw [← T.hinertia]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  hZr := fun e => by rw [mul_comm (T.q _ - T.q _)]; exact T.hZr e
  hU := T.hU
  hNp := T.hNq
  hNq := T.hNp

end TangentInertialModel

/-- **Gauge transfer** (Section 4.3, `sec:d2-tangent-binaries`): if `E' = w E` (rotation factor, `w = ± i ω`),
`v = p' + w p` and `v' + w v = f` (covariant Newton equations in the rotating frame), then the
inertial component `E p` satisfies `(E p)'' = E f`. -/
theorem gauge_newton {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (D : Derivation K R R)
    {E w p v f : R} (hE : D E = w * E) (hv : v = D p + w * p) (ha : D v + w * v = f) :
    D (D (E * p)) = E * f := by
  have h1 : D (E * p) = E * v := by
    rw [D.leibniz, hE, hv]; simp only [smul_eq_mul]; ring
  rw [h1, D.leibniz, hE, ← ha]; simp only [smul_eq_mul]; ring

end

end DimTwoTangent
end Saari.EqualMass
