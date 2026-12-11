import Saari.EqualMassDimOne.TriangleGauge5

/-!
# Equal-Mass: the gauge-dilated `TriJet` (`0 sorry`)
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

lemma gauge_hs1 (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
    x⁻¹ * ((z⁻¹)^3)^2 * (x * z^8) = z^2 := by
  field_simp

lemma gauge_hz6 (z : K) (hz : z ≠ 0) : z^6 * ((z⁻¹)^3)^2 = 1 := by
  field_simp

lemma gauge_hA (z : K) (hz : z ≠ 0) : z^5 * ((z⁻¹)^3)^4 = (z⁻¹)^7 := by
  field_simp

lemma gauge_hB (z : K) (hz : z ≠ 0) : (z^4)⁻¹ * (z⁻¹)^3 = (z⁻¹)^7 := by
  field_simp

lemma gauge_hC (z : K) (hz : z ≠ 0) : (z^4)⁻¹ = z⁻¹ * (z⁻¹)^3 := by
  field_simp

/-- The gauge-dilated `TriJet`. -/
noncomputable def TriJet.dilate (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
    TriJet K where
  I := T.I.gauge x z
  q := T.q
  h := z^4 * T.h
  w := z^2 * T.w
  X := T.gX x z
  Y := T.gY x z
  Wp := T.gWp x z
  Wm := T.gWm x z
  hz := fun e => by
    rw [TriInit.gauge_zOf]; exact mul_ne_zero (inv_ne_zero hz) (T.hz e)
  hdX := fun e => by
    rw [TriInit.gauge_dX]; exact mul_ne_zero (inv_ne_zero hx) (T.hdX e)
  hdY := fun e => by
    rw [TriInit.gauge_dY]
    exact mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hz)) (T.hdY e)
  hS0 := fun e => by
    rw [TriInit.gauge_S0 _ _ _ hx]; exact mul_ne_zero (pow_ne_zero 2 hz) (T.hS0 e)
  hzS0 := fun e => by
    rw [TriInit.gauge_zOf, TriInit.gauge_S0 _ _ _ hx]
    have h1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    calc (z⁻¹ * T.I.zOf e)^2 * (z^2 * T.I.S0 e)
        = (z⁻¹ * z)^2 * (T.I.zOf e ^ 2 * T.I.S0 e) := by ring
      _ = 1 := by rw [h1, T.hzS0 e]; norm_num
  hd31 := by
    show x⁻¹ * T.I.X0 2 - x⁻¹ * T.I.X0 1 ≠ 0
    rw [← mul_sub]; exact mul_ne_zero (inv_ne_zero hx) T.hd31
  hd30 := by
    show x⁻¹ * T.I.X0 2 - x⁻¹ * T.I.X0 0 ≠ 0
    rw [← mul_sub]; exact mul_ne_zero (inv_ne_zero hx) T.hd30
  hh := mul_ne_zero (pow_ne_zero 4 hz) T.hh
  hb := by
    show bChart (fun i => x⁻¹ * T.I.X0 i) T.q (z^4 * T.h) ≠ 0
    rw [bChart_gauge _ _ _ x z hx T.hd30]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 8 hz) hx) T.hb
  ha := by
    show aChart (fun i => x⁻¹ * T.I.X0 i) T.q (z^4 * T.h) ≠ 0
    rw [aChart_gauge _ _ _ x z hx hz T.hd30 T.hb]
    exact mul_ne_zero (inv_ne_zero hx) T.ha
  hdChart := by
    show 1 - cRatio (fun i => x⁻¹ * T.I.X0 i) * T.q^2 ≠ 0
    rw [cRatio_gauge _ x hx]; exact T.hdChart
  h1Chart := by
    show cRatio (fun i => x⁻¹ * T.I.X0 i) * T.q - 1 ≠ 0
    rw [cRatio_gauge _ x hx]; exact T.h1Chart
  hbound := by
    show triangleBoundary 1 (cRatio (fun i => x⁻¹ * T.I.X0 i))⁻¹
      (4*(1+(cRatio (fun i => x⁻¹ * T.I.X0 i))⁻¹)/3) T.q ≠ 0
    rw [cRatio_gauge _ x hx]; exact T.hbound
  hSext0 := fun i => by
    rw [T.SExt_gauge x z hx hz i]
    simp only [triangleDilation, pow_zero, mul_one]
    exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 4 hz)) (T.hSext0 i)
  hX0f := fun i => by
    show triangleDilation x⁻¹ ((z⁻¹)^3) (T.X i) 0 = x⁻¹ * T.I.X0 i
    simp [triangleDilation, T.hX0f]
  hX1 := fun i => by
    rw [TriInit.gauge_kForce_X0]
    show x⁻¹ * ((z⁻¹)^3)^1 * T.X i 1 = _
    rw [T.hX1 i]; ring
  hY0f := fun i => by
    show triangleDilation (x * z^2) ((z⁻¹)^3) (T.Y i) 0 = (x * z^2) * T.I.Y0 i
    simp [triangleDilation, T.hY0f]
  hY1 := fun i => by
    rw [TriInit.gauge_kForce_Y0]
    show (x * z^2) * ((z⁻¹)^3)^1 * T.Y i 1 = _
    rw [T.hY1 i]; ring
  hWp0 := by
    show triangleDilation x⁻¹ ((z⁻¹)^3) T.Wp 0 = aChart (fun i => x⁻¹ * T.I.X0 i) T.q (z^4 * T.h)
    rw [aChart_gauge _ _ _ x z hx hz T.hd30 T.hb]
    simp only [triangleDilation, pow_zero, mul_one]
    rw [T.hWp0]
  hWm0 := by
    show triangleDilation (x * z^8) ((z⁻¹)^3) T.Wm 0 = bChart (fun i => x⁻¹ * T.I.X0 i) T.q (z^4 * T.h)
    rw [bChart_gauge _ _ _ x z hx T.hd30]
    simp only [triangleDilation, pow_zero, mul_one]
    rw [T.hWm0]
    ring
  hWp1 := by
    simp [TriJet.gWp, triangleDilation, T.hWp1]
  hWm1 := by
    simp [TriJet.gWm, triangleDilation, T.hWm1]
  hWp2 := by
    have h2 := T.hWp2
    have hs1 := gauge_hs1 x z hx hz
    simp only [TriJet.gWp, TriJet.gWm, triangleDilation, pow_zero, mul_one]
    rw [← h2]
    linear_combination ((3/4) * T.Wm 0 * T.Wp 2) * hs1
  hWm2 := by
    have h2 := T.hWm2
    have hs1 := gauge_hs1 x z hx hz
    have hsum : (∑ i, T.gX x z i 0 * T.gY x z i 0) = z^2 * ∑ i, T.X i 0 * T.Y i 0 := by
      simp only [TriJet.gX, TriJet.gY, triangleDilation, pow_zero, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    show (3/4) * T.gWp x z 0 * T.gWm x z 2 = -(∑ i, T.gX x z i 0 * T.gY x z i 0) - z^2 * T.w
    rw [hsum]
    simp only [TriJet.gWp, TriJet.gWm, triangleDilation, pow_zero, mul_one]
    linear_combination (z^2) * h2 + ((3/4) * T.Wp 0 * T.Wm 2) * hs1
  hXk := fun i k hk => T.gauge_hXk x z hx hz i k hk
  hYk := fun i k hk => T.gauge_hYk x z hx hz i k hk
  hWpk := fun k hk => T.gauge_hWpk x z hx hz k hk
  hWmk := fun k hk => T.gauge_hWmk x z hx hz k hk
  hX2c := by
    simp only [TriJet.gX, triangleDilation]
    rw [← Finset.mul_sum, T.hX2c, mul_zero]
  hdet := by
    show triangleInitialDet ((z⁻¹ * T.I.z1)^3) ((z⁻¹ * T.I.z2)^3) ((z⁻¹ * T.I.z3)^3)
      ((T.I.gauge x z).dY 0) ((T.I.gauge x z).dY 1) ≠ 0
    rw [TriInit.gauge_dY, TriInit.gauge_dY, mul_pow, mul_pow, mul_pow,
      triangleInitialDet_scale]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hz))
      (pow_ne_zero 2 (mul_ne_zero hx (pow_ne_zero 2 hz)))) T.hdet
  hinertia := by
    have hz6 := gauge_hz6 z hz
    have hc : cauchySeq (T.gWp x z) (T.gWm x z) 4 =
        (x⁻¹ * (x * z^8)) * ((z⁻¹)^3)^4 * cauchySeq T.Wp T.Wm 4 :=
      triangleDilation_cauchy x⁻¹ (x * z^8) ((z⁻¹)^3) T.Wp T.Wm 4
    have e1 : (∑ i, T.gX x z i 2 * T.gY x z i 0) =
        (x⁻¹ * (x * z^2) * ((z⁻¹)^3)^2) * ∑ i, T.X i 2 * T.Y i 0 := by
      simp only [TriJet.gX, TriJet.gY, triangleDilation, pow_zero, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have e2 : (∑ i, (T.gX x z i 0 * T.gY x z i 2 + T.gX x z i 1 * T.gY x z i 1)) =
        (x⁻¹ * (x * z^2) * ((z⁻¹)^3)^2) * ∑ i, (T.X i 0 * T.Y i 2 + T.X i 1 * T.Y i 1) := by
      simp only [TriJet.gX, TriJet.gY, triangleDilation, pow_zero, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    show (∑ i, T.gX x z i 2 * T.gY x z i 0) =
      -(∑ i, (T.gX x z i 0 * T.gY x z i 2 + T.gX x z i 1 * T.gY x z i 1))
        - (3/4) * cauchySeq (T.gWp x z) (T.gWm x z) 4
    rw [e1, e2, hc]
    linear_combination (x⁻¹ * (x * z^2) * ((z⁻¹)^3)^2) * T.hinertia
      + ((3/4) * cauchySeq T.Wp T.Wm 4 * (x⁻¹ * (x * z^2) * ((z⁻¹)^3)^2)) * hz6
  hpotential1 := by
    have hA := gauge_hA z hz
    have hB := gauge_hB z hz
    have hm : (∑ e, mOffset (T.I.gauge x z) (T.gX x z) (T.gY x z) e) =
        (z^5 * ((z⁻¹)^3)^4) * ∑ e, mOffset T.I T.X T.Y e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ =>
        mOffset_dil T.I (T.I.gauge x z) T.X (T.gX x z) T.Y (T.gY x z) x z ((z⁻¹)^3)
          hx hz rfl (fun e => TriInit.gauge_zOf T.I x z e) (fun i n => rfl)
          (fun i n => rfl) e
    have hr : (∑ i, rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z) i 1) =
        ((z^4)⁻¹ * (z⁻¹)^3) * ∑ i, rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i 1 := by
      rw [T.rExt_fun x z hx hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [triangleDilation, pow_one]
    have hL : (1/2) * ((T.I.gauge x z).z1^3 * (T.I.gauge x z).dY 0 *
          (T.gX x z 1 2 - T.gX x z 0 2)
        + (T.I.gauge x z).z2^3 * (T.I.gauge x z).dY 1 * (T.gX x z 2 2 - T.gX x z 1 2)
        + (T.I.gauge x z).z3^3 * (T.I.gauge x z).dY 2 * (T.gX x z 0 2 - T.gX x z 2 2)) =
        (z⁻¹)^7 * ((1/2) * (T.I.z1^3 * T.I.dY 0 * (T.X 1 2 - T.X 0 2)
          + T.I.z2^3 * T.I.dY 1 * (T.X 2 2 - T.X 1 2)
          + T.I.z3^3 * T.I.dY 2 * (T.X 0 2 - T.X 2 2))) := by
      have hz1 : (T.I.gauge x z).z1 = z⁻¹ * T.I.z1 := rfl
      have hz2 : (T.I.gauge x z).z2 = z⁻¹ * T.I.z2 := rfl
      have hz3 : (T.I.gauge x z).z3 = z⁻¹ * T.I.z3 := rfl
      simp only [hz1, hz2, hz3, TriInit.gauge_dY, TriJet.gX, triangleDilation]
      field_simp
    show (1/2) * ((T.I.gauge x z).z1^3 * (T.I.gauge x z).dY 0 *
          (T.gX x z 1 2 - T.gX x z 0 2)
        + (T.I.gauge x z).z2^3 * (T.I.gauge x z).dY 1 * (T.gX x z 2 2 - T.gX x z 1 2)
        + (T.I.gauge x z).z3^3 * (T.I.gauge x z).dY 2 * (T.gX x z 0 2 - T.gX x z 2 2)) =
      (∑ e, mOffset (T.I.gauge x z) (T.gX x z) (T.gY x z) e) +
        (∑ i, rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
          (T.gWp x z) (T.gWm x z) i 1)
    rw [hL, hm, hr, hA, hB]
    linear_combination ((z⁻¹)^7) * T.hpotential1
  hpot := fun m hm => by
    have hC := gauge_hC z hz
    rw [T.rInt_fun x z hx hz, T.rExt_fun x z hx hz]
    simp only [triangleDilation]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hC]
    linear_combination (z⁻¹ * ((z⁻¹)^3)^(m+1)) * T.hpot m hm

end FiniteInertialLaurentModel
end Saari.EqualMass
