import Saari.EqualMassDimOne.TriangleGauge4

/-!
# Equal-Mass: gauge covariance of the Newton relations (`0 sorry`)
-/

open scoped LaurentSeries
set_option linter.unusedSectionVars false

namespace Saari.EqualMass
namespace FiniteInertialLaurentModel

variable {K : Type*} [Field K] [CharZero K]

lemma gauge_hcoef (z : K) (hz : z ≠ 0) :
    (((z^4)⁻¹ / ((z⁻¹)^3))^3 : K) = (z⁻¹)^3 := by
  field_simp

lemma TriJet.rInt_fun (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
    rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z) =
      fun e => triangleDilation z⁻¹ ((z⁻¹)^3) (rIntJet T.I T.X T.Y e) :=
  funext fun e => T.rInt_gauge x z hx hz e

lemma TriJet.rExt_fun (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) :
    rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z) (T.gWp x z) (T.gWm x z) =
      fun i => triangleDilation (z^4)⁻¹ ((z⁻¹)^3) (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm i) :=
  funext fun i => T.rExt_gauge x z hx hz i

lemma TriJet.gauge_hXk (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (i : Fin 3)
    (k : ℕ) (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * T.gX x z i k =
      FpInt (rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z)) (T.gX x z) i (k-1) +
      FpExt (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gX x z) (T.gWp x z) i (k-1) := by
  have hb : ((z⁻¹)^3 : K) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hz)
  have hF1 : FpInt (rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z)) (T.gX x z) i (k-1) =
      triangleDilation ((z⁻¹)^3 * x⁻¹) ((z⁻¹)^3)
        (fun n => FpInt (rIntJet T.I T.X T.Y) T.X i n) (k-1) := by
    rw [T.rInt_fun x z hx hz]
    exact FpInt_dil z⁻¹ x⁻¹ ((z⁻¹)^3) (rIntJet T.I T.X T.Y) T.X i (k-1)
  have hF2 : FpExt (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gX x z) (T.gWp x z) i (k-1) =
      triangleDilation ((((z^4)⁻¹ / ((z⁻¹)^3))^3) * x⁻¹) ((z⁻¹)^3)
        (fun n => FpExt (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp i n) (k-1) := by
    rw [T.rExt_fun x z hx hz]
    exact FpExt_dil (z^4)⁻¹ x⁻¹ ((z⁻¹)^3) hb
      (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp i (k-1)
  rw [hF1, hF2, gauge_hcoef z hz]
  have hk' := T.hXk i k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk' ⊢
  simp only [TriJet.gX, triangleDilation]
  linear_combination (x⁻¹ * ((z⁻¹)^3)^(j+1)) * hk'

lemma TriJet.gauge_hYk (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (i : Fin 3)
    (k : ℕ) (hk : 2 ≤ k) :
    (((k:K)+2)*(k:K)/4) * T.gY x z i k =
      FmInt (rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z)) (T.gY x z) i (k-1) +
      FmExt (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gY x z) (T.gWm x z) i (k+1) := by
  have hb : ((z⁻¹)^3 : K) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hz)
  have hF1 : FmInt (rIntJet (T.I.gauge x z) (T.gX x z) (T.gY x z)) (T.gY x z) i (k-1) =
      triangleDilation ((z⁻¹)^3 * (x * z^8) * ((z⁻¹)^3)^2) ((z⁻¹)^3)
        (fun n => FmInt (rIntJet T.I T.X T.Y) T.Y i n) (k-1) := by
    rw [T.rInt_fun x z hx hz, T.gY_eq x z hz]
    exact FmInt_dil z⁻¹ (x * z^8) ((z⁻¹)^3) (rIntJet T.I T.X T.Y) T.Y i (k-1)
  have hF2 : FmExt (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gY x z) (T.gWm x z) i (k+1) =
      triangleDilation ((((z^4)⁻¹ / ((z⁻¹)^3))^3) * (x * z^8)) ((z⁻¹)^3)
        (fun n => FmExt (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm i n) (k+1) := by
    rw [T.rExt_fun x z hx hz, T.gY_eq x z hz]
    exact FmExt_dil (z^4)⁻¹ (x * z^8) ((z⁻¹)^3) hb
      (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm i (k+1)
  rw [hF1, hF2, gauge_hcoef z hz]
  have hk' := T.hYk i k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk' ⊢
  simp only [TriJet.gY, triangleDilation]
  rw [← gauge_hb2 x z hz]
  linear_combination ((x * z^8) * ((z⁻¹)^3)^2 * ((z⁻¹)^3)^(j+1)) * hk'

lemma TriJet.gauge_hWpk (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (k : ℕ)
    (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * T.gWp x z k =
      -(4/3) * WpForce (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gX x z) (T.gWp x z) (k-1) := by
  have hb : ((z⁻¹)^3 : K) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hz)
  have hF : WpForce (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gX x z) (T.gWp x z) (k-1) =
      triangleDilation ((((z^4)⁻¹ / ((z⁻¹)^3))^3) * x⁻¹) ((z⁻¹)^3)
        (fun n => WpForce (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp n) (k-1) := by
    rw [T.rExt_fun x z hx hz]
    exact WpForce_dil (z^4)⁻¹ x⁻¹ ((z⁻¹)^3) hb
      (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.X T.Wp (k-1)
  rw [hF, gauge_hcoef z hz]
  have hk' := T.hWpk k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk' ⊢
  simp only [TriJet.gWp, triangleDilation]
  linear_combination (x⁻¹ * ((z⁻¹)^3)^(j+1)) * hk'

lemma TriJet.gauge_hWmk (T : TriJet K) (x z : K) (hx : x ≠ 0) (hz : z ≠ 0) (k : ℕ)
    (hk : 3 ≤ k) :
    ((k:K)*((k:K)-2)/4) * T.gWm x z k =
      -(4/3) * WmForce (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gY x z) (T.gWm x z) (k-1) := by
  have hb : ((z⁻¹)^3 : K) ≠ 0 := pow_ne_zero 3 (inv_ne_zero hz)
  have hF : WmForce (rExtJet (T.I.gauge x z) T.q (z^4 * T.h) (T.gX x z) (T.gY x z)
        (T.gWp x z) (T.gWm x z)) (T.gY x z) (T.gWm x z) (k-1) =
      triangleDilation ((((z^4)⁻¹ / ((z⁻¹)^3))^3) * (x * z^8)) ((z⁻¹)^3)
        (fun n => WmForce (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm n) (k-1) := by
    rw [T.rExt_fun x z hx hz, T.gY_eq x z hz]
    exact WmForce_dil (z^4)⁻¹ (x * z^8) ((z⁻¹)^3) hb
      (rExtJet T.I T.q T.h T.X T.Y T.Wp T.Wm) T.Y T.Wm (k-1)
  rw [hF, gauge_hcoef z hz]
  have hk' := T.hWmk k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk' ⊢
  simp only [TriJet.gWm, triangleDilation]
  linear_combination ((x * z^8) * ((z⁻¹)^3)^(j+1)) * hk'

end FiniteInertialLaurentModel
end Saari.EqualMass
