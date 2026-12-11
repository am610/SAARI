import SaariVerification.InfinityAdjacentTimedCoefficients
import SaariVerification.InfinityAdjacentTimedSeriesExclusion
import SaariVerification.DerivationModuloPowers

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 15600000 in
/-- The critical timed Newton equations and the exact potential identity
are inconsistent at the paired exterior pole. The recurrence supplies
the required finite position and velocity regularity. -/
theorem infinity_adjacent_timed_newton_series_false
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m s n : ℕ) (hs : 0 < s)
    (u τ : Aˣ) (U : A) (ext : F⟦X⟧) (p v : Fin 6 → F⟦X⟧) (r : Fin 2 → F⟦X⟧) :
    let f := algebraMap A F
    let δ : Derivation k F F := (f (τ : A))⁻¹ • D
    let E := powerSeriesCoefficientDerivation δ
    let rate := v 0
    let T : Derivation k F⟦X⟧ F⟦X⟧ := rate • E
    let N := s + n + 1
    let force := infinityAdjacentDelayedForce s p r
    (∀ x : F, D x = 0 → x ∈ f.range) →
    (∀ j : ℤ, j < 0 → ∀ a : Aˣ, ∃ b : Aˣ,
      D (f z ^ j * f (a : A)) = f z ^ (j - (m + 1 : ℕ)) * f (b : A)) →
    (∀ i, coeff F 0 (p i) ∈ f.range) → (∀ i, coeff F 0 (v i) ∈ f.range) →
    (∀ i, D (coeff F 0 (p i)) ∈ f.range) → (∀ i, D (coeff F 0 (v i)) ∈ f.range) →
    coeff F 0 rate = f (τ : A) → coeff F 0 (r 0) = f (u : A) → coeff F 0 (r 1) = -f (u : A) →
    r 0 ^ 2 = p 0 * p 4 → r 1 ^ 2 = p 1 * p 5 →
    (∀ i, (X : F⟦X⟧) ^ N ∣ T (p i) - v i) → (∀ i, (X : F⟦X⟧) ^ N ∣ T (v i) - force i) →
    (X : F⟦X⟧) ^ N ∣ p 0 * p 4 - p 1 * p 5 -
      X ^ s * ((r 0 - r 1) * r 0 * r 1 * (C F (f U) - X ^ n * ext)) →
    coeff F 0 ext ∉ f.range → False := by
  intro f δ E rate T N force hConst hStep hP₀ hV₀ hDP₀ hDV₀ hτ hU hV hSq₀ hSq₁ hPos hAcc hPot hExt
  let units : Fin 2 → Aˣ := ![u, -u]
  have hUnits (i : Fin 2) : coeff F 0 (r i) = f (units i : A) := by
    fin_cases i
    · exact hU
    · change coeff F 0 (r 1) = f (↑(-u : Aˣ) : A)
      rw [Units.val_neg, map_neg, hV]
  have hCut : (X : F⟦X⟧) ^ (n + 1 + 1) ∣ X ^ N := pow_dvd_pow _ (by omega)
  have hReg := infinity_adjacent_timed_coefficients_regular D hz m hStep s (n + 1) hs τ p v r units 0
    hP₀ hV₀ hDP₀ hDV₀ hUnits hSq₀ hSq₁ hτ (fun i => hCut.trans (hPos i)) (fun i => hCut.trans (hAcc i))
  have hP (i : Fin 6) : RegularPowerSeriesCoefficients f (p i) n :=
    fun j hj => (hReg j (by omega) i).1
  have hVreg (i : Fin 6) : RegularPowerSeriesCoefficients f (T (p i)) n := by
    obtain ⟨a, ha⟩ := hPos i
    intro j hj
    have he := congrArg (coeff F j) ha
    rw [map_sub, coeff_X_pow_mul', if_neg (by omega)] at he
    rw [sub_eq_zero.mp he]
    exact (hReg j (by omega) i).2 (by omega)
  have hX : T (X : F⟦X⟧) = 0 := by
    change rate * E (X : F⟦X⟧) = 0
    rw [show E (X : F⟦X⟧) = 0 from powerSeriesCoefficientDerivation_X δ, mul_zero]
  have hPosAcc (i : Fin 6) : (X : F⟦X⟧) ^ N ∣ T (T (p i)) - force i := by
    have ha := Ideal.mem_span_singleton.mp (derivation_preserves_horizontal_power T hX N
      (Ideal.mem_span_singleton.mpr (hPos i)))
    rw [map_sub T] at ha
    convert dvd_add ha (hAcc i) using 1
    ring
  have hRate : (X : F⟦X⟧) ^ N ∣ E rate := by
    have h := hAcc 0
    have he : force 0 = 0 := by simp [force, infinityAdjacentDelayedForce]
    rw [he, sub_zero] at h
    change (X : F⟦X⟧) ^ N ∣ rate * E rate at h
    have hC : constantCoeff F rate ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hτ]
      exact (τ.isUnit.map f).ne_zero
    have hInv := PowerSeries.mul_inv_cancel rate hC
    have hR := dvd_mul_of_dvd_left h rate⁻¹
    rw [show rate * E rate * rate⁻¹ = E rate by linear_combination E rate * hInv] at hR
    exact hR
  have hConst' (x : F) (hx : δ x = 0) : x ∈ f.range := by
    change (f (τ : A))⁻¹ * D x = 0 at hx
    exact hConst x ((mul_eq_zero.mp hx).resolve_left (inv_ne_zero (τ.isUnit.map f).ne_zero))
  have hStep' (j : ℤ) (hj : j < 0) (a : Aˣ) : ∃ b : Aˣ,
      δ (f z ^ j * f (a : A)) = f z ^ (j - (m + 1 : ℕ)) * f (b : A) := by
    obtain ⟨b, hb⟩ := hStep j hj a
    refine ⟨τ⁻¹ * b, ?_⟩
    change (f (τ : A))⁻¹ * D (f z ^ j * f (a : A)) = _
    rw [hb, Units.val_mul, map_mul, map_units_inv]
    ring
  have hTwo : IsUnit (2 : A) := by
    rw [← map_ofNat (algebraMap k A) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  refine infinity_adjacent_timed_series_false δ hz m s n hTwo u τ U rate ext (p 0) (p 1) (p 4) (p 5) r
    hConst' hStep' hτ hRate hU hV hSq₀ hSq₁ (hP 0) (hP 1) (hP 4) (hP 5)
    (hVreg 0) (hVreg 1) (hVreg 4) (hVreg 5) ?_ ?_ ?_ ?_ hPot hExt
  · change (X : F⟦X⟧) ^ N ∣ T (T (p 0))
    have he : force 0 = 0 := by simp [force, infinityAdjacentDelayedForce]
    simpa only [he, sub_zero] using hPosAcc 0
  · change (X : F⟦X⟧) ^ N ∣ T (T (p 1))
    have he : force 1 = 0 := by simp [force, infinityAdjacentDelayedForce]
    simpa only [he, sub_zero] using hPosAcc 1
  · change (X : F⟦X⟧) ^ N ∣ T (T (p 4)) - X ^ s * (-p 1 * (r 1)⁻¹ ^ 3)
    have he : force 4 = X ^ s * (-p 1 * (r 1)⁻¹ ^ 3) := by simp [force, infinityAdjacentDelayedForce, neg_mul]
    simpa only [he] using hPosAcc 4
  · change (X : F⟦X⟧) ^ N ∣ T (T (p 5)) - X ^ s * (-p 0 * (r 0)⁻¹ ^ 3)
    have he : force 5 = X ^ s * (-p 0 * (r 0)⁻¹ ^ 3) := by simp [force, infinityAdjacentDelayedForce, neg_mul]
    simpa only [he] using hPosAcc 5

end SaariVerification
