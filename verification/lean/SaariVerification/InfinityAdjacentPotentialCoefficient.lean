import SaariVerification.PowerSeriesLocalCoefficients

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option maxHeartbeats 5000000 in
/-- At the first exterior-potential degree, the divided square
difference has a polar coefficient if the interior jets are regular.
The nonzero coefficient multiplying the exterior sum is the signed
cube of the common leading interior length times two. -/
theorem infinity_adjacent_potential_coefficient_is_pole
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [Field F] [Algebra k A]
    (f : A →+* F) (s n : ℕ) (b : Aˣ) (U : A) (u v E P : F⟦X⟧)
    (hu : coeff F 0 u = f (b : A)) (hv : coeff F 0 v = -f (b : A))
    (hUreg : RegularPowerSeriesCoefficients f u n) (hVreg : RegularPowerSeriesCoefficients f v n)
    (hExterior : coeff F 0 E ∉ f.range)
    (hPotential : P = X ^ s * ((u - v) * u * v * (C F (f U) - X ^ n * E))) :
    coeff F (s + n) P ∉ f.range := by
  intro hRegular
  let W := (u - v) * u * v
  have hW : RegularPowerSeriesCoefficients f W n := ((hUreg.sub hVreg).mul hUreg).mul hVreg
  have hW₀ : coeff F 0 W = -2 * f (b : A) ^ 3 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [W, map_mul, map_sub, ← coeff_zero_eq_constantCoeff_apply, hu, hv]
    ring
  have hLeadUnit : IsUnit ((-2 : A) * (b : A) ^ 3) := by
    have hTwo : IsUnit (-2 : A) := by
      simpa only [map_neg, map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (-2 : k) ≠ 0)).map (algebraMap k A)
    exact hTwo.mul (b.isUnit.pow 3)
  let c := hLeadUnit.unit
  have hc : f (c : A) = coeff F 0 W := by
    rw [hLeadUnit.unit_spec, hW₀, map_mul, map_pow, map_neg, map_ofNat]
  have hShift : coeff F (s + n) P = coeff F n (W * (C F (f U) - X ^ n * E)) := by
    rw [hPotential, coeff_X_pow_mul']
    have hs : s ≤ s + n := Nat.le_add_right s n
    rw [if_pos hs, Nat.add_sub_cancel_left]
  have hCoeff : coeff F (s + n) P = coeff F n W * f U - coeff F 0 W * coeff F 0 E := by
    rw [hShift, mul_sub, map_sub, coeff_mul_C]
    have he : W * (X ^ n * E) = X ^ n * (W * E) := by ring
    rw [he, coeff_X_pow_mul', if_pos (le_refl n), Nat.sub_self]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
  have hTerm : coeff F n W * f U ∈ f.range := f.range.mul_mem (hW n le_rfl) ⟨U, rfl⟩
  have hMul : coeff F 0 W * coeff F 0 E ∈ f.range := by
    have he := f.range.sub_mem hTerm hRegular
    rwa [hCoeff, sub_sub_cancel] at he
  have hInv : (f (c : A))⁻¹ ∈ f.range := ⟨↑c⁻¹, map_units_inv f c⟩
  rw [← hc] at hMul
  have hCancel := f.range.mul_mem hInv hMul
  rw [← mul_assoc, inv_mul_cancel₀ (c.isUnit.map f).ne_zero, one_mul] at hCancel
  exact hExterior hCancel

end SaariVerification
