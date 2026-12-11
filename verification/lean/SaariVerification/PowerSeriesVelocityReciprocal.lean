import SaariVerification.PowerSeriesLocalCoefficients
import SaariVerification.PowerSeriesCoefficientDerivation

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option maxHeartbeats 7300000 in
/-- The derivative of a cubed inverse length is regular through the
same degree as the two circular factors and their velocities, provided
the signed length has a unit initial coefficient. -/
theorem powerSeries_velocity_inverse_cube_regular
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k F]
    (f : A →+* F) (T : Derivation k F⟦X⟧ F⟦X⟧) (N : ℕ)
    (hTwo : IsUnit (2 : A)) (u : Aˣ) (r p q : F⟦X⟧)
    (hUnit : coeff F 0 r = f (u : A)) (hSq : r ^ 2 = p * q)
    (hp : RegularPowerSeriesCoefficients f p N) (hq : RegularPowerSeriesCoefficients f q N)
    (hTp : RegularPowerSeriesCoefficients f (T p) N) (hTq : RegularPowerSeriesCoefficients f (T q) N) :
    RegularPowerSeriesCoefficients f (T (r⁻¹ ^ 3)) N := by
  have hC (t : A) : RegularPowerSeriesCoefficients f (C F (f t)) N := by
    intro j _
    rw [coeff_C]
    split_ifs
    · exact ⟨t, rfl⟩
    · exact f.range.zero_mem
  have hAdd {p q : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p N)
      (hq : RegularPowerSeriesCoefficients f q N) : RegularPowerSeriesCoefficients f (p + q) N := by
    intro i hi
    rw [map_add]
    exact f.range.add_mem (hp i hi) (hq i hi)
  have hNeg {p : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p N) :
      RegularPowerSeriesCoefficients f (-p) N := by
    intro i hi
    rw [map_neg]
    exact f.range.neg_mem (hp i hi)
  have hSquare : RegularPowerSeriesCoefficients f (r ^ 2) N := by rw [hSq]; exact hp.mul hq
  have hr := powerSeries_signed_square_root_coefficients_regular f hTwo r u hUnit N hSquare
  have hInv := powerSeries_reciprocal_coefficients_regular f r u hUnit N hr
  have hDsq : RegularPowerSeriesCoefficients f (T (r ^ 2)) N := by
    rw [hSq, T.leibniz, smul_eq_mul, smul_eq_mul]
    exact hAdd (hp.mul hTq) (hq.mul hTp)
  have hUnit₀ : constantCoeff F r ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hUnit]
    exact (u.map f.toMonoidHom).ne_zero
  have hInvProd : r⁻¹ * r = 1 := PowerSeries.inv_mul_cancel r hUnit₀
  let b := hTwo.unit
  let c := C F (f (↑b⁻¹ : A))
  have hc : c * 2 = 1 := by
    have h := congrArg ((C F).comp f) (Units.inv_mul b)
    change C F (f ((↑b⁻¹ : A) * (b : A))) = C F (f 1) at h
    simpa only [c, b, hTwo.unit_spec, map_mul, map_one, map_ofNat] using h
  have hTr : T r = c * r⁻¹ * T (r ^ 2) := by
    rw [T.leibniz_pow, two_nsmul, pow_one, smul_eq_mul]
    calc
      _ = (c * 2) * (r⁻¹ * r) * T r := by rw [hc, hInvProd, one_mul, one_mul]
      _ = _ := by ring
  have hTrReg : RegularPowerSeriesCoefficients f (T r) N := by
    rw [hTr]
    exact ((hC _).mul hInv).mul hDsq
  have hTInv : T r⁻¹ = -(r⁻¹ * r⁻¹ * T r) := by
    have h := congrArg T hInvProd
    rw [T.leibniz, T.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination r⁻¹ * h - T r⁻¹ * hInvProd
  have hTInvReg : RegularPowerSeriesCoefficients f (T r⁻¹) N := by
    rw [hTInv]
    exact hNeg ((hInv.mul hInv).mul hTrReg)
  rw [T.leibniz_pow, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, pow_two]
  have hThree : RegularPowerSeriesCoefficients f (3 : F⟦X⟧) N := by
    simpa only [map_ofNat] using hC 3
  exact hThree.mul ((hInv.mul hInv).mul hTInvReg)

end SaariVerification
