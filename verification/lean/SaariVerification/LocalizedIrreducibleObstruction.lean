import SaariVerification.LocalizedModularCoprimality

namespace SaariVerification

open Polynomial

private theorem primitive_dvd_of_rational_dvd (H a : ℤ[X]) (hPrim : H.IsPrimitive)
    (hDvd : H.map (Int.castRingHom ℚ) ∣ a.map (Int.castRingHom ℚ)) : H ∣ a := by
  by_cases ha : a = 0
  · rw [ha]
    exact dvd_zero _
  have hContent : (Int.castRingHom ℚ) a.content ≠ 0 := by
    exact (map_ne_zero_iff _ Int.cast_injective).mpr (content_eq_zero_iff.not.mpr ha)
  have hmap : a.map (Int.castRingHom ℚ) =
      C ((Int.castRingHom ℚ) a.content) * a.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [a.eq_C_content_mul_primPart]
    simp only [Polynomial.map_mul, map_C]
  have hAssoc := associated_unit_mul_left (a.primPart.map (Int.castRingHom ℚ))
    (C ((Int.castRingHom ℚ) a.content)) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hContent))
  rw [hmap] at hDvd
  exact ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast H a.primPart hPrim (isPrimitive_primPart _)).mpr
    (hDvd.trans hAssoc.dvd)).trans (primPart_dvd a)

private theorem rational_dvd_of_common_root (H a : ℤ[X])
    (hIrr : Irreducible (H.map (Int.castRingHom ℚ))) (t : ℂ)
    (ht : H.eval₂ (Int.castRingHom ℂ) t = 0)
    (ha : a.eval₂ (Int.castRingHom ℂ) t = 0) :
    H.map (Int.castRingHom ℚ) ∣ a.map (Int.castRingHom ℚ) := by
  apply hIrr.dvd_iff_not_isCoprime.mpr
  intro hc
  let ev : ℚ[X] →ₐ[ℚ] ℂ := aeval t
  have he (f : ℤ[X]) : ev (f.map (Int.castRingHom ℚ)) = f.eval₂ (Int.castRingHom ℂ) t := by
    change eval₂ (algebraMap ℚ ℂ) t _ = _
    rw [eval₂_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  obtain ⟨P, Q, hPQ⟩ := hc
  have h := congrArg ev hPQ
  simp only [map_add, map_mul, map_one, he, ht, ha, mul_zero, add_zero, zero_ne_one] at h

/-- An irreducible primitive parameter needs only one modular image
where it vanishes and the localized obstruction is a unit. -/
theorem localized_nonzero_at_irreducible_complex_root_of_unit
    {S : Type*} [CommRing S] [Nontrivial S] (D H : ℤ[X])
    (hPrim : H.IsPrimitive) (hIrr : Irreducible (H.map (Int.castRingHom ℚ)))
    (f : ℤ[X] →+* S) (hH : f H = 0) (hD : IsUnit (f D)) (w : Localization.Away D)
    (hw : IsUnit ((IsLocalization.Away.lift D (g := f) hD : Localization.Away D →+* S) w))
    (t : ℂ) (hRoot : H.eval₂ (Int.castRingHom ℂ) t = 0) (ht : D.eval₂ (Int.castRingHom ℂ) t ≠ 0) :
    (IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht) :
      Localization.Away D →+* ℂ) w ≠ 0 := by
  let red : Localization.Away D →+* S := IsLocalization.Away.lift D (g := f) hD
  let ev : Localization.Away D →+* ℂ :=
    IsLocalization.Away.lift D (g := eval₂RingHom (Int.castRingHom ℂ) t) (isUnit_iff_ne_zero.mpr ht)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj D w
  have hMod : red w * f D ^ n = f a := by
    simpa only [red, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg red ha
  have hUnit : IsUnit (f a) := hMod ▸ hw.mul (hD.pow n)
  have hComplex : ev w * (D.eval₂ (Int.castRingHom ℂ) t) ^ n = a.eval₂ (Int.castRingHom ℂ) t := by
    simpa only [ev, map_mul, map_pow, IsLocalization.Away.lift_eq, coe_eval₂RingHom] using congrArg ev ha
  intro hZero
  rw [hZero, zero_mul] at hComplex
  have hDvd := primitive_dvd_of_rational_dvd H a hPrim
    (rational_dvd_of_common_root H a hIrr t hRoot hComplex.symm)
  obtain ⟨c, hc⟩ := hDvd
  rw [hc, map_mul, hH, zero_mul] at hUnit
  exact hUnit.ne_zero rfl

end SaariVerification
