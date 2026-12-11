import SaariVerification.RectangleZeroPCriticalIrreducibility
import SaariVerification.LocalizedIrreducibleObstruction

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private theorem zeroPCriticalParameter_primitive : zeroPCriticalParameter.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r h
  have h0 := (C_dvd_iff_dvd_coeff _ _).mp h 0
  have h1 := (C_dvd_iff_dvd_coeff _ _).mp h 1
  rw [zeroPCriticalParameter, coeff_polynomialOfCoefficients] at h0 h1
  have h₀ : r ∣ (-3 : ℤ) := h0
  have h₁ : r ∣ (-2 : ℤ) := h1
  exact isUnit_iff_dvd_one.mpr (show r ∣ (-2 : ℤ) - (-3 : ℤ) from dvd_sub h₁ h₀)

private theorem primitive_irreducible_of_leading_reduction {F : Type*} [Field F]
    (f : ℤ →+* F) (H : ℤ[X]) (hPrim : H.IsPrimitive) (hLead : f H.leadingCoeff ≠ 0)
    (hIrr : Irreducible (H.map f)) : Irreducible H := by
  refine ⟨fun h => hIrr.not_isUnit (h.map (Polynomial.mapRingHom f)), fun a b h => ?_⟩
  have hLeadMul : f a.leadingCoeff * f b.leadingCoeff ≠ 0 := by
    simpa only [h, leadingCoeff_mul, map_mul] using hLead
  have hUnit (q : ℤ[X]) (hq : q ∣ H) (hLeadQ : f q.leadingCoeff ≠ 0) (hu : IsUnit (q.map f)) :
      IsUnit q := by
    have hDeg : q.natDegree = 0 := by
      rw [← natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero f hLeadQ)]
      exact natDegree_eq_zero_of_isUnit hu
    have he : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hDeg
    have hQ : (C (q.coeff 0) : ℤ[X]) ∣ H := he ▸ hq
    rw [he]
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hPrim) (q.coeff 0) hQ)
  have hFac : H.map f = a.map f * b.map f := by rw [h, Polynomial.map_mul]
  rcases hIrr.isUnit_or_isUnit hFac with ha | hb
  · exact Or.inl (hUnit a ⟨b, h⟩ (left_ne_zero_of_mul hLeadMul) ha)
  · exact Or.inr (hUnit b ⟨a, h.trans (mul_comm _ _)⟩ (right_ne_zero_of_mul hLeadMul) hb)

theorem zeroPCriticalParameter_rat_irreducible :
    Irreducible (zeroPCriticalParameter.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast zeroPCriticalParameter_primitive).mp
  exact primitive_irreducible_of_leading_reduction (Int.castRingHom (ZMod 11)) _
    zeroPCriticalParameter_primitive (by rw [zeroPCriticalParameter_leadingCoeff]; decide)
      zeroPCriticalParameter_mod11_irreducible

/-- One checked modular norm rules out the last mode at the critical
parameter, using irreducibility over the rationals. -/
theorem zeroP_critical_false_of_single_unit {S : Type*} [CommRing S] [Nontrivial S]
    (f : ℤ[X] →+* S) (hH : f zeroPCriticalParameter = 0) (hU : IsUnit (f zeroPCriticalUnit))
    (hNorm : IsUnit ((IsLocalization.Away.lift zeroPCriticalUnit (g := f) hU :
      ZeroPCriticalLocalization →+* S) zeroPCriticalLocalizedNorm))
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hCritical : zeroPCriticalParameter.eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  have h := localized_nonzero_at_irreducible_complex_root_of_unit zeroPCriticalUnit zeroPCriticalParameter
    zeroPCriticalParameter_primitive zeroPCriticalParameter_rat_irreducible f hH hU zeroPCriticalLocalizedNorm
    hNorm (t : ℂ) hCritical (zeroPCriticalUnit_physical_ne_zero t ht ht₁)
  exact h (zeroPCriticalLocalizedNorm_physical_zero t ht ht₁ B C₀ Q hB hCritical hTests)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
