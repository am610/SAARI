import Mathlib.Analysis.Complex.Basic
import SaariVerification.RectangleCriticalCertificates
import SaariVerification.RectangleLargeModularCertificates

namespace SaariVerification

open Polynomial

/-- An exact modular certificate excludes a common complex root of
integer polynomials once the first leading coefficient is a unit
modulo the certificate prime. -/
theorem no_common_complex_root_of_modular_coprime {p : ℕ} [Fact p.Prime]
    (H R : ℤ[X]) (hLead : (Int.castRingHom (ZMod p)) H.leadingCoeff ≠ 0)
    (hCoprime : IsCoprime (H.map (Int.castRingHom (ZMod p))) (R.map (Int.castRingHom (ZMod p))))
    (u : ℂ) (hRoot : H.eval₂ (Int.castRingHom ℂ) u = 0) :
    R.eval₂ (Int.castRingHom ℂ) u ≠ 0 := by
  intro hR
  have hc := coprime_over_fractionField_of_specialization_left (K := ℚ)
    (Int.castRingHom (ZMod p)) H R hLead hCoprime
  let ev : ℚ[X] →ₐ[ℚ] ℂ := aeval u
  have hMap : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  have he (f : ℤ[X]) : ev (f.map (algebraMap ℤ ℚ)) = f.eval₂ (Int.castRingHom ℂ) u := by
    rw [show ev (f.map (algebraMap ℤ ℚ)) = eval₂ (algebraMap ℚ ℂ) u (f.map (algebraMap ℤ ℚ)) from rfl,
      eval₂_map, hMap]
  obtain ⟨P, Q, hPQ⟩ := hc
  have hOne := congrArg ev hPQ
  simp only [map_add, map_mul, map_one, he, hRoot, hR, mul_zero, add_zero, zero_ne_one] at hOne

namespace RectangleCertificates

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem pZeroCritical_no_common_complex_root (R : ℤ[X])
    (hR : R.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (pZeroCriticalResultant.map (Nat.castRingHom (ZMod 101))))
    (u : ℂ) (hu : (polynomialOfCoefficients pZeroCriticalParameterCoefficients).eval₂
      (Int.castRingHom ℂ) u = 0) :
    R.eval₂ (Int.castRingHom ℂ) u ≠ 0 := by
  apply no_common_complex_root_of_modular_coprime _ R (p := 101) _ _ u hu
  · unfold pZeroCriticalParameterCoefficients
    rw [leadingCoeff_polynomialOfCoefficients_append _ (by decide : (3 : ℤ) ≠ 0)]
    decide
  · rw [map_polynomialOfCoefficients, ← pZeroCriticalParameter_reduction, hR]
    exact pZeroCritical_modularCoprime

theorem qZeroCritical_no_common_complex_root (R : ℤ[X])
    (hR : R.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (qZeroCriticalResultant.map (Nat.castRingHom (ZMod 101))))
    (u : ℂ) (hu : (polynomialOfCoefficients qZeroCriticalParameterCoefficients).eval₂
      (Int.castRingHom ℂ) u = 0) :
    R.eval₂ (Int.castRingHom ℂ) u ≠ 0 := by
  apply no_common_complex_root_of_modular_coprime _ R (p := 101) _ _ u hu
  · unfold qZeroCriticalParameterCoefficients
    rw [leadingCoeff_polynomialOfCoefficients_append _ (by decide : (1 : ℤ) ≠ 0)]
    decide
  · rw [map_polynomialOfCoefficients, ← qZeroCriticalParameter_reduction, hR]
    exact qZeroCritical_modularCoprime

theorem pZeroLarge_no_common_complex_root (H R : ℤ[X])
    (hLead : (Int.castRingHom (ZMod 101)) H.leadingCoeff ≠ 0)
    (hH : H.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (pZeroLargeParameter.map (Nat.castRingHom (ZMod 101))))
    (hR : R.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (pZeroLargeResultant.map (Nat.castRingHom (ZMod 101))))
    (u : ℂ) (hu : H.eval₂ (Int.castRingHom ℂ) u = 0) :
    R.eval₂ (Int.castRingHom ℂ) u ≠ 0 :=
  no_common_complex_root_of_modular_coprime H R hLead (hH.symm ▸ hR.symm ▸ pZeroLarge_modularCoprime) u hu

theorem qZeroLarge_no_common_complex_root (H R : ℤ[X])
    (hLead : (Int.castRingHom (ZMod 101)) H.leadingCoeff ≠ 0)
    (hH : H.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (qZeroLargeParameter.map (Nat.castRingHom (ZMod 101))))
    (hR : R.map (Int.castRingHom (ZMod 101)) =
      polynomialOfCoefficients (qZeroLargeResultant.map (Nat.castRingHom (ZMod 101))))
    (u : ℂ) (hu : H.eval₂ (Int.castRingHom ℂ) u = 0) :
    R.eval₂ (Int.castRingHom ℂ) u ≠ 0 :=
  no_common_complex_root_of_modular_coprime H R hLead (hH.symm ▸ hR.symm ▸ qZeroLarge_modularCoprime) u hu

end RectangleCertificates
end SaariVerification
