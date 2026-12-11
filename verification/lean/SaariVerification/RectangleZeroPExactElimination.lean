import SaariVerification.RectangleZeroPGenericExpected
import SaariVerification.RectangleZeroPGenericLargeClosed
import SaariVerification.RectangleZeroPCriticalSingleFactor

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

private theorem genericNumerator_vanishes
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (r : ℂ)
    (c : GenericTaylorFactor) (hSc : c.scalar ≠ 0) (rows : List (List ℤ))
    (hδ : zeroPGenericDenominator.eval₂ (eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) r ≠ 0)
    (h : (genericExpected c rows).eval₂ (eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) r = 0) :
    (bivariateOfCoefficientRows rows).eval₂ (eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)) r = 0 := by
  simp only [genericExpected, eval₂_mul, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hδ (c.eval_ne_zero hSc t ht ht₁))

/-- The order-six, order-eight and order-ten polynomial identities
reduce every physical zero-mode state to the critical parameter. -/
theorem zeroP_critical_of_generic_replays
    (hReplay6 : zeroPGenericScaledEvenRemainder 6 = genericExpected genericSixthFactor pZeroGenericSixthRows)
    (hReplay8 : zeroPGenericScaledEvenRemainder 8 = genericExpected genericEighthFactor pZeroGenericEighthRows)
    (hReplay10 : zeroPGenericScaledEvenRemainder 10 = genericExpected genericTenthFactor pZeroGenericTenthRows)
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (htSq : t ^ 2 + 2 * t - 1 ≠ 0)
    (B C₀ Q : ℂ) (hB : B ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![B, C₀, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    zeroPCriticalParameter.eval₂ (Int.castRingHom ℂ) (t : ℂ) = 0 := by
  let u := (t : ℂ)
  let e := eval₂RingHom (Int.castRingHom ℂ) u
  let r := C₀ / B
  have hc := zeroPRatioQuadratic_cramer t ht ht₁ B C₀ Q hB
    (fun n hn h₇ => hTests n hn (h₇.trans (by decide)))
  change 16 * u * zeroPRatioQuadratic.eval₂ e r * B ^ 2 =
    (u + 1) ^ 2 * (u ^ 2 + 1) * e zeroPCriticalParameter at hc
  by_cases hδ : zeroPGenericDenominator.eval₂ e r = 0
  · have hd : zeroPGenericDenominator.eval₂ e r = 16 * u * zeroPRatioQuadratic.eval₂ e r := by
      unfold zeroPGenericDenominator
      simp only [eval₂_mul, eval₂_C, eval₂_ofNat, map_mul, map_ofNat, coe_eval₂RingHom, eval₂_X, e]
    rw [← hd, hδ, zero_mul] at hc
    have hUp : u + 1 ≠ 0 := by
      dsimp only [u]
      exact_mod_cast (by positivity : 0 < t + 1).ne'
    have hDiag : u ^ 2 + 1 ≠ 0 := by
      dsimp only [u]
      exact_mod_cast (by positivity : 0 < t ^ 2 + 1).ne'
    exact (mul_eq_zero.mp hc.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hUp) hDiag)
  · have hV (n : ℕ) (hn : 0 < n) (hn₁ : n ≤ 10) : (zeroPGenericScaledEvenRemainder n).eval₂ e r = 0 :=
      zeroPGenericScaledRemainder_vanishes t ht ht₁ B C₀ Q hB hTests n hn hn₁
    have h6 : pZeroGenericSixthPolynomial.eval₂ e r = 0 :=
      genericNumerator_vanishes t ht ht₁ r _ (by decide) _ hδ (hReplay6 ▸ hV 6 (by decide) (by decide))
    have h8 : pZeroGenericEighthPolynomial.eval₂ e r = 0 :=
      genericNumerator_vanishes t ht ht₁ r _ (by decide) _ hδ (hReplay8 ▸ hV 8 (by decide) (by decide))
    have h10 : pZeroGenericTenthPolynomial.eval₂ e r = 0 :=
      genericNumerator_vanishes t ht ht₁ r _ (by decide) _ hδ (hReplay10 ▸ hV 10 (by decide) (by decide))
    rcases zeroP_generic_parameter_of_numerators t ht ht₁ htSq r h6 h8 with hH | hL
    · exact hH
    · exact (zeroP_generic_large_no_common_root u r hL h6 h10).elim

end SaariVerification.NewtonianTrajectory.RectangleCertificate
