import SaariVerification.InfinityAdjacentPotentialCoefficient
import SaariVerification.InfinityAdjacentThirdCoefficient
import SaariVerification.InfinityAdjacentThirdForceCoefficients

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

set_option maxHeartbeats 13700000 in
/-- The first exterior potential coefficient cannot satisfy the tangent
four-pole force equations at the affine coefficient place. The potential
forces a pole in the square difference while the two delayed forces make
its third timed derivative regular. -/
theorem infinity_adjacent_timed_series_false
    {k A F : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m s n : ℕ)
    (hTwo : IsUnit (2 : A)) (u τ : Aˣ) (U : A)
    (rate ext h l a b : F⟦X⟧) (r : Fin 2 → F⟦X⟧) :
    let f := algebraMap A F
    let E := powerSeriesCoefficientDerivation D
    let T : Derivation k F⟦X⟧ F⟦X⟧ := rate • E
    let N := s + n + 1
    let W := (r 0 - r 1) * r 0 * r 1
    (∀ x : F, D x = 0 → x ∈ f.range) →
    (∀ j : ℤ, j < 0 → ∀ a : Aˣ, ∃ b : Aˣ,
      D (f z ^ j * f (a : A)) = f z ^ (j - (m + 1 : ℕ)) * f (b : A)) →
    coeff F 0 rate = f (τ : A) → (X : F⟦X⟧) ^ N ∣ E rate →
    coeff F 0 (r 0) = f (u : A) → coeff F 0 (r 1) = -f (u : A) →
    r 0 ^ 2 = h * a → r 1 ^ 2 = l * b →
    RegularPowerSeriesCoefficients f h n → RegularPowerSeriesCoefficients f l n →
    RegularPowerSeriesCoefficients f a n → RegularPowerSeriesCoefficients f b n →
    RegularPowerSeriesCoefficients f (T h) n → RegularPowerSeriesCoefficients f (T l) n →
    RegularPowerSeriesCoefficients f (T a) n → RegularPowerSeriesCoefficients f (T b) n →
    (X : F⟦X⟧) ^ N ∣ T (T h) → (X : F⟦X⟧) ^ N ∣ T (T l) →
    (X : F⟦X⟧) ^ N ∣ T (T a) - X ^ s * (-l * (r 1)⁻¹ ^ 3) →
    (X : F⟦X⟧) ^ N ∣ T (T b) - X ^ s * (-h * (r 0)⁻¹ ^ 3) →
    (X : F⟦X⟧) ^ N ∣ h * a - l * b - X ^ s * (W * (C F (f U) - X ^ n * ext)) →
    coeff F 0 ext ∉ f.range → False := by
  intro f E T N W hConst hStep hRate₀ hRate hU hV hSquare₀ hSquare₁
    hReg lReg aReg bReg hVel lVel aVel bVel hLarge lLarge hSmall lSmall hPotential hExt
  let units : Fin 2 → Aˣ := ![u, -u]
  have hUnits (i : Fin 2) : coeff F 0 (r i) = f (units i : A) := by
    fin_cases i
    · exact hU
    · change coeff F 0 (r 1) = f (↑(-u : Aˣ) : A)
      rw [Units.val_neg, map_neg, hV]
  have hR₀ := powerSeries_signed_square_root_coefficients_regular f hTwo (r 0) u hU n
    (by rw [hSquare₀]; exact hReg.mul aReg)
  have hR₁ := powerSeries_signed_square_root_coefficients_regular f hTwo (r 1) (-u) (hUnits 1) n
    (by rw [hSquare₁]; exact lReg.mul bReg)
  let Q : F⟦X⟧ := X ^ s * (W * (C F (f U) - X ^ n * ext))
  have hQ := infinity_adjacent_potential_coefficient_is_pole (k := k) f s n u U (r 0) (r 1) ext
    Q hU hV hR₀ hR₁ hExt rfl
  have hP : coeff F (s + n) (h * a - l * b) ∉ f.range := by
    obtain ⟨w, hw⟩ := hPotential
    have hZero : coeff F (s + n) ((X : F⟦X⟧) ^ N * w) = 0 := by
      rw [coeff_X_pow_mul', if_neg (by omega)]
    have he := congrArg (coeff F (s + n)) hw
    rw [map_sub, hZero] at he
    rw [sub_eq_zero.mp he]
    exact hQ
  have hX : T (X : F⟦X⟧) = 0 := by
    change rate * E (X : F⟦X⟧) = 0
    rw [show E (X : F⟦X⟧) = 0 from powerSeriesCoefficientDerivation_X D, mul_zero]
  have hThird := infinity_adjacent_third_force_coefficients_regular f T hX s n hTwo units
    h l a b r hUnits hSquare₀ hSquare₁ hReg lReg aReg bReg hVel lVel aVel bVel hLarge lLarge hSmall lSmall
  exact polar_coefficient_third_timed_derivative_false D hz m (s + n) τ rate (h * a - l * b)
    hConst hStep hRate₀ hRate hThird hP

end SaariVerification
