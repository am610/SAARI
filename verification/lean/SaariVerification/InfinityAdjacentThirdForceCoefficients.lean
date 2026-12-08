import SaariVerification.AdjacentTangentialLowerOrder
import SaariVerification.DerivationModuloPowers
import SaariVerification.PowerSeriesVelocityReciprocal

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

private theorem third_product_force_delay {k A : Type*}
    [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hz : D z = 0) (N s : ℕ) (x a w : A)
    (hx : z ^ N ∣ D (D x)) (ha : z ^ N ∣ D (D a) - z ^ s * w) :
    z ^ N ∣ D (D (D (x * a))) - z ^ s * (3 * D x * w + x * D w) := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨t, ht⟩ := ha
  have ha' : D (D a) = z ^ s * w + z ^ N * t := by linear_combination ht
  have hx₃ : D (D (D x)) = z ^ N * D r := by rw [hr, derivation_mul_horizontal_pow D hz]
  have ha₃ : D (D (D a)) = z ^ s * D w + z ^ N * D t := by
    rw [ha', map_add D, derivation_mul_horizontal_pow D hz, derivation_mul_horizontal_pow D hz]
  refine ⟨D r * a + 3 * r * D a + 3 * D x * t + x * D t, ?_⟩
  rw [derivation_three_apply_mul, hx₃, ha₃, hr, ha']
  ring

set_option maxHeartbeats 12500000 in
/-- The third derivative of the divided-square difference is regular
through the first exterior potential degree. Only coefficients through
the pole order of the positions and their velocities enter this check. -/
theorem infinity_adjacent_third_force_coefficients_regular
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k F]
    (f : A →+* F) (D : Derivation k F⟦X⟧ F⟦X⟧) (hX : D (X : F⟦X⟧) = 0)
    (s n : ℕ) (hTwo : IsUnit (2 : A)) (u : Fin 2 → Aˣ)
    (h l a b : F⟦X⟧) (r : Fin 2 → F⟦X⟧)
    (hUnit : ∀ i, coeff F 0 (r i) = f (u i : A))
    (hSq₀ : r 0 ^ 2 = h * a) (hSq₁ : r 1 ^ 2 = l * b)
    (hReg : RegularPowerSeriesCoefficients f h n) (lReg : RegularPowerSeriesCoefficients f l n)
    (aReg : RegularPowerSeriesCoefficients f a n) (bReg : RegularPowerSeriesCoefficients f b n)
    (hVel : RegularPowerSeriesCoefficients f (D h) n) (lVel : RegularPowerSeriesCoefficients f (D l) n)
    (aVel : RegularPowerSeriesCoefficients f (D a) n) (bVel : RegularPowerSeriesCoefficients f (D b) n) :
    let N := s + n + 1
    let F₀ := -l * (r 1)⁻¹ ^ 3
    let F₁ := -h * (r 0)⁻¹ ^ 3
    (X : F⟦X⟧) ^ N ∣ D (D h) → (X : F⟦X⟧) ^ N ∣ D (D l) →
    (X : F⟦X⟧) ^ N ∣ D (D a) - X ^ s * F₀ → (X : F⟦X⟧) ^ N ∣ D (D b) - X ^ s * F₁ →
    RegularPowerSeriesCoefficients f (D (D (D (h * a - l * b)))) (s + n) := by
  intro N F₀ F₁ hLarge lLarge hSmall lSmall
  have hAdd {p q : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p n)
      (hq : RegularPowerSeriesCoefficients f q n) : RegularPowerSeriesCoefficients f (p + q) n := by
    intro i hi
    rw [map_add]
    exact f.range.add_mem (hp i hi) (hq i hi)
  have hNeg {p : F⟦X⟧} (hp : RegularPowerSeriesCoefficients f p n) : RegularPowerSeriesCoefficients f (-p) n := by
    intro i hi
    rw [map_neg]
    exact f.range.neg_mem (hp i hi)
  have hInv (i : Fin 2) (hSq : RegularPowerSeriesCoefficients f (r i ^ 2) n) :
      RegularPowerSeriesCoefficients f ((r i)⁻¹ ^ 3) n := by
    have h := powerSeries_reciprocal_coefficients_regular f (r i) (u i) (hUnit i) n
      (powerSeries_signed_square_root_coefficients_regular f hTwo (r i) (u i) (hUnit i) n hSq)
    simpa only [pow_succ, pow_zero, one_mul] using (h.mul h).mul h
  have hI₀ : RegularPowerSeriesCoefficients f ((r 0)⁻¹ ^ 3) n := by
    apply hInv 0
    rw [hSq₀]
    exact hReg.mul aReg
  have hI₁ : RegularPowerSeriesCoefficients f ((r 1)⁻¹ ^ 3) n := by
    apply hInv 1
    rw [hSq₁]
    exact lReg.mul bReg
  have hDI₀ := powerSeries_velocity_inverse_cube_regular f D n hTwo (u 0) (r 0) h a
    (hUnit 0) hSq₀ hReg aReg hVel aVel
  have hDI₁ := powerSeries_velocity_inverse_cube_regular f D n hTwo (u 1) (r 1) l b
    (hUnit 1) hSq₁ lReg bReg lVel bVel
  have hF₀ : RegularPowerSeriesCoefficients f F₀ n := (hNeg lReg).mul hI₁
  have hF₁ : RegularPowerSeriesCoefficients f F₁ n := (hNeg hReg).mul hI₀
  have hDF₀ : RegularPowerSeriesCoefficients f (D F₀) n := by
    dsimp only [F₀]
    rw [D.leibniz, map_neg D, smul_eq_mul, smul_eq_mul]
    exact hAdd ((hNeg lReg).mul hDI₁) (hI₁.mul (hNeg lVel))
  have hDF₁ : RegularPowerSeriesCoefficients f (D F₁) n := by
    dsimp only [F₁]
    rw [D.leibniz, map_neg D, smul_eq_mul, smul_eq_mul]
    exact hAdd ((hNeg hReg).mul hDI₀) (hI₀.mul (hNeg hVel))
  have hThree : RegularPowerSeriesCoefficients f (3 : F⟦X⟧) n := by
    have h : RegularPowerSeriesCoefficients f (C F (f (3 : A))) n := by
      intro j _
      rw [coeff_C]
      split_ifs
      · exact ⟨3, rfl⟩
      · exact f.range.zero_mem
    simpa only [map_ofNat] using h
  let R := (3 * D h * F₀ + h * D F₀) - (3 * D l * F₁ + l * D F₁)
  have hR : RegularPowerSeriesCoefficients f R n :=
    (hAdd ((hThree.mul hVel).mul hF₀) (hReg.mul hDF₀)).sub
      (hAdd ((hThree.mul lVel).mul hF₁) (lReg.mul hDF₁))
  have hDiv : (X : F⟦X⟧) ^ N ∣ D (D (D (h * a - l * b))) - X ^ s * R := by
    have h₀ := third_product_force_delay D hX N s h a F₀ hLarge hSmall
    have h₁ := third_product_force_delay D hX N s l b F₁ lLarge lSmall
    convert dvd_sub h₀ h₁ using 1
    simp only [map_sub D, R]
    ring
  obtain ⟨w, hw⟩ := hDiv
  intro i hi
  have hCoeff := congrArg (coeff F i) hw
  have hZero : coeff F i ((X : F⟦X⟧) ^ N * w) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [map_sub, hZero] at hCoeff
  rw [sub_eq_zero.mp hCoeff, coeff_X_pow_mul']
  split_ifs with h
  · exact hR _ (by omega)
  · exact f.range.zero_mem

end SaariVerification
