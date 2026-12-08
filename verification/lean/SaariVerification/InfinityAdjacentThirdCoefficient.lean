import SaariVerification.DerivationModuloPowers
import SaariVerification.DVRUniformizerOrder
import SaariVerification.LocalDifferentialOrder
import SaariVerification.PowerSeriesCoefficientDerivation
import SaariVerification.PowerSeriesLocalCoefficients

namespace SaariVerification

open scoped PowerSeries
open PowerSeries

private theorem timed_third_derivative_mod_horizontal_power {k A : Type*}
    [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hz : D z = 0) (n : ℕ) (q v : A)
    (hv : z ^ n ∣ D v) :
    let T (p : A) := v * D p
    z ^ n ∣ T (T (T q)) - v ^ 3 * D (D (D q)) := by
  intro T
  obtain ⟨a, ha⟩ := hv
  have hda : D (D v) = z ^ n * D a := by rw [ha, derivation_mul_horizontal_pow D hz]
  have he : T (T (T q)) - v ^ 3 * D (D (D q)) =
      v * (D v) ^ 2 * D q + v ^ 2 * D (D v) * D q + 3 * v ^ 2 * D v * D (D q) := by
    simp only [T, D.leibniz, map_add D, smul_eq_mul]
    ring
  refine ⟨v * z ^ n * a ^ 2 * D q + v ^ 2 * D a * D q + 3 * v ^ 2 * a * D (D q), ?_⟩
  rw [he, hda, ha]
  ring

set_option maxHeartbeats 7100000 in
/-- A polar coefficient cannot have a regular third timed derivative
when the timing series is constant through the comparison degree. -/
theorem polar_coefficient_third_timed_derivative_false
    {k A F : Type*} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m N : ℕ)
    (u : Aˣ) (rate P : F⟦X⟧) :
    let f := algebraMap A F
    let E := powerSeriesCoefficientDerivation D
    let T (v : F⟦X⟧) := rate * E v
    (∀ x : F, D x = 0 → x ∈ f.range) →
    (∀ j : ℤ, j < 0 → ∀ a : Aˣ, ∃ b : Aˣ,
      D (f z ^ j * f (a : A)) = f z ^ (j - (m + 1 : ℕ)) * f (b : A)) →
    coeff F 0 rate = f (u : A) → (X : F⟦X⟧) ^ (N + 1) ∣ E rate →
    RegularPowerSeriesCoefficients f (T (T (T P))) N →
    coeff F N P ∉ f.range → False := by
  intro f E T hConst hPoleStep hu hRate hThird hPole
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hRateReg : RegularPowerSeriesCoefficients f rate N := by
    obtain ⟨a, ha⟩ := hRate
    intro i hi
    apply hConst
    rw [← powerSeriesCoefficientDerivation_coeff, show E rate = _ from ha,
      coeff_X_pow_mul', if_neg (by omega)]
  have hInv := powerSeries_reciprocal_coefficients_regular f rate u hu N hRateReg
  have hInvCube : RegularPowerSeriesCoefficients f (rate⁻¹ ^ 3) N := by
    simpa only [pow_succ, pow_zero, one_mul] using (hInv.mul hInv).mul hInv
  have hProduct : RegularPowerSeriesCoefficients f (rate ^ 3 * E (E (E P))) N := by
    have hX : E (X : F⟦X⟧) = 0 := powerSeriesCoefficientDerivation_X D
    obtain ⟨a, ha⟩ := timed_third_derivative_mod_horizontal_power E hX (N + 1) P rate hRate
    intro i hi
    have he := congrArg (coeff F i) ha
    change coeff F i (T (T (T P)) - rate ^ 3 * E (E (E P))) = _ at he
    rw [map_sub, coeff_X_pow_mul', if_neg (by omega)] at he
    rw [← sub_eq_zero.mp he]
    exact hThird i hi
  have hCancel : rate⁻¹ ^ 3 * (rate ^ 3 * E (E (E P))) = E (E (E P)) := by
    have hz : constantCoeff F rate ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hu]
      exact (u.isUnit.map f).ne_zero
    rw [← mul_assoc, ← mul_pow, PowerSeries.inv_mul_cancel rate hz, one_pow, one_mul]
  have hRegular := hInvCube.mul hProduct
  rw [hCancel] at hRegular
  have hD₃ := hRegular N le_rfl
  change coeff F N (E (E (E P))) ∈ f.range at hD₃
  simp only [E, powerSeriesCoefficientDerivation_coeff] at hD₃
  let a := coeff F N P
  have ha : a ≠ 0 := by
    intro he
    apply hPole
    change a ∈ f.range
    rw [he]
    exact f.range.zero_mem
  obtain ⟨j, v, hv⟩ := discrete_valuation_fraction_unit_power hz ha
  have hOrd : HasUniformizerOrder f z a j := ⟨v, hv⟩
  have hj : j < 0 := lt_of_not_ge (fun h => hPole ((hOrd.regular_iff hf hz₀ hzM).mpr h))
  have hStep (x : F) (i : ℤ) (hi : i < 0) (h : HasUniformizerOrder f z x i) :
      HasUniformizerOrder f z (D x) (i - (m + 1 : ℕ)) := by
    obtain ⟨a, rfl⟩ := h
    exact hPoleStep i hi a
  have h₁ := hStep a j hj hOrd
  have h₂ := hStep (D a) (j - (m + 1 : ℕ)) (by omega) h₁
  have h₃ := hStep (D (D a)) (j - (m + 1 : ℕ) - (m + 1 : ℕ)) (by omega) h₂
  have hFinish := (h₃.regular_iff hf hz₀ hzM).mp hD₃
  omega

/-- Differential constants are regular at a transverse coefficient
place because every pole has a nonzero differentiated leading term. -/
theorem transverse_coefficient_constant_regular
    {k A F : Type*} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra k F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ) :
    let f := algebraMap A F
    (∀ j : ℤ, j < 0 → ∀ a : Aˣ, ∃ b : Aˣ,
      D (f z ^ j * f (a : A)) = f z ^ (j - (m + 1 : ℕ)) * f (b : A)) →
    ∀ a, D a = 0 → a ∈ f.range := by
  intro f hStep a hConstant
  classical
  by_contra hPole
  have ha : a ≠ 0 := by
    intro he
    exact hPole (he.symm ▸ f.range.zero_mem)
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  obtain ⟨j, u, hu⟩ := discrete_valuation_fraction_unit_power hz ha
  have hOrd : HasUniformizerOrder f z a j := ⟨u, hu⟩
  have hj : j < 0 := lt_of_not_ge fun hj => hPole ((hOrd.regular_iff hf hz₀ hzM).mpr hj)
  have hD : HasUniformizerOrder f z (D a) (j - (m + 1 : ℕ)) := by
    rw [hu]
    exact hStep j hj u
  exact hD.ne_zero hz₀ hConstant

end SaariVerification
