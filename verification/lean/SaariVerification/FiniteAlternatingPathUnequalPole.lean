import SaariVerification.FiniteAlternatingPathInfinityTerms

/-!
At the critical delay with two maximal ends, integration introduces
a reciprocal square-root term. Its coefficient at the time order
cannot occur in a Laurent derivative.
-/

namespace SaariVerification

open scoped LaurentSeries

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

open LaurentTermAt

private theorem path_laurent_derivative_constant {G f : K⸨X⸩}
    (hG : G ≠ 0) (hf : pathLaurentDerivative G f = 0) :
    f = algebraMap K K⸨X⸩ (f.coeff 0) := by
  rw [scaledLaurentEuler_apply] at hf
  have hEuler := (mul_eq_zero.mp hf).resolve_left hG
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  apply HahnSeries.ext
  funext j
  by_cases hj : j = 0
  · subst j
    exact (HahnSeries.coeff_single_same _ _).symm
  · rw [HahnSeries.coeff_single_of_ne hj]
    have h := congrArg (fun a : K⸨X⸩ => a.coeff j) hEuler
    simp only [laurentEulerWithCoefficients_coeff, Derivation.zero_apply, add_zero,
      HahnSeries.coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hj)

omit [CharZero K] in
private theorem path_laurent_reciprocal_not_a_derivative {G β f : K⸨X⸩}
    {N : ℤ} {γ B c : K} (hG : LaurentTermAt G N γ) (hγ : γ ≠ 0)
    (hβ : LaurentTermAt β (-N) B) (hB : B ≠ 0) (hc : c ≠ 0)
    (hf : pathLaurentDerivative G f = algebraMap K K⸨X⸩ c * β⁻¹) : False := by
  have hConst : LaurentTermAt (algebraMap K K⸨X⸩ c) 0 c := by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact const c
  have hAt := hConst.mul (hβ.inv hB)
  rw [zero_add, neg_neg, ← hf] at hAt
  have hEulerAt := (hG.inv hγ).mul hAt
  have hEuler :
      G⁻¹ * pathLaurentDerivative G f = laurentEulerWithCoefficients (0 : Derivation K K K) f := by
    rw [scaledLaurentEuler_apply, ← mul_assoc, inv_mul_cancel₀ (hG.ne_zero hγ), one_mul]
  rw [neg_add_cancel, hEuler] at hEulerAt
  have hz := hEulerAt.coeff
  simp only [laurentEulerWithCoefficients_coeff, Int.cast_zero, Derivation.zero_apply, zero_mul,
    add_zero] at hz
  exact (mul_ne_zero (inv_ne_zero hγ) (mul_ne_zero hc (inv_ne_zero hB))) hz.symm

/-- An affine time coordinate absorbs the integration constant, leaving
the impossible reciprocal term in the derivative of the middle square. -/
theorem alternating_path_critical_middle_square_false_at_pole
    {G p β R : K⸨X⸩} {N : ℤ} {γ B slope c : K}
    (hG : LaurentTermAt G N γ) (hγ : γ ≠ 0)
    (hβ : LaurentTermAt β (-N) B) (hB : B ≠ 0) (hslope : slope ≠ 0) (hc : c ≠ 0)
    (hp : pathLaurentDerivative G p = algebraMap K K⸨X⸩ slope)
    (hR : pathLaurentDerivative G (pathLaurentDerivative G R) =
      algebraMap K K⸨X⸩ c * pathLaurentDerivative G β⁻¹) : False := by
  letI : Module K K⸨X⸩ := Algebra.toModule
  let D := pathLaurentDerivative G
  let A := D R - algebraMap K K⸨X⸩ c * β⁻¹
  have hA : D A = 0 := by
    change D (D R - algebraMap K K⸨X⸩ c * β⁻¹) = 0
    rw [map_sub, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero, hR, sub_self]
  have hConst := path_laurent_derivative_constant (hG.ne_zero hγ) hA
  let b := A.coeff 0
  let f := R - algebraMap K K⸨X⸩ (b / slope) * p
  have hSlope : algebraMap K K⸨X⸩ (b / slope) * algebraMap K K⸨X⸩ slope =
      algebraMap K K⸨X⸩ b := by rw [← map_mul, div_mul_cancel₀ _ hslope]
  have hf : D f = algebraMap K K⸨X⸩ c * β⁻¹ := by
    have hAf : D R - algebraMap K K⸨X⸩ c * β⁻¹ = algebraMap K K⸨X⸩ b := hConst
    change D (R - algebraMap K K⸨X⸩ (b / slope) * p) = _
    rw [map_sub, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero, hp, hSlope]
    linear_combination hAf
  exact path_laurent_reciprocal_not_a_derivative hG hγ hβ hB hc hf

end

end SaariVerification
