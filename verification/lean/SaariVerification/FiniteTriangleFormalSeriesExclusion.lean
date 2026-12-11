import SaariVerification.FiniteTriangleDividedRecurrence
import SaariVerification.PowerSeriesCoefficientDerivation

/-!
An exterior potential pole contradicts the critical triangle's divided
series identities through the first degree of exterior forcing.
-/
namespace SaariVerification

open scoped PowerSeries BigOperators
open PowerSeries

set_option maxHeartbeats 2700000 in
/-- The formal divided equations and the constant-potential identity
    cannot hold through the first exterior force degree at a place
    with a pole of the exterior potential. -/
theorem critical_triangle_no_cancellation_of_formal_series {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (s : A) (hs : s ≠ 0) (hCube : algebraMap A F z ^ (2 * (m + 1)) * (algebraMap A F s ^ 3)⁻¹ ∈
      (algebraMap A F).range)
    (N : ℕ) (q : (Fin 3 ⊕ Fin 3) → F⟦X⟧) (r : Fin 3 → F⟦X⟧) (u : Fin 3 → Aˣ)
    (hLeading : ∀ i, coeff F 0 (q i) ∈ (algebraMap A F).range)
    (hUnits : ∀ i, coeff F 0 (r i) = algebraMap A F (u i : A))
    (hSquare : ∀ i, r i ^ 2 = triangleEdgeProduct (q ∘ Sum.inl) (q ∘ Sum.inr) i)
    (a b : (Fin 3 ⊕ Fin 3) → A) (err : (Fin 3 ⊕ Fin 3) → F⟦X⟧)
    (hForce : let E := powerSeriesCoefficientDerivation D
      ∀ i, E (E (q i)) = trianglePowerSeriesForce r q i +
        C F (algebraMap A F (a i) + algebraMap A F (b i) * (algebraMap A F s ^ 3)⁻¹) * X ^ N +
        X ^ (N + 1) * err i)
    (U : A) (Uext : F) (hPole : Uext ∉ (algebraMap A F).range) (errPotential : F⟦X⟧)
    (hPotential : (∑ i, (r i)⁻¹) + C F Uext * X ^ N =
      C F (algebraMap A F U) * X ^ N + X ^ (N + 1) * errPotential) : False := by
  classical
  let f := algebraMap A F
  let bCoeff (n : ℕ) (i : Fin 3 ⊕ Fin 3) := if n = N then a i * s ^ 3 + b i else 0
  have hS : f s ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hs
  have hExterior (i : Fin 3 ⊕ Fin 3) :
      algebraMap A F (a i * s ^ 3 + b i) * (algebraMap A F s ^ 3)⁻¹ =
        algebraMap A F (a i) + algebraMap A F (b i) * (algebraMap A F s ^ 3)⁻¹ := by
    change f (a i * s ^ 3 + b i) * (f s ^ 3)⁻¹ = f (a i) + f (b i) * (f s ^ 3)⁻¹
    rw [map_add, map_mul, map_pow, add_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hS), mul_one]
  refine critical_triangle_no_cancellation_of_divided_coefficients D hz m hRegular hc hTransverse s hCube
    N q r u hLeading hUnits hSquare bCoeff ?_ U Uext hPole ?_
  · intro n _ hn i
    have he := congrArg (coeff F n) (hForce i)
    rw [map_add, map_add, coeff_C_mul_X_pow, coeff_X_pow_mul',
      if_neg (by omega : ¬N + 1 ≤ n), add_zero] at he
    simp only [powerSeriesCoefficientDerivation_coeff] at he
    by_cases h : n = N
    · simp only [bCoeff, if_pos h, if_true, hExterior] at he ⊢
      exact he
    · simp only [bCoeff, if_neg h, map_zero, zero_mul, add_zero] at he ⊢
      exact he
  · have he := congrArg (coeff F N) hPotential
    simpa only [map_add, map_sum, coeff_C_mul_X_pow, coeff_X_pow_mul', if_pos rfl, if_true,
      if_neg (by omega : ¬N + 1 ≤ N), add_zero] using he

end SaariVerification
