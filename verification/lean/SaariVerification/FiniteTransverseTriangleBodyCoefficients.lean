import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.MonomialTimeRegularizedForce

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

/-- Reduction of the exact internal force gives the Newtonian force
computed from the leading signed lengths and circular column. -/
theorem map_triangle_lifted_force {A K : Type*} [CommRing A] [Field K]
    (ρ : A →+* K) (u : Fin 3 → Aˣ) (x : Fin 3 → A) (i : Fin 3) :
    ρ (triangleLiftedForce u x i) = triangleNewtonForce (fun j => ρ (u j : A)) (ρ ∘ x) i := by
  rw [triangleLiftedForce, map_triangle_weighted_force]
  have h : (ρ ∘ fun j => (↑(u j)⁻¹ : A) ^ 3) = fun j => ((ρ (u j : A)) ^ 3)⁻¹ := by
    funext j
    change ρ ((↑(u j)⁻¹ : A) ^ 3) = _
    rw [map_pow, map_units_inv, inv_pow]
  rw [h]
  fin_cases i <;> simp only [triangleWeightedForce, triangleNewtonForce, div_eq_mul_inv]

set_option maxRecDepth 3900 in
set_option maxHeartbeats 9700000 in
/-- At the finite isolated triangle, the first singular accelerations
fix the degree-n coefficients of the two centered circular columns. -/
theorem finite_transverse_triangle_body_first_coefficients {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (a : K) (ha : a ≠ 0) (u : Fin 3 → K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let N := 2 * n
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let C := a ^ 2 * (n : K) ^ 2
    let β (i : Fin 3) := ρ (u i : A)
    (∀ i, D (D (f (x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (extX i)) →
    (∀ i, D (D (f (z ^ N * y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i)) →
    (∀ i j, 0 < j → j < n → coeff K j (x i) = 0 ∧ coeff K j (y i) = 0) ∧
      (∀ i, C * coeff K n (x i) = -triangleNewtonForce β (ρ ∘ x) i) ∧
      (∀ i, 3 * C * coeff K n (y i) = triangleNewtonForce β (ρ ∘ y) i) := by
  intro A L z f t ρ N D C β hFX hFY
  have hT : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  have hScale (p V e : A) (b : ℕ)
      (h : D (D (f p)) = (t ^ b)⁻¹ * f V + f e) : f (V + z ^ b * e) = t ^ b * D (D (f p)) := by
    rw [map_add f, map_mul f, map_pow f, hz, h, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hT), one_mul]
  have hR (p e : Fin 3 → A) (b : ℕ) (hb : b ≠ 0) (i : Fin 3) :
      ρ (triangleLiftedForce u p i + z ^ b * e i) = triangleNewtonForce β (ρ ∘ p) i := by
    rw [map_add ρ, map_mul ρ, map_pow ρ, hzρ, zero_pow hb, zero_mul, add_zero]
    exact map_triangle_lifted_force ρ u p i
  let E (p ext : Fin 3 → A) (b : ℕ) (i : Fin 3) := triangleLiftedForce u p i + z ^ b * ext i
  have hScaledX (i : Fin 3) :
      f (E x extX (3 * n) i) = t ^ (3 * n) * D (D (f (x i))) :=
    hScale (x i) (triangleLiftedForce u x i) (extX i) (3 * n) (hFX i)
  have hScaledY (i : Fin 3) :
      f (E y extY n i) = t ^ n * D (D (f (z ^ N * y i))) :=
    hScale (z ^ N * y i) (triangleLiftedForce u y i) (extY i) n (hFY i)
  have hShift (i : Fin 3) (j : ℕ) : coeff K (j + N) (z ^ N * y i) = coeff K j (y i) :=
    coeff_X_pow_mul (y i) N j
  refine ⟨?_, ?_, ?_⟩
  · intro i j hj hj'
    change j < n at hj'
    have hN : N = 2 * n := rfl
    constructor
    · exact (monomial_time_regularized_force_coefficients (k := k) N (3 * n) j a ha
        (x i) (E x extX (3 * n) i) (hScaledX i)).1 hj (by omega) (by omega)
    · rw [← hShift i j]
      exact (monomial_time_regularized_force_coefficients (k := k) N n (j + N) a ha
        (z ^ N * y i) (E y extY n i) (hScaledY i)).1 (by omega) (by omega) (by omega)
  · intro i
    have h := (monomial_time_regularized_force_coefficients (k := k) N (3 * n) n a ha
      (x i) (E x extX (3 * n) i) (hScaledX i)).2 (by dsimp only [N]; omega)
    have he : ρ (E x extX (3 * n) i) = triangleNewtonForce β (ρ ∘ x) i := hR x extX (3 * n) (by omega) i
    rw [he] at h
    dsimp only [C]
    dsimp only [N] at h
    push_cast at h
    linear_combination -h
  · intro i
    have h := (monomial_time_regularized_force_coefficients (k := k) N n (n + N) a ha
      (z ^ N * y i) (E y extY n i) (hScaledY i)).2 (by dsimp only [N]; omega)
    have he : ρ (E y extY n i) = triangleNewtonForce β (ρ ∘ y) i := hR y extY n hn.ne' i
    rw [he, hShift] at h
    dsimp only [C]
    dsimp only [N] at h
    push_cast at h
    linear_combination h

end

end SaariVerification
