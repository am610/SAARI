import SaariVerification.FiniteCubicTriangleExteriorPotential
import SaariVerification.FiniteCubicTrianglePotential
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3200 in
set_option maxHeartbeats 5800000 in
/-- The centered cubic-root triangle with zero constant inner potential
cannot have a varying exterior signed-length residue at finite shape. -/
theorem finite_cubic_triangle_centered_exterior_lengths_constant {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (u e : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (wX wY : K⟦X⟧) (I U : k) (hI : I ≠ 0)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hSquare : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i)
    (hInterior : (∑ i, (PowerSeries.constantCoeff K (u i : K⟦X⟧))⁻¹) = 0)
    (hInnerCoeff : (∑ i, PowerSeries.coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = 0) :
    let A := K⟦X⟧
    let f := HahnSeries.ofPowerSeries ℤ K
    let ρ := PowerSeries.constantCoeff K
    let β (i : Fin 3) := ρ (u i : A)
    let z := (PowerSeries.X : A)
    let X := Fin.cons (α := fun _ => A) (3 * wX) (fun i => x i - wX)
    let Y := Fin.cons (α := fun _ => A) (3 * wY) (fun i => z ^ (2 * n) * y i - wY)
    (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
    (∑ i : Fin 4, X i * Y i) = algebraMap k A I →
    (∀ i, (e i : A) ^ 2 = (4 * wX - x i) * (4 * wY - z ^ (2 * n) * y i)) →
    (∑ i, (f (z ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k K⸨X⸩ U →
    ∀ i, ρ (e i : A) ∈ (algebraMap k K).range := by
  intro A f ρ β z X Y hQ hInertia hOuter hPotential
  let x₀ := ρ ∘ x
  let y₀ := ρ ∘ y
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x₀ y₀ i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSquare i)
  have hCX : (∑ i, x₀ i) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hCenterX
  have hCY : (∑ i, y₀ i) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hCenterY
  have hInvCube := cubic_triangle_reciprocal_cubes_eq (fun i => (β i)⁻¹) hInterior hQ
  have hCube (i : Fin 3) : β i ^ 3 = β 0 ^ 3 := by
    apply inv_injective
    simpa only [inv_pow] using (hInvCube i).trans (hInvCube 0).symm
  let scalar := -(3 / β 0 ^ 3)
  obtain ⟨_, _, _, hNull⟩ := critical_triangle_proportional_null_columns β x₀ y₀ hβ hSq hInterior hCX hCY
    scalar scalar (triangle_force_of_equal_signed_cubes β x₀ hCube hCX) (triangle_force_of_equal_signed_cubes β y₀ hCube hCY)
  obtain ⟨hDistinct, hNonzero⟩ := centered_null_triangle_column_distinct_nonzero β x₀ y₀ hβ hSq hCX hNull
  have hz : ρ z = 0 := PowerSeries.constantCoeff_X
  have hPos : 2 * n ≠ 0 := by omega
  have hI₀ : 12 * ρ wX * ρ wY = algebraMap k K I := by
    rw [Fin.sum_univ_succ] at hInertia
    have h := congrArg ρ hInertia
    have hGround : ρ (algebraMap k A I) = algebraMap k K I := by
      change PowerSeries.constantCoeff K (algebraMap k K⟦X⟧ I) = _
      rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    simp only [X, Y, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_mul, map_pow,
      map_sub, map_ofNat, hz, zero_pow hPos, zero_mul, zero_sub] at h
    rw [hGround] at h
    rw [Fin.sum_univ_three] at hCX h
    change ρ (x 0) + ρ (x 1) + ρ (x 2) = 0 at hCX
    linear_combination h + ρ wY * hCX
  have hOuterI : (4 * ρ wX) * (4 * ρ wY) = algebraMap k K (4 * I / 3) := by
    calc
      _ = (4 / 3 : K) * (12 * ρ wX * ρ wY) := by ring
      _ = _ := by rw [hI₀, map_div₀, map_mul, map_ofNat, map_ofNat]; ring
  have hOuterSq (i : Fin 3) : ρ (e i : A) ^ 2 = (4 * ρ wX - x₀ i) * (4 * ρ wY) := by
    simpa only [map_pow, map_mul, map_sub, map_ofNat, hz, zero_pow hPos, zero_mul, sub_zero,
      Function.comp_apply, x₀] using congrArg ρ (hOuter i)
  exact finite_cubic_triangle_exterior_lengths_constant_of_total_potential n u e x₀ hNonzero hDistinct
    hCX hNull (4 * ρ wX) (4 * ρ wY) (4 * I / 3) U
    (div_ne_zero (mul_ne_zero (by norm_num) hI) (by norm_num))
    hOuterI hOuterSq hInnerCoeff hPotential

end

end SaariVerification
