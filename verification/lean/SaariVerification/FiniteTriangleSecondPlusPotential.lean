import SaariVerification.PowerSeriesReciprocalSecondCoeff
import SaariVerification.FiniteTransverseTriangleNewtonianPotential

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- The first product coefficient uses the two endpoint terms. -/
theorem powerSeries_coeff_one_mul {K : Type*} [Field K] (f g : K⟦X⟧) :
    coeff K 1 (f * g) = constantCoeff K f * coeff K 1 g + coeff K 1 f * constantCoeff K g := by
  have h := powerSeries_coeff_product_endpoints f g 0
  simpa only [Finset.range_zero, Finset.sum_empty, add_zero, coeff_zero_eq_constantCoeff_apply] using h

/-- The second product coefficient uses two endpoint terms and the
product of the first coefficients. -/
theorem powerSeries_coeff_two_mul {K : Type*} [Field K] (f g : K⟦X⟧) :
    coeff K 2 (f * g) = constantCoeff K f * coeff K 2 g + coeff K 2 f * constantCoeff K g +
      coeff K 1 f * coeff K 1 g := by
  have h := powerSeries_coeff_product_endpoints f g 1
  simpa only [Finset.sum_range_one, zero_add, Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] using h

set_option maxHeartbeats 7900000 in
/-- The degree-two inner reciprocal sum is affine in the second plus
coefficient, whose contribution is half its leading force pairing. -/
theorem finite_triangle_second_plus_inner_potential {K : Type*} [Field K] [CharZero K]
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i) :
    let ρ := constantCoeff K
    let β (i : Fin 3) := ρ (u i : K⟦X⟧)
    let FY := triangleNewtonForce β (ρ ∘ y)
    let dx := triangleCircularDifferences x
    let dy := triangleCircularDifferences y
    let B₁ (i : Fin 3) := ρ (dx i) * coeff K 1 (dy i) + coeff K 1 (dx i) * ρ (dy i)
    let B₂ (i : Fin 3) := ρ (dx i) * coeff K 2 (dy i) + coeff K 1 (dx i) * coeff K 1 (dy i)
    let R (i : Fin 3) := -(1 / 2 : K) * (β i)⁻¹ ^ 3 * B₂ i + (3 / 8 : K) * (β i)⁻¹ ^ 5 * (B₁ i) ^ 2
    (∑ i, coeff K 2 (↑(u i)⁻¹ : K⟦X⟧)) =
      (1 / 2 : K) * (∑ i, coeff K 2 (x i) * FY i) + ∑ i, R i := by
  intro ρ β FY dx dy B₁ B₂ R
  have hSquare (i : Fin 3) : (u i : K⟦X⟧) ^ 2 = dx i * dy i :=
    (hSq i).trans (triangle_edge_product_eq_circular_differences x y i)
  have hTerm (i : Fin 3) : coeff K 2 (↑(u i)⁻¹ : K⟦X⟧) =
      -(1 / 2 : K) * ((β i)⁻¹ ^ 3 * coeff K 2 (dx i) * ρ (dy i)) + R i := by
    have h := powerSeries_reciprocal_second_coeff_of_square (u i)
    change coeff K 2 (↑(u i)⁻¹ : K⟦X⟧) = -(1 / 2 : K) * (β i)⁻¹ ^ 3 * coeff K 2 ((u i : K⟦X⟧) ^ 2) +
      (3 / 8 : K) * (β i)⁻¹ ^ 5 * (coeff K 1 ((u i : K⟦X⟧) ^ 2)) ^ 2 at h
    rw [h, hSquare, powerSeries_coeff_two_mul, powerSeries_coeff_one_mul]
    dsimp only [R, B₁, B₂, ρ]
    ring
  have hPair : (∑ i, (β i)⁻¹ ^ 3 * coeff K 2 (dx i) * ρ (dy i)) =
      -(∑ i, coeff K 2 (x i) * FY i) := by
    let g := (coeff K 2).toAddMonoidHom
    have hx (i : Fin 3) : coeff K 2 (dx i) = triangleCircularDifferences (g ∘ x) i :=
      map_triangle_circular_differences g x i
    have hy (i : Fin 3) : ρ (dy i) = triangleCircularDifferences (ρ ∘ y) i :=
      map_triangle_circular_differences ρ.toAddMonoidHom y i
    simp_rw [hx, hy]
    exact triangle_newton_force_circular_pairing β (g ∘ x) (ρ ∘ y)
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPair]
  ring

end

end SaariVerification
