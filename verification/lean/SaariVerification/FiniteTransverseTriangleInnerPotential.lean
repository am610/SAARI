import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.PowerSeriesFirstInverseCube

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- A cyclic-difference form of the bilinear Newtonian force pairing. -/
theorem triangle_newton_force_circular_pairing {K : Type*} [Field K]
    (β x y : Fin 3 → K) :
    (∑ i, (β i)⁻¹ ^ 3 * triangleCircularDifferences x i * triangleCircularDifferences y i) =
      -(∑ i, x i * triangleNewtonForce β y i) := by
  rw [triangle_force_pairing, neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [triangle_edge_product_eq_circular_differences, div_eq_mul_inv, inv_pow]
  ring

set_option maxHeartbeats 8200000 in
/-- The finite internal potential coefficient is the bilinear pairing
of the two leading force columns, with the monomial time multiplier. -/
theorem finite_transverse_triangle_inner_potential_coeff {K : Type*}
    [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) (C : K)
    (u : Fin 3 → K⟦X⟧ˣ) (x y : Fin 3 → K⟦X⟧) (X Y : Fin 3 → K)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i)
    (hX : ∀ i, constantCoeff K (x i) = triangleCircularDifferences X i)
    (hY : ∀ i, constantCoeff K (y i) = triangleCircularDifferences Y i)
    (hXGap : ∀ i j, 0 < j → j < n → coeff K j (x i) = 0)
    (hYGap : ∀ i j, 0 < j → j < n → coeff K j (y i) = 0) :
    let β (i : Fin 3) := constantCoeff K (u i : K⟦X⟧)
    let FX := triangleNewtonForce β X
    let FY := triangleNewtonForce β Y
    (∀ i, C * coeff K n (x i) = -triangleCircularDifferences FX i) →
    (∀ i, 3 * C * coeff K n (y i) = triangleCircularDifferences FY i) →
    C * (∑ i, coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = -(1 / 3 : K) * (∑ i, FX i * FY i) := by
  intro β FX FY hFX hFY
  let κ (i : Fin 3) := (β i)⁻¹ ^ 3
  let p (i : Fin 3) := κ i * triangleCircularDifferences X i * triangleCircularDifferences FY i
  let q (i : Fin 3) := κ i * triangleCircularDifferences FX i * triangleCircularDifferences Y i
  let S := ∑ i, FX i * FY i
  have hTerm (i : Fin 3) : C * coeff K n (↑(u i)⁻¹ : K⟦X⟧) =
      -(1 / 6 : K) * p i + (1 / 2 : K) * q i := by
    obtain ⟨hGap, hLead⟩ := powerSeries_mul_first_positive_coeff (x i) (y i) n hn (hXGap i) (hYGap i)
    have hSqGap : ∀ j, 0 < j → j < n → coeff K j ((u i : K⟦X⟧) ^ 2) = 0 := by rwa [hSq]
    rw [(powerSeries_reciprocal_first_positive_coeff_of_square (u i) n hn hSqGap).2,
      hSq, hLead, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hX, hY]
    change C * (-(1 / 2 : K) * κ i *
      (triangleCircularDifferences X i * coeff K n (y i) + coeff K n (x i) * triangleCircularDifferences Y i)) = _
    dsimp only [p, q]
    linear_combination -(1 / 6 : K) * κ i * triangleCircularDifferences X i * hFY i -
      (1 / 2 : K) * κ i * triangleCircularDifferences Y i * hFX i
  have hP : (∑ i, p i) = -S := by
    have h : (∑ i, p i) = (∑ i, κ i * triangleCircularDifferences FY i * triangleCircularDifferences X i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [p]
      ring
    rw [h, triangle_newton_force_circular_pairing]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hQ : (∑ i, q i) = -S := triangle_newton_force_circular_pairing β FX Y
  rw [Finset.mul_sum]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP, hQ]
  ring

end

end SaariVerification
