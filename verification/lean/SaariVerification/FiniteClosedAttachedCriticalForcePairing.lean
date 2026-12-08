import SaariVerification.FiniteClosedAttachedCriticalPairing
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleCriticalShape

namespace SaariVerification

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

/-- Pairing a weighted triangle force gives the negative sum of
weighted products of the edge differences. -/
theorem triangle_weighted_force_pairing (w x y : Fin 3 → K) :
    (∑ i, y i * triangleWeightedForce w x i) = -(∑ i, w i * triangleEdgeProduct x y i) := by
  simp only [Fin.sum_univ_three, triangleEdgeProduct_zero, triangleEdgeProduct_one, triangleEdgeProduct_two]
  change y 0 * ((x 1 - x 0) * w 0 + (x 2 - x 0) * w 2) +
    y 1 * ((x 0 - x 1) * w 0 + (x 2 - x 1) * w 1) +
    y 2 * ((x 1 - x 2) * w 1 + (x 0 - x 2) * w 2) = _
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10500000 in
/-- The critical potential coefficient turns the correction of the
force matrix into three attachment reciprocals in the paired equation. -/
theorem closed_attached_critical_force_pairing
    (w β δ x y ξ : Fin 3 → K) (l m A B βA : K) (hβ : ∀ i, β i ≠ 0) (hβA : βA ≠ 0)
    (hSq : ∀ i, triangleEdgeProduct x y i = (β i) ^ 2) (hSqA : A * B = βA ^ 2)
    (hCenter : ∑ i, ξ i = 0) (hIncident : ξ 0 = -A)
    (hPot : (∑ i, -(1 / 2 : K) * (β i)⁻¹ ^ 3 * δ i) + βA⁻¹ = 0) :
    let w₁ (i : Fin 3) := -(3 / 2 : K) * (β i)⁻¹ ^ 5 * δ i
    let c := B * βA⁻¹ ^ 3
    let e : Fin 3 → K := ![2 / 3, -1 / 3, -1 / 3]
    (∀ i, l * y i = triangleWeightedForce w y i + c * e i) →
    (∀ i, m * ξ i = triangleWeightedForce w ξ i + triangleWeightedForce w₁ x i) →
    (m - l) * (∑ i, y i * ξ i) = 4 * βA⁻¹ := by
  intro w₁ c e hY hX
  have hP (b v : K) (hb : b ≠ 0) :
      (-(3 / 2 : K) * b⁻¹ ^ 5 * v) * b ^ 2 = 3 * (-(1 / 2 : K) * b⁻¹ ^ 3 * v) := by
    field_simp [hb] <;> ring
  have hCorr : (∑ i, y i * triangleWeightedForce w₁ x i) = 3 * βA⁻¹ := by
    have he (i : Fin 3) : w₁ i * triangleEdgeProduct x y i =
        3 * (-(1 / 2 : K) * (β i)⁻¹ ^ 3 * δ i) := by
      rw [hSq]
      exact hP (β i) (δ i) (hβ i)
    simp only [triangle_weighted_force_pairing, he, ← Finset.mul_sum]
    linear_combination -3 * hPot
  have hSym : (∑ i, y i * triangleWeightedForce w ξ i) = ∑ i, ξ i * triangleWeightedForce w y i := by
    rw [triangle_weighted_force_pairing, triangle_weighted_force_pairing]
    simp only [triangle_edge_product_swap ξ y]
  have hIncidentPair : (∑ i, ξ i * (c * e i)) = -βA⁻¹ := by
    have hC : A * c = βA⁻¹ := by
      dsimp only [c]
      rw [← mul_assoc, hSqA]
      field_simp [hβA] <;> ring
    rw [Fin.sum_univ_three] at hCenter ⊢
    change ξ 0 * (c * (2 / 3)) + ξ 1 * (c * (-1 / 3)) + ξ 2 * (c * (-1 / 3)) = _
    linear_combination -(c / 3) * hCenter + c * hIncident - hC
  have hL : l * (∑ i, y i * ξ i) = (∑ i, ξ i * triangleWeightedForce w y i) - βA⁻¹ := by
    rw [sub_eq_add_neg, ← hIncidentPair, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ξ i * (l * y i) := by ring
      _ = _ := by rw [hY]; ring
  have hM : m * (∑ i, y i * ξ i) = (∑ i, ξ i * triangleWeightedForce w y i) + 3 * βA⁻¹ := by
    rw [Finset.mul_sum, ← hCorr, ← hSym, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = y i * (m * ξ i) := by ring
      _ = _ := by rw [hX]; ring
  linear_combination hM - hL

end SaariVerification
