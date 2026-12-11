import SaariVerification.TrueTripleForceCoefficientSplit
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.FiniteTriangleEliminationInput

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- The three vertex forces from the cyclic oriented edge forces. -/
def triangleForceFromOriented {K : Type*} [Sub K] (p : Fin 3 → K) : Fin 3 → K :=
  ![p 0 - p 2, p 1 - p 0, p 2 - p 1]

/-- The coefficient of the internal force that depends only on the
earlier circular coordinates and signed inverse cubes. -/
def trueTripleLowerTriangleForce {K : Type*} [Field K]
    (u : Fin 3 → K⟦X⟧ˣ) (X Y : Fin 3 → K⟦X⟧) (n : ℕ) : Fin 3 → K :=
  triangleForceFromOriented (fun i => trueTripleLowerEdgeForce
    (triangleCircularDifferences X i) (triangleCircularDifferences Y i) ((↑(u i)⁻¹ : K⟦X⟧) ^ 3) n)

set_option maxRecDepth 4700 in
set_option maxHeartbeats 16000000 in
/-- At any positive divided degree the current coefficient enters
the inner triangle force through the same two-column linear map. -/
theorem true_triple_triangle_force_split_current {K : Type*} [Field K] [CharZero K]
    (u : Fin 3 → K⟦X⟧ˣ) (X Y : Fin 3 → K⟦X⟧) (n : ℕ)
    (hX : ∑ i, X i = 0) (hY : ∑ i, Y i = 0)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct X Y i)
    (hLead : ∀ i, constantCoeff K (X i) = constantCoeff K (Y i))
    (hB : ∀ i, constantCoeff K ((↑(u i)⁻¹ : K⟦X⟧) ^ 3) = 1) (i : Fin 3) :
    coeff K (n + 1) (triangleLiftedForce u X i) = (3 / 2 : K) *
      (coeff K (n + 1) (X i) + 3 * coeff K (n + 1) (Y i)) + trueTripleLowerTriangleForce u X Y n i := by
  let x := coeff K (n + 1) ∘ X
  let y := coeff K (n + 1) ∘ Y
  let F (j : Fin 3) := triangleCircularDifferences X j * (↑(u j)⁻¹ : K⟦X⟧) ^ 3
  let r (j : Fin 3) := trueTripleLowerEdgeForce (triangleCircularDifferences X j)
    (triangleCircularDifferences Y j) ((↑(u j)⁻¹ : K⟦X⟧) ^ 3) n
  have hx : ∑ j, x j = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg (coeff K (n + 1)) hX
  have hy : ∑ j, y j = 0 := by
    simpa only [y, Function.comp_apply, map_sum, map_zero] using congrArg (coeff K (n + 1)) hY
  have he (j : Fin 3) : constantCoeff K (triangleCircularDifferences X j) =
      constantCoeff K (triangleCircularDifferences Y j) := by
    fin_cases j
    · change constantCoeff K (X 1 - X 0) = constantCoeff K (Y 1 - Y 0); simp only [map_sub, hLead]
    · change constantCoeff K (X 2 - X 1) = constantCoeff K (Y 2 - Y 1); simp only [map_sub, hLead]
    · change constantCoeff K (X 0 - X 2) = constantCoeff K (Y 0 - Y 2); simp only [map_sub, hLead]
  have hE (j : Fin 3) : coeff K (n + 1) (F j) =
      -(1 / 2 : K) * triangleCircularDifferences x j - (3 / 2 : K) * triangleCircularDifferences y j + r j := by
    have h := true_triple_edge_force_split_current (triangleCircularDifferences X j)
      (triangleCircularDifferences Y j) (u j) n
      ((hSq j).trans (triangle_edge_product_eq_circular_differences X Y j)) (he j) (hB j)
    change coeff K (n + 1) (F j) = _ at h
    have hDX : coeff K (n + 1) (triangleCircularDifferences X j) = triangleCircularDifferences x j :=
      map_triangle_circular_differences (coeff K (n + 1)).toAddMonoidHom X j
    have hDY : coeff K (n + 1) (triangleCircularDifferences Y j) = triangleCircularDifferences y j :=
      map_triangle_circular_differences (coeff K (n + 1)).toAddMonoidHom Y j
    rw [hDX, hDY] at h
    exact h
  rw [Fin.sum_univ_three] at hx hy
  have hF₀ : triangleLiftedForce u X 0 = F 0 - F 2 := by
    change (X 1 - X 0) * (↑(u 0)⁻¹ : K⟦X⟧) ^ 3 + (X 2 - X 0) * (↑(u 2)⁻¹ : K⟦X⟧) ^ 3 =
      (X 1 - X 0) * (↑(u 0)⁻¹ : K⟦X⟧) ^ 3 - (X 0 - X 2) * (↑(u 2)⁻¹ : K⟦X⟧) ^ 3
    ring
  have hF₁ : triangleLiftedForce u X 1 = F 1 - F 0 := by
    change (X 0 - X 1) * (↑(u 0)⁻¹ : K⟦X⟧) ^ 3 + (X 2 - X 1) * (↑(u 1)⁻¹ : K⟦X⟧) ^ 3 =
      (X 2 - X 1) * (↑(u 1)⁻¹ : K⟦X⟧) ^ 3 - (X 1 - X 0) * (↑(u 0)⁻¹ : K⟦X⟧) ^ 3
    ring
  have hF₂ : triangleLiftedForce u X 2 = F 2 - F 1 := by
    change (X 1 - X 2) * (↑(u 1)⁻¹ : K⟦X⟧) ^ 3 + (X 0 - X 2) * (↑(u 2)⁻¹ : K⟦X⟧) ^ 3 =
      (X 0 - X 2) * (↑(u 2)⁻¹ : K⟦X⟧) ^ 3 - (X 2 - X 1) * (↑(u 1)⁻¹ : K⟦X⟧) ^ 3
    ring
  fin_cases i
  · change coeff K (n + 1) (triangleLiftedForce u X 0) = (3 / 2 : K) * (x 0 + 3 * y 0) + (r 0 - r 2)
    rw [hF₀, map_sub, hE 0, hE 2]
    change -(1 / 2 : K) * (x 1 - x 0) - (3 / 2 : K) * (y 1 - y 0) + r 0 -
      (-(1 / 2 : K) * (x 0 - x 2) - (3 / 2 : K) * (y 0 - y 2) + r 2) = _
    linear_combination -(1 / 2 : K) * hx - (3 / 2 : K) * hy
  · change coeff K (n + 1) (triangleLiftedForce u X 1) = (3 / 2 : K) * (x 1 + 3 * y 1) + (r 1 - r 0)
    rw [hF₁, map_sub, hE 1, hE 0]
    change -(1 / 2 : K) * (x 2 - x 1) - (3 / 2 : K) * (y 2 - y 1) + r 1 -
      (-(1 / 2 : K) * (x 1 - x 0) - (3 / 2 : K) * (y 1 - y 0) + r 0) = _
    linear_combination -(1 / 2 : K) * hx - (3 / 2 : K) * hy
  · change coeff K (n + 1) (triangleLiftedForce u X 2) = (3 / 2 : K) * (x 2 + 3 * y 2) + (r 2 - r 1)
    rw [hF₂, map_sub, hE 2, hE 1]
    change -(1 / 2 : K) * (x 0 - x 2) - (3 / 2 : K) * (y 0 - y 2) + r 2 -
      (-(1 / 2 : K) * (x 2 - x 1) - (3 / 2 : K) * (y 2 - y 1) + r 1) = _
    linear_combination -(1 / 2 : K) * hx - (3 / 2 : K) * hy

end

end SaariVerification
