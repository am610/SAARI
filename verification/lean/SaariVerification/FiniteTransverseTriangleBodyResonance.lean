import SaariVerification.FiniteTransverseTriangleExactResonance
import SaariVerification.FiniteTriangleCenteredReduction
import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

/-- Taking cyclic differences of the internal forces gives the
relative force matrix on the three oriented edges. -/
theorem triangle_body_force_cyclic_difference {A : Type*} [CommRing A]
    (w p : Fin 3 → A) (i : Fin 3) :
    triangleCircularDifferences (triangleWeightedForce w p) i =
      triangleCyclicWeightedForce w (triangleCircularDifferences p) i := by
  fin_cases i
  · change (p 0 - p 1) * w 0 + (p 2 - p 1) * w 1 -
      ((p 1 - p 0) * w 0 + (p 2 - p 0) * w 2) =
        -(w 0 * (p 1 - p 0) + w 0 * (p 1 - p 0)) + w 1 * (p 2 - p 1) + w 2 * (p 0 - p 2)
    ring
  · change (p 1 - p 2) * w 1 + (p 0 - p 2) * w 2 -
      ((p 0 - p 1) * w 0 + (p 2 - p 1) * w 1) =
        -(w 1 * (p 2 - p 1) + w 1 * (p 2 - p 1)) + w 2 * (p 0 - p 2) + w 0 * (p 1 - p 0)
    ring
  · change (p 1 - p 0) * w 0 + (p 2 - p 0) * w 2 -
      ((p 1 - p 2) * w 1 + (p 0 - p 2) * w 2) =
        -(w 2 * (p 0 - p 2) + w 2 * (p 0 - p 2)) + w 0 * (p 1 - p 0) + w 1 * (p 2 - p 1)
    ring

set_option maxRecDepth 3700 in
set_option maxHeartbeats 4600000 in
/-- The centered body equations in a monomial time parameter give the
reciprocal profile alternatives and the cubic-profile potential cancellation. -/
theorem transverse_triangle_reciprocal_profiles_of_centered_equations {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (a : K) (ha : a ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y eX eY : Fin 3 → K⟦X⟧)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * (n : ℤ))) * HahnSeries.C a) (0 : Derivation k K K)
    let z (i : Fin 3) := (PowerSeries.constantCoeff K (u i : K⟦X⟧))⁻¹
    (∑ i, z i) = 0 →
    (∀ i, D (D (f (x i))) = t ^ (-3 * (n : ℤ)) * f (triangleLiftedForce u x i) + f (eX i)) →
    (∀ i, D (D (t ^ (2 * (n : ℤ)) * f (y i))) = t ^ (-(n : ℤ)) * f (triangleLiftedForce u y i) + f (eY i)) →
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    (q = 0 ∨ q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0) ∧
      (q = 0 → (∑ i, PowerSeries.coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = 0) := by
  intro f t D z hPot hFX hFY q s
  let A := K⟦X⟧
  let w (i : Fin 3) := (↑(u i)⁻¹ : A) ^ 3
  have hRelative (p E : Fin 3 → A) (b c : ℤ)
      (hEq : ∀ i, D (D (t ^ b * f (p i))) = t ^ c * f (triangleLiftedForce u p i) + f (E i)) :
      ∀ i, D (D (t ^ b * f (triangleCircularDifferences p i))) =
        t ^ c * f (triangleCyclicWeightedForce w (triangleCircularDifferences p) i) + f (triangleCircularDifferences E i) := by
    have hPair (i j : Fin 3) : D (D (t ^ b * f (p i - p j))) =
        t ^ c * f (triangleLiftedForce u p i - triangleLiftedForce u p j) + f (E i - E j) := by
      rw [map_sub f (p i) (p j), mul_sub, map_sub D, map_sub D, hEq i, hEq j,
        map_sub f (triangleLiftedForce u p i) (triangleLiftedForce u p j), map_sub f (E i) (E j)]
      ring
    intro i
    rw [← triangle_body_force_cyclic_difference w p i]
    fin_cases i
    · exact hPair 1 0
    · exact hPair 2 1
    · exact hPair 0 2
  have hX (i : Fin 3) : D (D (f (triangleCircularDifferences x i))) =
      t ^ (-3 * (n : ℤ)) * f (triangleCyclicWeightedForce w (triangleCircularDifferences x) i) +
        f (triangleCircularDifferences eX i) := by
    simpa only [zpow_zero, one_mul] using
      hRelative x eX 0 (-3 * (n : ℤ)) (by simpa only [zpow_zero, one_mul] using hFX) i
  exact transverse_triangle_reciprocal_profiles_of_exact_relative_equations (k := k) n hn a ha u
    (triangleCircularDifferences x) (triangleCircularDifferences y)
    (triangleCircularDifferences eX) (triangleCircularDifferences eY)
    (triangle_circular_differences_sum_zero x) (triangle_circular_differences_sum_zero y)
    (fun i => (hSq i).trans (triangle_edge_product_eq_circular_differences x y i))
    hPot hX (hRelative y eY (2 * (n : ℤ)) (-(n : ℤ)) hFY)

end

end SaariVerification
