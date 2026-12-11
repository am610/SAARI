import SaariVerification.FiniteTransverseTriangleBodyCoefficients
import SaariVerification.FiniteTransverseTriangleInnerPotential
import SaariVerification.FiniteCubicTriangleExteriorPotential

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- Additive coefficient and residue maps commute with cyclic differences. -/
theorem map_triangle_circular_differences {A B : Type*} [AddGroup A] [AddGroup B]
    (f : A →+ B) (x : Fin 3 → A) (i : Fin 3) :
    f (triangleCircularDifferences x i) = triangleCircularDifferences (f ∘ x) i := by
  fin_cases i <;> exact map_sub f _ _

set_option maxRecDepth 3900 in
set_option maxHeartbeats 12500000 in
/-- The exact Newtonian equations determine the inner contribution to the
regular potential of an isolated finite transverse triangle. -/
theorem finite_transverse_triangle_newtonian_potential {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (a : K) (ha : a ≠ 0) (u e : Fin 3 → K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) (U : k) :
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
    let FX := triangleNewtonForce β (ρ ∘ x)
    let FY := triangleNewtonForce β (ρ ∘ y)
    (∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i) →
    (∀ i, D (D (f (x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (extX i)) →
    (∀ i, D (D (f (z ^ N * y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (extY i)) →
    (∑ i, (f (z ^ n * (u i : A)))⁻¹) + (∑ i, (f (e i : A))⁻¹) = algebraMap k L U →
    C * (algebraMap k K U - ∑ i, (ρ (e i : A))⁻¹) = -(1 / 3 : K) * (∑ i, FX i * FY i) := by
  intro A L z f t ρ N D C β FX FY hSquare hFX hFY hTotal
  obtain ⟨hGap, hFirstX, hFirstY⟩ :=
    finite_transverse_triangle_body_first_coefficients (k := k) n hn a ha u x y extX extY hFX hFY
  let dx := triangleCircularDifferences x
  let dy := triangleCircularDifferences y
  have hGapDiff (p : Fin 3 → A) (hp : ∀ i j, 0 < j → j < n → coeff K j (p i) = 0)
      (i : Fin 3) (j : ℕ) (hj : 0 < j) (hj' : j < n) :
      coeff K j (triangleCircularDifferences p i) = 0 := by
    let g : A →+ K := (coeff K j).toAddMonoidHom
    change g (triangleCircularDifferences p i) = 0
    rw [map_triangle_circular_differences g]
    have h0 : (g ∘ p) = fun _ => 0 := funext fun l => hp l j hj hj'
    rw [h0]
    fin_cases i <;> exact sub_self _
  have hFirstDiffX (i : Fin 3) : C * coeff K n (dx i) = -triangleCircularDifferences FX i := by
    have h (j : Fin 3) : C * coeff K n (x j) = -FX j := hFirstX j
    fin_cases i <;> (change C * coeff K n (_ - _) = -(_ - _); rw [map_sub, mul_sub, h, h]; ring)
  have hFirstDiffY (i : Fin 3) : 3 * C * coeff K n (dy i) = triangleCircularDifferences FY i := by
    have h (j : Fin 3) : 3 * C * coeff K n (y j) = FY j := hFirstY j
    fin_cases i <;> (change 3 * C * coeff K n (_ - _) = _ - _; rw [map_sub, mul_sub, h, h])
  have hInner := finite_transverse_triangle_inner_potential_coeff n hn C u dx dy (ρ ∘ x) (ρ ∘ y)
    (fun i => (hSquare i).trans (triangle_edge_product_eq_circular_differences x y i))
    (map_triangle_circular_differences ρ.toAddMonoidHom x)
    (map_triangle_circular_differences ρ.toAddMonoidHom y)
    (hGapDiff x fun i j h h' => (hGap i j h h').1)
    (hGapDiff y fun i j h h' => (hGap i j h h').2) hFirstDiffX hFirstDiffY
  have hPotential := finite_transverse_triangle_potential_constant_coeff n u e U hTotal
  change C * (∑ i, coeff K n (↑(u i)⁻¹ : A)) = _ at hInner
  change (∑ i, coeff K n (↑(u i)⁻¹ : A)) + (∑ i, (ρ (e i : A))⁻¹) = algebraMap k K U at hPotential
  rw [← eq_sub_of_add_eq hPotential]
  exact hInner

end

end SaariVerification
