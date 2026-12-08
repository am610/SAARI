import SaariVerification.FiniteCubicTrianglePotential
import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.FiniteTransverseTriangleJetProfiles
import SaariVerification.FiniteTriangleSecondPlusPotential

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxHeartbeats 8400000 in
/-- The normalized cubic-root profile has coincident centered columns,
zero leading internal inertia, and scalar first corrections. -/
theorem CenteredTriangle.cubic_leading_coefficients {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let β (i : Fin 3) := ρ (P.u i : A)
      let x := ρ ∘ P.x
      let y := ρ ∘ P.y
      β 0 = 1 → x 1 - x 0 = 1 → y 1 - y 0 = 1 →
      (β 0)⁻¹ * (β 1)⁻¹ + (β 1)⁻¹ * (β 2)⁻¹ + (β 2)⁻¹ * (β 0)⁻¹ = 0 →
      (∑ i, (β i)⁻¹) = 0 ∧ (∀ i, β i ^ 3 = 1) ∧
        x = y ∧ (∑ i, x i ^ 2) = 0 ∧ (∀ i, x i ≠ 0) ∧
        (∀ i, x i ^ 3 = x 0 ^ 3) ∧
        (∀ i, coeff K 1 (P.x i) = 12 * x i ∧ coeff K 1 (P.y i) = -4 * x i) := by
  intro A t ρ D S P hn β x y hβ₀ hdX hdY hPair
  have hU := (CenteredTriangle.jet_profiles (1 / 2 : K) (by norm_num) I J U S P hn).1
  change (∑ i, (β i)⁻¹) = 0 at hU
  have hβ (i : Fin 3) : β i ≠ 0 := ((P.u i).map ρ.toMonoidHom).ne_zero
  have hC := cubic_triangle_reciprocal_cubes_eq (fun i => (β i)⁻¹) hU hPair
  have hβC (i : Fin 3) : β i ^ 3 = 1 := by
    apply inv_injective
    rw [← inv_pow, ← show β 0 ^ 3 = 1 by rw [hβ₀, one_pow], ← inv_pow]
    exact (hC i).trans (hC 0).symm
  have hCX : ∑ i, x i = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hCY : ∑ i, y i = 0 := by
    simpa only [y, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_y
  have hSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (P.inner_square i)
  have hF (z : Fin 3 → K) (hz : ∑ i, z i = 0) (i : Fin 3) :
      triangleNewtonForce β z i = -3 * z i := by
    have h := triangle_force_of_equal_signed_cubes β z (fun j => (hβC j).trans (hβC 0).symm) hz i
    simpa only [hβC 0, div_one] using h
  obtain ⟨κ, _, hProp, hNull⟩ := critical_triangle_proportional_null_columns β x y hβ hSq hU
    hCX hCY (-3) (-3) (hF x hCX) (hF y hCY)
  have hκ : κ = 1 := by
    rw [hProp 1, hProp 0, ← mul_sub, hdX, mul_one] at hdY
    exact hdY
  have hXY : x = y := by
    ext i
    rw [hProp i, hκ, one_mul]
  obtain ⟨_, hx⟩ := centered_null_triangle_column_distinct_nonzero β x y hβ hSq hCX hNull
  have hXC (i : Fin 3) : x i ^ 3 = x 0 ^ 3 := by
    have hs := hCX
    have hq := hNull
    rw [Fin.sum_univ_three] at hs hq
    have hp : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = 0 := by
      have he : 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) = 0 := by
        linear_combination (x 0 + x 1 + x 2) * hs - hq
      exact (mul_eq_zero.mp he).resolve_left two_ne_zero
    have hw := cubic_triangle_reciprocal_cubes_eq x hCX hp
    exact (hw i).trans (hw 0).symm
  refine ⟨hU, hβC, hXY, hNull, hx, hXC, fun i => ?_⟩
  have hJ := CenteredTriangle.jet_equations (1 / 2 : K) I J U S P hn
  have hX := hJ.1 i 1 (by decide)
  have hY := hJ.2.1 i 1 (by decide)
  norm_num [coeff_zero_eq_constantCoeff_apply] at hX hY
  rw [map_triangle_lifted_force ρ, hF x hCX] at hX
  rw [map_triangle_lifted_force ρ, hF y hCY, ← hXY] at hY
  constructor
  · linear_combination -4 * hX
  · linear_combination (4 / 3 : K) * hY

end

end SaariVerification.FiniteLaurentNewtonianSystem
