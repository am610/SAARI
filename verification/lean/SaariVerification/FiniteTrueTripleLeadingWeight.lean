import SaariVerification.FiniteTrueTripleJetEquations
import SaariVerification.FiniteTransverseTriangleBodyCoefficients

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 3800 in
set_option maxHeartbeats 7300000 in
/-- At a factored true triple the common leading inverse cube is
fixed by the time multiplier and the degree of the uniformizer. -/
theorem CenteredTrueTriple.leading_inverse_cube {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (N : ℕ) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), 3 * P.m = N →
      (constantCoeff K (P.u 0 : K⟦X⟧))⁻¹ ^ 3 = (2 / 3 : K) * a ^ 2 * (P.m : K) ^ 2 := by
  intro t D S P hTime
  let ρ := constantCoeff K
  let β (i : Fin 3) := ρ (P.u i : K⟦X⟧)
  let x := ρ ∘ P.x
  let y := ρ ∘ P.y
  have hX : ∑ i, x i = 0 := by
    simpa only [x, Function.comp_apply, map_sum, map_zero] using congrArg ρ P.centered_x
  have hC (i : Fin 3) : β i ^ 3 = β 0 ^ 3 := P.signed_cubes i
  have hForce (i : Fin 3) : triangleNewtonForce β x i = -3 * (β 0)⁻¹ ^ 3 * x i := by
    simpa only [inv_pow, div_eq_mul_inv, neg_mul] using
      triangle_force_of_equal_signed_cubes β x hC hX i
  have hJ := (CenteredTrueTriple.inner_jet_equations a N I J U S P hTime).1
  have hj : ¬ 4 * P.m ≤ (0 : ℕ) := by have := P.positive_order; omega
  have hRec (i : Fin 3) : -(2 : K) * a ^ 2 * (P.m : K) ^ 2 * x i =
      -3 * (β 0)⁻¹ ^ 3 * x i := by
    have h := hJ i 0
    simp only [hj, if_false, add_zero, coeff_zero_eq_constantCoeff_apply, Nat.cast_zero, zero_add, zero_sub] at h
    rw [map_triangle_lifted_force ρ, hForce] at h
    change a ^ 2 * (2 * (P.m : K)) * -(P.m : K) * x i = _ at h
    linear_combination h
  have hSq : β 0 ^ 2 = (x 1 - x 0) * (y 1 - y 0) := by
    have h := congrArg ρ (P.inner_square 0)
    change ρ ((P.u 0 : K⟦X⟧) ^ 2) = ρ ((P.x 1 - P.x 0) * (P.y 1 - P.y 0)) at h
    simpa only [map_pow ρ, map_mul ρ, map_sub ρ] using h
  have hβ : β 0 ≠ 0 := ((P.u 0).map ρ.toMonoidHom).ne_zero
  have hSep : x 1 - x 0 ≠ 0 := left_ne_zero_of_mul (hSq.symm.trans_ne (pow_ne_zero 2 hβ))
  change (β 0)⁻¹ ^ 3 = (2 / 3 : K) * a ^ 2 * (P.m : K) ^ 2
  apply mul_right_cancel₀ hSep
  linear_combination (hRec 1 - hRec 0) / 3

end

end SaariVerification.FiniteLaurentNewtonianSystem
