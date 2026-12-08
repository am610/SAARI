import SaariVerification.FiniteTriangleCriticalShape
import Mathlib.RingTheory.Derivation.Basic

/-!
The zero-inertia branch of the critical triangle gives constant length
ratios and the common scalar force equation directly.
-/
namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 1700000 in
/-- A centered critical triangle with null bilinear inertia and zero
    signed potential satisfies the scalar equations on its first edge.
    Its signed-length ratios are differential constants. -/
theorem critical_triangle_null_inertia_scalar_dynamics {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    (β x y : Fin 3 → F) (hβ : ∀ i, β i ≠ 0)
    (hSq : ∀ i, β i ^ 2 = triangleEdgeProduct x y i) (hU : (∑ i, (β i)⁻¹) = 0)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hInertia : (∑ i, x i * y i) = 0)
    (hForceX : ∀ i, D (D (x i)) = triangleNewtonForce β x i)
    (hForceY : ∀ i, D (D (y i)) = triangleNewtonForce β y i) :
    let a := x 1 - x 0
    let b := y 1 - y 0
    (∀ i, D (β i / β 0) = 0) ∧ (β 0) ^ 2 = a * b ∧
      D (D a) = -3 / (β 0) ^ 3 * a ∧ D (D b) = -3 / (β 0) ^ 3 * b := by
  have hSignedSquares : (∑ i, β i ^ 2) = 0 := by
    simp only [hSq, triangle_centered_sum_edge_products x y hCenterX, hInertia, mul_zero]
  have hCubed := triangle_signed_lengths_cubes_eq β hβ hU hSignedSquares
  have hCube (i : Fin 3) : β i ^ 3 = β 0 ^ 3 := (hCubed i).trans (hCubed 0).symm
  have hScalar (v : Fin 3 → F) (hCenter : (∑ i, v i) = 0)
      (hForce : ∀ i, D (D (v i)) = triangleNewtonForce β v i) :
      D (D (v 1 - v 0)) = -3 / (β 0) ^ 3 * (v 1 - v 0) := by
    have he := triangle_force_of_equal_signed_cubes β v hCube hCenter
    rw [map_sub D, map_sub D, hForce 1, hForce 0, he 1, he 0, ← mul_sub, neg_div]
  refine ⟨?_, hSq 0, hScalar x hCenterX hForceX, hScalar y hCenterY hForceY⟩
  intro i
  let r := β i / β 0
  have hr : r ≠ 0 := div_ne_zero (hβ i) (hβ 0)
  have he : r ^ 3 = 1 := by
    dsimp only [r]
    rw [div_pow, hCube, div_self (pow_ne_zero 3 (hβ 0))]
  have hd := congrArg D he
  simp only [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    D.map_one_eq_zero] at hd
  have hLinear : ((3 : F) * r ^ 2) * D r = 0 := by linear_combination hd
  exact (mul_eq_zero.mp hLinear).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))

end SaariVerification
