import SaariVerification.FiniteTriangleCenteredDynamics

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 1700000 in
/-- The outer body's Newtonian equation gives the acceleration of
the center coordinate, using only its three regular signed lengths. -/
theorem finite_triangle_outer_center_acceleration {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) (x : Fin 4 → A) (w : A)
    (c : Fin 3 → A) (e : Fin 3 → Aˣ) (h0 : x 0 = 3 * w)
    (hc : ∀ j : Fin 3, x 0 - x j.succ = c j)
    (hForce : D (D (f (x 0))) = ∑ j : Fin 3, (f (x j.succ) - f (x 0)) * ((f (e j : A))⁻¹) ^ 3) :
    D (D (f w)) = f (-(algebraMap k A (3 : k)⁻¹ * (∑ j, c j * (↑(e j)⁻¹ : A) ^ 3))) := by
  have hInv : algebraMap k F (3 : k)⁻¹ * (3 : F) = 1 := by
    rw [← map_ofNat (algebraMap k F) 3, ← map_mul,
      inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0), map_one]
  have hw : f w = algebraMap k F (3 : k)⁻¹ * f (x 0) := by
    rw [h0, map_mul, map_ofNat, ← mul_assoc, hInv, one_mul]
  have hForce' : D (D (f (x 0))) = -(∑ j, f (c j * (↑(e j)⁻¹ : A) ^ 3)) := by
    rw [hForce, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hc j, map_mul, map_sub, map_pow, map_units_inv]
    ring
  rw [hw, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero,
    D.leibniz, D.map_algebraMap, smul_eq_mul, smul_zero, add_zero, hForce',
    map_neg, map_mul, f.commutes, map_sum, mul_neg]

end SaariVerification
