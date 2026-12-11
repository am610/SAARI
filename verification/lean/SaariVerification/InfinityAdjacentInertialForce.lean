import SaariVerification.HorizontalTimeExtension

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3000000 in
/-- Exact logarithmic rotation turns the weighted circular force into
the physical inertial force over the extended field. -/
theorem infinity_adjacent_inertial_circular_dynamics {k F G : Type*}
    [CommRing k] [Field F] [Field G] [Algebra k F] [Algebra k G]
    (D : Derivation k F F) (E : Derivation k G G) (b : F →ₐ[k] G)
    (hD : ∀ x, E (b x) = b (D x)) (ω : F) (r : G) (hRot : E r = b ω * r)
    (x : Fin 4 → F) (W : Fin 4 → Fin 4 → F) :
    let P (v : F) := D v + ω * v
    let X (a : Fin 4) := r * b (x a)
    (∀ i, P (P (x i)) = ∑ j, (x j - x i) * W i j ^ 3) →
    ∀ i, E (E (X i)) = ∑ j, (X j - X i) * b (W i j) ^ 3 := by
  intro P X hForce i
  have hE (a : F) : E (r * b a) = r * b (P a) := by
    rw [E.leibniz, hD, hRot, show P a = D a + ω * a from rfl, map_add, map_mul]
    simp only [smul_eq_mul]
    ring
  change E (E (r * b (x i))) = _
  rw [hE, hE, hForce, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [X, map_mul, map_sub, map_pow]
  ring

end SaariVerification
