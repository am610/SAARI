import SaariVerification.AdjacentTangentialLowerOrder

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 3900000 in
/-- Horizontal differentiation lets the common pole scale be removed
from both sides of Newton's equations. The reciprocal weights are
retained at the scale of the two vanishing edges. -/
theorem infinity_adjacent_horizontal_scaled_newton {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f)
    (E : Derivation k F F) (D : Derivation k A A) {z : A} (hz : f z ≠ 0) (hDz : D z = 0)
    (m s n δ : ℕ) (hExp : 2 * m = 3 * s + δ)
    (hD : ∀ a, f (D a) = f z ^ m * E (f a))
    (x : Fin 4 → A) (w : Fin 4 → Fin 4 → A) (W : Fin 4 → Fin 4 → F) :
    let Z := f z
    let X (a : Fin 4) := Z ^ (-(n : ℤ)) * f (x a)
    (∀ a b, f (w a b) = Z ^ s * W a b) →
    (∀ a, E (E (X a)) = ∑ b, (X b - X a) * W a b ^ 3) →
    ∀ a, D (D (x a)) = z ^ δ * ∑ b, (x b - x a) * w a b ^ 3 := by
  intro Z X hw hNewton a
  have hZ : E Z = 0 := by
    have he := hD z
    rw [hDz, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero m hz)
  have hPow : E (Z ^ (-(n : ℤ))) = 0 := by
    simp only [E.leibniz_zpow, hZ, smul_zero, mul_zero]
  have hDeriv (v : F) : E (Z ^ (-(n : ℤ)) * v) = Z ^ (-(n : ℤ)) * E v := by
    rw [E.leibniz, hPow, smul_zero, add_zero, smul_eq_mul]
  have hAcceleration : E (E (f (x a))) = ∑ b, (f (x b) - f (x a)) * W a b ^ 3 := by
    apply mul_left_cancel₀ (zpow_ne_zero _ hz)
    have he := hNewton a
    dsimp only [X] at he
    simp only [hDeriv, ← mul_sub, mul_assoc, ← Finset.mul_sum] at he
    exact he
  have hScale : Z ^ (2 * m) * E (E (f (x a))) = f (D (D (x a))) := by
    simpa only [pow_zero, one_mul] using horizontal_scaled_second_derivative f E D hz hDz m hD (x a) 0
  apply hf
  rw [← hScale, hAcceleration, map_mul, map_pow, map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, map_sub, map_pow, hw, hExp, pow_add, mul_pow,
    show Z ^ (3 * s) = (Z ^ s) ^ 3 by rw [← pow_mul, Nat.mul_comm]]
  ring

end SaariVerification
