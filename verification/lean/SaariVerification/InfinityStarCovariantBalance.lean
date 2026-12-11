import SaariVerification.ScaledCircularAcceleration

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 2800000 in
/-- Reciprocal monomial reweighting retains the circular products and
the covariant angular and kinetic pairings. -/
theorem infinity_star_covariant_balance {k F : Type*}
    [Field k] [Field F] [Algebra k F] (D : Derivation k F F)
    (z : F) (hz : z ≠ 0) (n : ℕ) (ω : F) (x y : Fin 4 → F) :
    let a : ℤ := -(n : ℤ)
    let b : ℤ := n
    let θ := ω + (n : F) * (D z / z)
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let P' (v : F) := D v + θ * v
    let M' (v : F) := D v + (-θ) * v
    let X (i : Fin 4) := z ^ a * x i
    let Y (i : Fin 4) := z ^ b * y i
    (∑ i, X i * Y i) = (∑ i, x i * y i) ∧
    (∑ i, (X i * M' (Y i) - P' (X i) * Y i)) = (∑ i, (x i * M (y i) - P (x i) * y i)) ∧
    (∑ i, P' (X i) * M' (Y i)) = (∑ i, P (x i) * M (y i)) := by
  intro a b θ P M P' M' X Y
  have hVelocity (c : ℤ) (v κ : F) :
      D (z ^ c * v) + (κ - (c : F) * (D z / z)) * (z ^ c * v) = z ^ c * (D v + κ * v) := by
    have hPower : D (z ^ c) = (c : F) * (D z / z) * z ^ c := by
      rw [D.leibniz_zpow, zpow_sub₀ hz, zpow_one]
      simp only [zsmul_eq_mul, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hPower]
    ring
  have hP (i : Fin 4) : P' (X i) = z ^ a * P (x i) := by
    simpa only [P', X, a, θ, Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add, P] using
      hVelocity a (x i) ω
  have hM (i : Fin 4) : M' (Y i) = z ^ b * M (y i) := by
    have hθ : -θ = -ω - (b : F) * (D z / z) := by
      dsimp only [θ, b]
      push_cast
      ring
    simpa only [M', Y, hθ, M] using hVelocity b (y i) (-ω)
  have hCancel (u v : F) : (z ^ a * u) * (z ^ b * v) = u * v := by
    rw [mul_mul_mul_comm, ← zpow_add₀ hz, show a + b = 0 by dsimp only [a, b]; omega, zpow_zero, one_mul]
  refine ⟨Finset.sum_congr rfl (fun i _ => hCancel (x i) (y i)), ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [hP, hM]
    exact congrArg₂ Sub.sub (hCancel (x i) (M (y i))) (hCancel (P (x i)) (y i))
  · apply Finset.sum_congr rfl
    intro i _
    rw [hP, hM, hCancel]

end SaariVerification
