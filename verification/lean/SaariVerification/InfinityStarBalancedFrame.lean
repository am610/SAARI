import SaariVerification.InfinityStarCenteredForce
import SaariVerification.InfinityStarTangentOrder

namespace SaariVerification

open scoped BigOperators

private theorem circular_newton_reweighted {k F : Type*}
    [Field k] [Field F] [Algebra k F] (D : Derivation k F F)
    (Z : F) (hz : Z ≠ 0) (a : ℤ) (ω : F) (X : Fin 4 → F) (W : Fin 4 → Fin 4 → F) :
    let P (v : F) := D v + ω * v
    let θ := ω - (a : F) * (D Z / Z)
    let Q (v : F) := D v + θ * v
    let Y (i : Fin 4) := Z ^ a * X i
    (∀ i, P (P (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    ∀ i, Q (Q (Y i)) = ∑ j, (Y j - Y i) * W i j ^ 3 := by
  intro P θ Q Y hForce i
  have h := scaled_circular_acceleration D Z hz 0 a ω (X i)
  dsimp only at h
  simp only [zpow_zero, one_smul, one_mul, zero_mul, mul_zero, sub_zero, Int.cast_zero, zero_add] at h
  change Q (Q (Y i)) = Z ^ a * P (P (X i)) at h
  rw [h, hForce, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Y]
  ring

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 5900000 in
/-- Balancing the two center weights of a star converts the original
circular equations to the weighted equations in the regular-center
frame. On a tangent divisor the balanced angular rate is regular
after scaling by physical time. -/
theorem infinity_star_tangent_order_in_regular_center_frame {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (f : A →ₐ[k] F) (hf : f.toRingHom = algebraMap A F)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (n s : ℕ) (hs : 0 < s)
    (ω : F) (X Y : Fin 4 → A) (x y : Fin 3 → A) (p q : Aˣ) (u e : Fin 3 → Aˣ)
    (hX : X = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
      (fun i => x i - z ^ (2 * n) * (p : A)))
    (hY : Y = Fin.cons (α := fun _ => A) (3 * (q : A))
      (fun i => z ^ (2 * (n + s)) * y i - (q : A)))
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) :
    let Z := f z
    let Δ : Derivation k F F := Z ^ m • D
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let U (i : Fin 4) := Z ^ (-(n : ℤ)) * f (X i)
    let V (i : Fin 4) := Z ^ (-(n : ℤ)) * f (Y i)
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ a, Δ (f a) ∈ f.toRingHom.range) → Δ Z / Z ∈ f.toRingHom.range →
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 →
    W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, P (P (U i)) = ∑ j, (U j - U i) * W i j ^ 3) →
    (∀ i, M (M (V i)) = ∑ j, (V j - V i) * W i j ^ 3) →
    Z ^ m * (ω + (n : F) * (D Z / Z)) ∈ f.toRingHom.range ∧ 3 * (s : ℤ) ≤ 2 * m := by
  intro Z Δ P M U V l hReg hLog hOuter h01 h12 h20 hForceX hForceY
  have hInj : Function.Injective f := by
    change Function.Injective f.toRingHom
    rw [hf]
    exact IsFractionRing.injective A F
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f.toRingHom hInj).mpr hz.ne_zero
  let a : ℤ := -(2 * (n : ℤ))
  let b : ℤ := 2 * ((n : ℤ) + (s : ℤ))
  let θ := ω + (n : F) * (D Z / Z)
  let T (v : F) : F →ₗ[k] F := D.toLinearMap + v • LinearMap.id
  let X' := Fin.cons (α := fun _ => F) (3 * f (p : A)) (fun i => Z ^ a * f (x i) - f (p : A))
  let Y' := Fin.cons (α := fun _ => F) (3 * f (q : A)) (fun i => Z ^ b * f (y i) - f (q : A))
  have hCancel : Z ^ a * Z ^ (2 * n) = 1 := by
    rw [← zpow_natCast Z (2 * n), ← zpow_add₀ hz₀, show a + ((2 * n : ℕ) : ℤ) = 0 by
      dsimp only [a]; push_cast; omega, zpow_zero]
  have hXP (i : Fin 4) : Z ^ (-(n : ℤ)) * U i = X' i := by
    change Z ^ (-(n : ℤ)) * (Z ^ (-(n : ℤ)) * f (X i)) = _
    rw [← mul_assoc, ← zpow_add₀ hz₀, show -(n : ℤ) + -(n : ℤ) = a by dsimp only [a]; omega, hX]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Z ^ a * f (3 * (z ^ (2 * n) * (p : A))) = 3 * f (p : A)
      simp only [map_mul, map_pow, map_ofNat, ← show f z = Z from rfl]
      linear_combination 3 * f (p : A) * hCancel
    · change Z ^ a * f (x j - z ^ (2 * n) * (p : A)) = Z ^ a * f (x j) - f (p : A)
      simp only [map_sub, map_mul, map_pow, ← show f z = Z from rfl]
      linear_combination -(f (p : A)) * hCancel
  have hYP (i : Fin 4) : Z ^ (n : ℤ) * V i = Y' i := by
    change Z ^ (n : ℤ) * (Z ^ (-(n : ℤ)) * f (Y i)) = _
    rw [← mul_assoc, ← zpow_add₀ hz₀, add_neg_cancel, zpow_zero, one_mul, hY]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * (q : A)) = 3 * f (q : A)
      rw [map_mul, map_ofNat]
    · change f (z ^ (2 * (n + s)) * y j - (q : A)) = Z ^ b * f (y j) - f (q : A)
      have hb : b = ((2 * (n + s) : ℕ) : ℤ) := by dsimp only [b]; push_cast; ring
      rw [hb, zpow_natCast, map_sub, map_mul, map_pow]
  have hNX := circular_newton_reweighted D Z hz₀ (-(n : ℤ)) ω U W hForceX
  have hNY := circular_newton_reweighted D Z hz₀ (n : ℤ) (-ω) V W hForceY
  have hAngY : -ω - ((n : ℤ) : F) * (D Z / Z) = -θ := by
    dsimp only [θ]
    push_cast
    ring
  have hNewX : ∀ i, T θ (T θ (X' i)) = ∑ j, (X' j - X' i) * W i j ^ 3 := by
    intro i
    have hi := hNX i
    dsimp only at hi
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add, hXP] at hi
    exact hi
  have hNewY : ∀ i, T (-θ) (T (-θ) (Y' i)) = ∑ j, (Y' j - Y' i) * W i j ^ 3 := by
    intro i
    have hi := hNY i
    dsimp only at hi
    rw [hAngY, hYP] at hi
    simp only [hYP] at hi
    exact hi
  obtain ⟨ep, eq, ex, ey, hP, hQ, hEX, hEY⟩ :=
    infinity_star_centered_force_equations f (T θ) (T (-θ)) hz₀ n s x y (p : A) (q : A) u e W hSym
      hOuter h01 h12 h20 hNewX hNewY
  have hWeakP : Z ^ (-(n : ℤ)) * T θ (T θ (f (p : A))) ∈ f.toRingHom.range := by
    refine ⟨ep, ?_⟩
    rw [hP, ← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul]
    rfl
  have hWeakQ : Z ^ (-(3 * (n : ℤ))) * T (-θ) (T (-θ) (f (q : A))) ∈ f.toRingHom.range := by
    refine ⟨eq, ?_⟩
    rw [hQ, ← mul_assoc, ← zpow_add₀ hz₀, neg_add_cancel, zpow_zero, one_mul]
    rfl
  exact infinity_star_tangent_time_order_of_force_equations f hf D hz m n s hs θ p q u x y ex ey hSq
    hReg hLog hEX hEY hWeakP hWeakQ

end SaariVerification
