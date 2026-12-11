import SaariVerification.InfinityStarBalancedFrame
import SaariVerification.InfinityStarTransverseLocal
import SaariVerification.FiniteTriangleHorizontal

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 270000 in
set_option maxHeartbeats 11000000 in
/-- A transverse star in the original scaled coordinates converts to
the balanced center equations and the leading force contradiction. -/
theorem infinity_star_transverse_false_of_scaled_columns {k A F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower k A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ) (τ : Aˣ)
    (n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (ω : F) (X Y : Fin 4 → A) (x y : Fin 3 → A) (p q : Aˣ) (u e : Fin 3 → Aˣ)
    (hX : X = Fin.cons (α := fun _ => A) (3 * (z ^ (2 * n) * (p : A)))
      (fun i => x i - z ^ (2 * n) * (p : A)))
    (hY : Y = Fin.cons (α := fun _ => A) (3 * (q : A))
      (fun i => z ^ (2 * (n + s)) * y i - (q : A)))
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : A) ^ 2 = triangleEdgeProduct x y i)
    (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i) (U₀ : k) :
    let f := algebraMap A F
    let Z := f z
    let P (v : F) := D v + ω * v
    let M (v : F) := D v + (-ω) * v
    let U (i : Fin 4) := Z ^ (-(n : ℤ)) * f (X i)
    let V (i : Fin 4) := Z ^ (-(n : ℤ)) * f (Y i)
    let l (i : Fin 3) := (Z ^ s * f (u i : A))⁻¹
    (∀ a, Z ^ m * D (f a) ∈ f.range) → Z ^ m * D Z = f (τ : A) →
    (∀ i : Fin 3, W 0 i.succ = Z ^ n * f (e i : A)) →
    W (Fin.succ 0) (Fin.succ 1) = l 0 → W (Fin.succ 1) (Fin.succ 2) = l 1 →
    W (Fin.succ 2) (Fin.succ 0) = l 2 →
    (∀ i, P (P (U i)) = ∑ j, (U j - U i) * W i j ^ 3) →
    (∀ i, M (M (V i)) = ∑ j, (V j - V i) * W i j ^ 3) →
    (∑ i, l i) + (∑ i, Z ^ n * f (e i : A)) = algebraMap k F U₀ → False := by
  intro f Z P M U V l hReg hTrans hOuter h01 h12 h20 hFX hFY hU
  let fA := IsScalarTower.toAlgHom k A F
  have hf := IsFractionRing.injective A F
  have hNZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  let θ := ω + (n : F) * (D Z / Z)
  let a : ℤ := -(n : ℤ)
  let d : ℤ := n
  let X' := Fin.cons (α := fun _ => F) (3 * f (p : A))
      (fun i => Z ^ (-(2 * (n : ℤ))) * f (x i) - f (p : A))
  let Y' := Fin.cons (α := fun _ => F) (3 * f (q : A))
      (fun i => Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y i) - f (q : A))
  have hCancel : Z ^ (-(2 * (n : ℤ))) * Z ^ (2 * n) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hNZ, show -(2 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; omega, zpow_zero]
  have hXR (i : Fin 4) : Z ^ a * U i = X' i := by
    change Z ^ a * (Z ^ a * f (X i)) = _
    rw [← mul_assoc, ← zpow_add₀ hNZ, show a + a = -(2 * (n : ℤ)) by dsimp only [a]; omega, hX]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Z ^ (-(2 * (n : ℤ))) * f (3 * (z ^ (2 * n) * (p : A))) = 3 * f (p : A)
      simp only [map_mul, map_pow, map_ofNat, ← show f z = Z from rfl]
      linear_combination 3 * f (p : A) * hCancel
    · change Z ^ (-(2 * (n : ℤ))) * f (x j - z ^ (2 * n) * (p : A)) =
        Z ^ (-(2 * (n : ℤ))) * f (x j) - f (p : A)
      simp only [map_sub, map_mul, map_pow, ← show f z = Z from rfl]
      linear_combination -(f (p : A)) * hCancel
  have hYR (i : Fin 4) : Z ^ d * V i = Y' i := by
    change Z ^ d * (Z ^ a * f (Y i)) = _
    rw [← mul_assoc, ← zpow_add₀ hNZ, show d + a = 0 by dsimp only [d, a]; omega, zpow_zero, one_mul, hY]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * (q : A)) = 3 * f (q : A)
      rw [map_mul, map_ofNat]
    · change f (z ^ (2 * (n + s)) * y j - (q : A)) = Z ^ (2 * ((n : ℤ) + (s : ℤ))) * f (y j) - f (q : A)
      rw [show 2 * ((n : ℤ) + (s : ℤ)) = ((2 * (n + s) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, map_sub, map_mul, map_pow]
  have hForce (v w : Fin 4 → F) (j : ℤ) (κ : F)
      (hr : ∀ i, Z ^ j * v i = w i)
      (hF : ∀ i, D (D (v i) + κ * v i) + κ * (D (v i) + κ * v i) = ∑ l, (v l - v i) * W i l ^ 3) :
      let Q (a : F) := D a + (κ - (j : F) * (D Z / Z)) * a
      ∀ i, Q (Q (w i)) = ∑ l, (w l - w i) * W i l ^ 3 := by
    intro Q i
    have h := scaled_circular_acceleration D Z hNZ 0 j κ (v i)
    dsimp only at h
    simp only [zpow_zero, one_smul, one_mul, zero_mul, mul_zero, sub_zero, Int.cast_zero, zero_add] at h
    change Q (Q (Z ^ j * v i)) = Z ^ j * (D (D (v i) + κ * v i) + κ * (D (v i) + κ * v i)) at h
    rw [hr i] at h
    rw [h, hF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [← hr l, ← hr i]
    ring
  let T (v : F) : F →ₗ[k] F := D.toLinearMap + v • LinearMap.id
  have hFPlus : ∀ i, T θ (T θ (X' i)) = ∑ l, (X' l - X' i) * W i l ^ 3 := by
    simpa only [a, θ, Int.cast_neg, Int.cast_natCast, neg_mul, sub_neg_eq_add] using hForce U X' a ω hXR hFX
  have hFMinus : ∀ i, T (-θ) (T (-θ) (Y' i)) = ∑ l, (Y' l - Y' i) * W i l ^ 3 := by
    have hNeg : -ω - (d : F) * (D Z / Z) = -θ := by dsimp only [d, θ]; push_cast; ring
    simpa only [hNeg] using hForce V Y' d (-ω) hYR hFY
  obtain ⟨ep, eq, ex, ey, hP, hQ, hEX, hEY⟩ :=
    infinity_star_centered_force_equations fA (T θ) (T (-θ)) hNZ n s x y (p : A) (q : A) u e W hSym
      hOuter h01 h12 h20 hFPlus hFMinus
  have hInside : (∑ i, l i) ∈ f.range := by
    refine ⟨algebraMap k A U₀ - z ^ n * (∑ i, (e i : A)), ?_⟩
    rw [map_sub, map_mul, map_pow, map_sum, Finset.mul_sum, ← IsScalarTower.algebraMap_apply k A F U₀]
    change algebraMap k F U₀ - (∑ i, Z ^ n * f (e i : A)) = _
    linear_combination -hU
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  have hPotential : ∑ i, (ρ (u i : A))⁻¹ = 0 :=
    horizontal_triangle_reciprocal_residues_sum_zero f hf hNZ hzρ s (Nat.ne_of_gt hs) u hInside
  exact infinity_star_transverse_false_of_center_forces D hz m τ n s hn hs θ p q x y ex ey ep eq u
    hSq hx hy hPotential hReg hTrans hP hQ hEX hEY

end SaariVerification
