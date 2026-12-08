import SaariVerification.ScaledCircularAcceleration
import SaariVerification.TangentCircularForceOrder

namespace SaariVerification

set_option maxHeartbeats 3500000 in
/-- At a tangent divisor, the physical forces on two strong coordinates
and one weak coordinate determine regularity of the scaled angular
speed and the earliest possible force on the small coordinate. -/
theorem infinity_tangent_circular_force_delay
    {k A F : Type*} [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m n r : ℤ) (s : ℕ) (hs : 0 < s)
    (c : A) (ω : F) (x y : Aˣ) (a : A) :
    let f := algebraMap A F
    let Z := f z
    let X (v : F) := Z ^ (-n) * v
    let P (v : F) := D v + ω * v
    (∀ a, Z ^ m * D (f a) ∈ f.range) → Z ^ m * D Z = f (z * c) →
    HasUniformizerOrder f z (P (P (X (f (x : A))))) (-n - 3 * (s : ℤ)) →
    Z ^ n * P (P (X (f (y : A)))) ∈ f.range →
    HasUniformizerOrder f z (P (P (X (Z ^ r * f a)))) (-n - 3 * (s : ℤ)) →
    Z ^ m * ω ∈ f.range ∧ r ≤ 2 * m - 3 * (s : ℤ) := by
  intro f Z X P hD hTan hStrong hWeak hSmall
  have hz₀ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  let Δ : Derivation k F F := Z ^ m • D
  let b := Δ Z / Z
  let ω' := Z ^ m * ω - (n : F) * b
  let γ := (m : F) * b
  let T (v : F) := Δ v + ω' * v
  let acc (v : F) := T (T v) - γ * T v
  have hB : b = f c := by
    change (Z ^ m * D Z) / Z = f c
    rw [hTan, map_mul]
    change (Z * f c) / Z = f c
    rw [mul_comm, mul_div_cancel_right₀ _ hz₀]
  have hLog : b ∈ f.range := ⟨c, hB.symm⟩
  have hM : (m : F) ∈ f.range := ⟨m, map_intCast f m⟩
  have hN : (n : F) ∈ f.range := ⟨n, map_intCast f n⟩
  have hγ : γ ∈ f.range := f.range.mul_mem hM hLog
  let l := D Z / Z
  have hB' : b = Z ^ m * l := by
    change (Z ^ m * D Z) / Z = _
    rw [mul_div_assoc]
  have hω' : ω' = Z ^ m * (ω - (n : F) * l) := by
    rw [show ω' = Z ^ m * ω - (n : F) * b from rfl, hB']
    ring
  have hγ' : γ = Z ^ m * (m : F) * l := by
    rw [show γ = (m : F) * b from rfl, hB']
    ring
  have hAcc (v : F) : acc v = Z ^ (2 * m + n) * P (P (X v)) := by
    have hScale : Z ^ n * X v = v := by
      change Z ^ n * (Z ^ (-n) * v) = v
      rw [← mul_assoc, ← zpow_add₀ hz₀, add_neg_cancel, zpow_zero, one_mul]
    have h := scaled_circular_acceleration D Z hz₀ m n ω (X v)
    change Δ (Δ (Z ^ n * X v) + (Z ^ m * (ω - (n : F) * l)) * (Z ^ n * X v)) +
      (Z ^ m * (ω - (n : F) * l)) *
        (Δ (Z ^ n * X v) + (Z ^ m * (ω - (n : F) * l)) * (Z ^ n * X v)) -
      (Z ^ m * (m : F) * l) *
        (Δ (Z ^ n * X v) + (Z ^ m * (ω - (n : F) * l)) * (Z ^ n * X v)) =
      Z ^ (2 * m + n) * P (P (X v)) at h
    rw [hScale, ← hω', ← hγ'] at h
    exact h
  have hOrder (v : F) (hForce : HasUniformizerOrder f z (P (P (X v))) (-n - 3 * (s : ℤ))) :
      HasUniformizerOrder f z (acc v) (2 * m - 3 * (s : ℤ)) := by
    rw [hAcc, show 2 * m - 3 * (s : ℤ) = (2 * m + n) + (-n - 3 * (s : ℤ)) by omega]
    exact hForce.scale hz₀ _
  have hWeak' : Z ^ (-(2 * m)) * acc (f (y : A)) ∈ f.range := by
    rw [hAcc, ← mul_assoc, ← zpow_add₀ hz₀, show -(2 * m) + (2 * m + n) = n by omega]
    exact hWeak
  obtain ⟨hω, hr⟩ := tangent_circular_force_order_ge hz Δ ω' γ x y a (2 * m - 3 * (s : ℤ)) (2 * m) r
    (by omega) hD hLog hγ (hOrder _ hStrong) hWeak' (hOrder _ hSmall)
  refine ⟨?_, hr⟩
  have h := f.range.add_mem hω (f.range.mul_mem hN hLog)
  change ω' + (n : F) * b ∈ f.range at h
  rw [show ω' + (n : F) * b = Z ^ m * ω by dsimp only [ω']; ring] at h
  exact h

end SaariVerification
