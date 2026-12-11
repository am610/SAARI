import SaariVerification.FiniteTransverseAttachedSmallForce
import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 2600 in
set_option maxHeartbeats 6200000 in
/-- When the two incident edges have equal length order, their large
forces give the first residue of the attached plus acceleration. -/
theorem finite_transverse_attached_plus_scaled_force {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule)
    (s : ℕ) (hs : 0 < s) (n : Fin 4 → ℕ) (h₀ : n 0 = s) (h₁ : n 1 = s) (hA : n 3 < 3 * s)
    (u : Fin 4 → K⟦X⟧ˣ) (v : K⟦X⟧ˣ) (x ext : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let R (i : Fin 4) := z ^ n i * (u i : A)
    x 2 = z ^ (2 * n 3) * (v : A) →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (R j))⁻¹ ^ 3) i + f (ext i)) →
    ∃ F : A, f F = t ^ (3 * s) * D (D (f (x 2))) ∧
      ρ F = -(ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3) := by
  intro A L z f t ρ R hx hForce
  have hz : f z = t := PowerSeries.coe_X
  have ht : f z ≠ 0 := hz.symm ▸ HahnSeries.single_ne_zero one_ne_zero
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  let w (i : Fin 4) := (f (R i))⁻¹ ^ 3
  let V (i : Fin 4) := (↑(u i)⁻¹ : A) ^ 3
  let small := z ^ (3 * s - n 3) * (v : A) * V 3
  have hW (i : Fin 4) (hi : n i = s) : f (V i) = t ^ (3 * s) * w i := by
    have h := map_alternating_path_scaled_weight f ht (n i) (fun _ => n i) (fun _ => u i) 0 le_rfl
    have he : f (V i) = t ^ (3 * n i) * w i := by
      simpa only [alternatingPathScaledWeight, Nat.sub_self, mul_zero, pow_zero, one_mul, hz] using h
    rwa [hi] at he
  have hSmall : f small = t ^ (3 * s) * (f (x 2) * w 3) := by
    simpa only [← hx, hz] using map_signed_inverse_cube_times_small_component f ht
      (n 3) (3 * s) hA.le (u 3) v
  let F := -x 0 * V 0 - x 1 * V 1 - 2 * small + z ^ (3 * s) * ext 2
  refine ⟨F, ?_, ?_⟩
  · rw [hForce 2]
    change f F = t ^ (3 * s) * (-f (x 0) * w 0 - f (x 1) * w 1 - 2 * f (x 2) * w 3 + f (ext 2))
    simp only [F, map_add f, map_sub f, map_mul f, map_neg f, map_pow f, map_ofNat f,
      hW 0 h₀, hW 1 h₁, hSmall, hz]
    ring
  · have hSmall₀ : ρ small = 0 := by
      simp only [small, map_mul, map_pow, hzρ, zero_pow (by omega : 3 * s - n 3 ≠ 0), zero_mul]
    simp only [F, map_add, map_sub, map_mul, map_neg, map_pow, hzρ, hSmall₀,
      zero_pow (by omega : 3 * s ≠ 0), zero_mul, mul_zero, sub_zero, add_zero]
    simp only [V, map_pow, map_units_inv]
    ring

end

end SaariVerification
