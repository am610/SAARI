import SaariVerification.FiniteTransverseAttachedSmallForce
import SaariVerification.MonomialTimeFactoredPosition

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxRecDepth 3900 in
set_option maxHeartbeats 5400000 in
/-- The small opposite difference of maximal order is linear in
physical time whenever the time order exceeds the largest force pole. -/
theorem finite_transverse_attached_opposite_resonance {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s : ℕ) (hs : 0 < s) (a : K) (ha : a ≠ 0)
    (n : Fin 4 → ℕ) (hMax : ∀ i : Fin 3, n i.castSucc ≤ s) (hOpposite : n 2 = s)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (y ext : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let r (i : Fin 4) := z ^ n i * (u i : A)
    y 0 = z ^ (2 * n 0) * (v 0 : A) →
    y 1 = z ^ (2 * n 1) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (r j))⁻¹ ^ 3) i + f (ext i)) →
    3 * s < 2 * N → 2 * s = N := by
  intro A L z f t D r hy₀ hy₁ hy₂ hForce hTime
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : g z = t := PowerSeries.coe_X
  let Fsmall (i : Fin 3) := z ^ (s - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  let F := Fsmall 0 - Fsmall 1 - 2 * Fsmall 2 + z ^ s * (ext 1 - ext 0)
  have h : f F = t ^ s * D (D (f (y 1 - y 0))) := by
    simpa only [hz] using attached_triangle_opposite_small_acceleration_scaled
      g D (hz.symm ▸ ht) s n u v y ext hMax hy₀ hy₁ hy₂ hForce
  have hScaled : f F = t ^ s * D (D (f (z ^ (2 * s) * (v 2 : A)))) := by
    rw [hy₂, hOpposite] at h
    exact h
  exact monomial_time_factored_position_resonance (k := k) N s (2 * s) (by omega)
    a ha (v 2 : A) F ((v 2).map (PowerSeries.constantCoeff K).toMonoidHom).ne_zero hScaled (by omega)

end

end SaariVerification
