import SaariVerification.FiniteAttachedTriangleScaledForces

namespace SaariVerification

/-- A small circular difference cancels two of the three powers of
the signed length in the Newtonian inverse-cube force. -/
theorem map_signed_inverse_cube_times_small_component {A F : Type*}
    [CommRing A] [Field F] (f : A →+* F) {z : A} (hz : f z ≠ 0)
    (n s : ℕ) (hns : n ≤ s) (u v : Aˣ) :
    f (z ^ (s - n) * (v : A) * (↑u⁻¹ : A) ^ 3) =
      f z ^ s * (f (z ^ (2 * n) * (v : A)) * (f (z ^ n * (u : A)))⁻¹ ^ 3) := by
  have h := map_alternating_path_scaled_weight f hz n (fun _ => n) (fun _ => u) 0 le_rfl
  have hInv : f ((↑u⁻¹ : A) ^ 3) = f z ^ (3 * n) * (f (z ^ n * (u : A)))⁻¹ ^ 3 := by
    simpa only [alternatingPathScaledWeight, Nat.sub_self, mul_zero, pow_zero, one_mul] using h
  rw [map_mul f (z ^ (s - n) * (v : A)), map_mul f (z ^ (s - n)) (v : A),
    map_pow f z (s - n), hInv, map_mul f (z ^ (2 * n)) (v : A), map_pow f z (2 * n)]
  have hPow : f z ^ (s - n) * f z ^ (3 * n) = f z ^ s * f z ^ (2 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  linear_combination (f (v : A) * (f (z ^ n * (u : A)))⁻¹ ^ 3) * hPow

set_option maxHeartbeats 7300000 in
/-- Subtracting the two incident minus equations cancels the attachment.
Each surviving singular force has a small displacement, so division
by the maximum length order clears every force pole. -/
theorem attached_triangle_opposite_small_acceleration_scaled {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (n : Fin 4 → ℕ) (u : Fin 4 → Aˣ) (v : Fin 3 → Aˣ) (y ext : Fin 3 → A)
    (hMax : ∀ i : Fin 3, n i.castSucc ≤ s)
    (h₀ : y 0 = z ^ (2 * n 0) * (v 0 : A)) (h₁ : y 1 = z ^ (2 * n 1) * (v 1 : A))
    (h₂ : y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A)) :
    let r (i : Fin 4) := z ^ n i * (u i : A)
    let w (i : Fin 4) := (f (r i))⁻¹ ^ 3
    let Fsmall (i : Fin 3) := z ^ (s - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) w i + f (ext i)) →
    f (Fsmall 0 - Fsmall 1 - 2 * Fsmall 2 + z ^ s * (ext 1 - ext 0)) =
      f z ^ s * D (D (f (y 1 - y 0))) := by
  intro r w Fsmall hForce
  have hW (i : Fin 3) : f (Fsmall i) =
      f z ^ s * (f (z ^ (2 * n i.castSucc) * (v i : A)) * w i.castSucc) :=
    map_signed_inverse_cube_times_small_component f.toRingHom hz (n i.castSucc) s (hMax i) (u i.castSucc) (v i)
  have hW₀ : f (Fsmall 0) = f z ^ s * (f (y 0) * w 0) := by
    have h := hW 0
    change f (Fsmall 0) = f z ^ s * (f (z ^ (2 * n 0) * (v 0 : A)) * w 0) at h
    simpa only [← h₀] using h
  have hW₁ : f (Fsmall 1) = f z ^ s * (f (y 1) * w 1) := by
    have h := hW 1
    change f (Fsmall 1) = f z ^ s * (f (z ^ (2 * n 1) * (v 1 : A)) * w 1) at h
    simpa only [← h₁] using h
  have hW₂ : f (Fsmall 2) = f z ^ s * ((f (y 1) - f (y 0)) * w 2) := by
    have h := hW 2
    change f (Fsmall 2) = f z ^ s * (f (z ^ (2 * n 2) * (v 2 : A)) * w 2) at h
    simpa only [← h₂, map_sub f] using h
  rw [map_sub f (y 1), map_sub D, map_sub D, hForce 1, hForce 0]
  change f _ = f z ^ s *
    ((-f (y 0) * w 0 - 2 * f (y 1) * w 1 + (f (y 0) - f (y 1)) * w 2 - f (y 2) * w 3 + f (ext 1)) -
      (-2 * f (y 0) * w 0 - f (y 1) * w 1 + (f (y 1) - f (y 0)) * w 2 - f (y 2) * w 3 + f (ext 0)))
  rw [map_add f, map_sub f, map_sub f, map_mul f (2 : A) (Fsmall 2), map_ofNat,
    map_mul f (z ^ s) (ext 1 - ext 0), map_pow f z s, map_sub f (ext 1),
    hW₀, hW₁, hW₂]
  ring

end SaariVerification
