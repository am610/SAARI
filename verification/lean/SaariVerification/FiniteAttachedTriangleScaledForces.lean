import SaariVerification.FiniteAttachedTriangleDynamics
import SaariVerification.FiniteAlternatingPathForces

namespace SaariVerification

/-- The inverse cube of a signed length after clearing the common pole. -/
def attachedTriangleScaledWeight {A : Type*} [CommRing A]
    (z : A) (s : ℕ) (n : Fin 4 → ℕ) (u : Fin 4 → Aˣ) (i : Fin 4) : A :=
  z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3

/-- Only maximal length orders contribute to the leading inverse cubes. -/
theorem residue_attached_triangle_scaled_weight {A : Type*} [CommRing A] [IsLocalRing A]
    {z : A} (hzR : IsLocalRing.residue A z = 0)
    (s : ℕ) (n : Fin 4 → ℕ) (u : Fin 4 → Aˣ) (i : Fin 4) (hi : n i ≤ s) :
    let ρ := IsLocalRing.residue A
    ρ (attachedTriangleScaledWeight z s n u i) =
      if n i = s then (ρ (u i : A))⁻¹ ^ 3 else 0 := by
  intro ρ
  by_cases h : n i = s
  · simp only [attachedTriangleScaledWeight, h, Nat.sub_self, mul_zero, pow_zero, one_mul,
      map_pow, map_units_inv, if_pos]
  · have hPos : 3 * (s - n i) ≠ 0 := by omega
    rw [attachedTriangleScaledWeight, map_mul, map_pow, hzR, zero_pow hPos, zero_mul, if_neg h]

private theorem map_attached_triangle_scaled_weight {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (n : Fin 4 → ℕ) (u : Fin 4 → Aˣ) (i : Fin 4) (hi : n i ≤ s) :
    f (attachedTriangleScaledWeight z s n u i) =
      f z ^ (3 * s) * (f (z ^ n i * (u i : A)))⁻¹ ^ 3 :=
  map_alternating_path_scaled_weight f hz s (fun _ => n i) (fun _ => u i) 0 hi

set_option maxHeartbeats 3900000 in
/-- Clearing the largest pole of the four lengths gives regular relative
forces, for both equal and unequal length orders. -/
theorem attached_triangle_scaled_accelerations {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (Dtime : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (s : ℕ) (n : Fin 4 → ℕ) (hMax : ∀ i, n i ≤ s) (u : Fin 4 → Aˣ) (x ext : Fin 3 → A)
    (hForce : ∀ i, Dtime (Dtime (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (z ^ n j * (u j : A)))⁻¹ ^ 3) i + f (ext i)) :
    let w := attachedTriangleScaledWeight z s n u
    ∀ i, f (attachedTriangleRelativeForce x w i + z ^ (3 * s) * ext i) =
      f z ^ (3 * s) * Dtime (Dtime (f (x i))) := by
  intro w i
  let v (i : Fin 4) := (f (z ^ n i * (u i : A)))⁻¹ ^ 3
  have hWeight (j : Fin 4) : f (w j) = f z ^ (3 * s) * v j :=
    map_attached_triangle_scaled_weight f.toRingHom hz s n u j (hMax j)
  rw [hForce i]
  fin_cases i
  · change f (-2 * x 0 * w 0 - x 1 * w 1 + (x 1 - x 0) * w 2 - x 2 * w 3 +
      z ^ (3 * s) * ext 0) =
      f z ^ (3 * s) * (-2 * f (x 0) * v 0 - f (x 1) * v 1 + (f (x 1) - f (x 0)) * v 2 -
        f (x 2) * v 3 + f (ext 0))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring
  · change f (-x 0 * w 0 - 2 * x 1 * w 1 + (x 0 - x 1) * w 2 - x 2 * w 3 +
      z ^ (3 * s) * ext 1) =
      f z ^ (3 * s) * (-f (x 0) * v 0 - 2 * f (x 1) * v 1 + (f (x 0) - f (x 1)) * v 2 -
        f (x 2) * v 3 + f (ext 1))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring
  · change f (-x 0 * w 0 - x 1 * w 1 - 2 * x 2 * w 3 + z ^ (3 * s) * ext 2) =
      f z ^ (3 * s) * (-f (x 0) * v 0 - f (x 1) * v 1 - 2 * f (x 2) * v 3 + f (ext 2))
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hWeight]
    ring

end SaariVerification
