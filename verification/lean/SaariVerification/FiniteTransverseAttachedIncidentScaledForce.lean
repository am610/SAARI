import SaariVerification.FiniteTransverseAttachedSmallForce
import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

/-- The two incident minus forces after multiplication by the cube of
the attachment uniformizer power. -/
def attachedTriangleIncidentScaledForce {A : Type*} [CommRing A]
    (z : A) (n : Fin 4 → ℕ) (u : Fin 4 → Aˣ) (v : Fin 3 → Aˣ) (y ext : Fin 3 → A) : Fin 2 → A :=
  let b := 3 * n 3
  let small (i : Fin 3) := z ^ (b - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  let V := (↑(u 3)⁻¹ : A) ^ 3
  ![-2 * small 0 - small 1 + small 2 - y 2 * V + z ^ b * ext 0,
    -small 0 - 2 * small 1 - small 2 - y 2 * V + z ^ b * ext 1]

set_option maxHeartbeats 6500000 in
/-- The exact incident minus equations give the two regularized forces. -/
theorem attached_triangle_incident_scaled_force_map {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) {z : A} (hz : f z ≠ 0)
    (n : Fin 4 → ℕ) (hLe : ∀ i : Fin 3, n i.castSucc ≤ 3 * n 3)
    (u : Fin 4 → Aˣ) (v : Fin 3 → Aˣ) (y ext : Fin 3 → A)
    (hy₀ : y 0 = z ^ (2 * n 0) * (v 0 : A)) (hy₁ : y 1 = z ^ (2 * n 1) * (v 1 : A))
    (hy₂ : y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A)) :
    let r (i : Fin 4) := z ^ n i * (u i : A)
    let w (i : Fin 4) := (f (r i))⁻¹ ^ 3
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y) w i + f (ext i)) →
    ∀ i : Fin 2, f (attachedTriangleIncidentScaledForce z n u v y ext i) =
      f z ^ (3 * n 3) * D (D (f (y i.castSucc))) := by
  intro r w hForce
  let b := 3 * n 3
  let V := (↑(u 3)⁻¹ : A) ^ 3
  let small (i : Fin 3) := z ^ (b - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  have hScale (i : Fin 3) : f (small i) = f z ^ b *
      (f (z ^ (2 * n i.castSucc) * (v i : A)) * w i.castSucc) :=
    map_signed_inverse_cube_times_small_component f.toRingHom hz
      (n i.castSucc) b (hLe i) (u i.castSucc) (v i)
  have hW₀ : f (small 0) = f z ^ b * (f (y 0) * w 0) := by
    have h := hScale 0
    change f (small 0) = f z ^ b * (f (z ^ (2 * n 0) * (v 0 : A)) * w 0) at h
    rwa [← hy₀] at h
  have hW₁ : f (small 1) = f z ^ b * (f (y 1) * w 1) := by
    have h := hScale 1
    change f (small 1) = f z ^ b * (f (z ^ (2 * n 1) * (v 1 : A)) * w 1) at h
    rwa [← hy₁] at h
  have hW₂ : f (small 2) = f z ^ b * ((f (y 1) - f (y 0)) * w 2) := by
    have h := hScale 2
    change f (small 2) = f z ^ b * (f (z ^ (2 * n 2) * (v 2 : A)) * w 2) at h
    rwa [← hy₂, map_sub f] at h
  have hW₃ : f V = f z ^ b * w 3 := by
    simpa only [alternatingPathScaledWeight, Nat.sub_self, mul_zero, pow_zero, one_mul] using
      map_alternating_path_scaled_weight f.toRingHom hz (n 3) (fun _ => n 3) (fun _ => u 3) 0 le_rfl
  intro i
  fin_cases i
  · change f (-2 * small 0 - small 1 + small 2 - y 2 * V + z ^ b * ext 0) =
      f z ^ b * D (D (f (y 0)))
    rw [hForce 0]
    change _ = f z ^ b * (-2 * f (y 0) * w 0 - f (y 1) * w 1 + (f (y 1) - f (y 0)) * w 2 -
      f (y 2) * w 3 + f (ext 0))
    rw [map_add f, map_sub f, map_add f, map_sub f, map_mul f (-2 : A) (small 0),
      map_mul f (y 2) V, map_mul f (z ^ b) (ext 0), map_pow f z b,
      hW₀, hW₁, hW₂, hW₃, map_neg, map_ofNat]
    ring
  · change f (-small 0 - 2 * small 1 - small 2 - y 2 * V + z ^ b * ext 1) =
      f z ^ b * D (D (f (y 1)))
    rw [hForce 1]
    change _ = f z ^ b * (-f (y 0) * w 0 - 2 * f (y 1) * w 1 + (f (y 0) - f (y 1)) * w 2 -
      f (y 2) * w 3 + f (ext 1))
    rw [map_add f, map_sub f, map_sub f, map_sub f, map_neg f (small 0),
      map_mul f (2 : A) (small 1), map_mul f (y 2) V, map_mul f (z ^ b) (ext 1),
      map_pow f z b, hW₀, hW₁, hW₂, hW₃, map_ofNat]
    ring

set_option maxHeartbeats 4200000 in
/-- At the residue, only the attachment contributes to either
regularized incident minus force. -/
theorem attached_triangle_incident_scaled_force_residue {A K : Type*} [CommRing A] [Field K]
    (ρ : A →+* K) {z : A} (hz : ρ z = 0)
    (n : Fin 4 → ℕ) (hLt : ∀ i : Fin 3, n i.castSucc < 3 * n 3)
    (u : Fin 4 → Aˣ) (v : Fin 3 → Aˣ) (y ext : Fin 3 → A) (i : Fin 2) :
    ρ (attachedTriangleIncidentScaledForce z n u v y ext i) =
      -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
  let b := 3 * n 3
  let small (i : Fin 3) := z ^ (b - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  let V := (↑(u 3)⁻¹ : A) ^ 3
  have hSmall (i : Fin 3) : ρ (small i) = 0 := by
    change ρ (z ^ (b - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3) = 0
    have h : b - n i.castSucc ≠ 0 := by have hi := hLt i; dsimp only [b]; omega
    simp only [map_mul, map_pow, hz, zero_pow h, zero_mul]
  have hb : b ≠ 0 := ((Nat.zero_le _).trans_lt (hLt 0)).ne'
  have hExt (j : Fin 3) : ρ (z ^ b * ext j) = 0 := by rw [map_mul, map_pow, hz, zero_pow hb, zero_mul]
  have hV : ρ V = (ρ (u 3 : A))⁻¹ ^ 3 := by
    change ρ ((↑(u 3)⁻¹ : A) ^ 3) = _
    rw [map_pow, map_units_inv]
  fin_cases i
  · change ρ (-2 * small 0 - small 1 + small 2 - y 2 * V + z ^ b * ext 0) = _
    rw [map_add ρ, map_sub ρ, map_add ρ, map_sub ρ, map_mul ρ (-2 : A) (small 0),
      map_mul ρ (y 2) V, hSmall 0, hSmall 1, hSmall 2, hExt 0, hV]
    ring
  · change ρ (-small 0 - 2 * small 1 - small 2 - y 2 * V + z ^ b * ext 1) = _
    rw [map_add ρ, map_sub ρ, map_sub ρ, map_sub ρ, map_neg ρ (small 0),
      map_mul ρ (2 : A) (small 1), map_mul ρ (y 2) V,
      hSmall 0, hSmall 1, hSmall 2, hExt 1, hV]
    ring

noncomputable section

open scoped LaurentSeries PowerSeries

/-- A Laurent chart with dominant attachment has two regularized
incident minus forces with a common leading residue. -/
theorem finite_transverse_attached_incident_minus_scaled_force {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (D : @Derivation k K⸨X⸩ K⸨X⸩ _ _ _ _ _ Algebra.toModule)
    (n : Fin 4 → ℕ) (hLt : ∀ i : Fin 3, n i.castSucc < 3 * n 3)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (y ext : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let R (i : Fin 4) := z ^ n i * (u i : A)
    y 0 = z ^ (2 * n 0) * (v 0 : A) →
    y 1 = z ^ (2 * n 1) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (R j))⁻¹ ^ 3) i + f (ext i)) →
    ∃ F : Fin 2 → A, ∀ i,
      f (F i) = t ^ (3 * n 3) * D (D (f (y i.castSucc))) ∧
      ρ (F i) = -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
  intro A L z f t ρ R hy₀ hy₁ hy₂ hForce
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hz : g z = t := PowerSeries.coe_X
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  let F := attachedTriangleIncidentScaledForce z n u v y ext
  refine ⟨F, fun i => ⟨?_, attached_triangle_incident_scaled_force_residue ρ hzρ n hLt u v y ext i⟩⟩
  simpa only [hz] using attached_triangle_incident_scaled_force_map g D (hz.symm ▸ ht)
    n (fun i => (hLt i).le) u v y ext hy₀ hy₁ hy₂ hForce i

end

end SaariVerification
