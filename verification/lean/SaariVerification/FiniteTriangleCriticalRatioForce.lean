import SaariVerification.FiniteTriangleForce
import SaariVerification.TransverseLinearDynamics

/-!
At a zero signed length ratio, the force on the small circular
coordinate has a higher pole than its second derivative can have.
-/
namespace SaariVerification

set_option maxHeartbeats 2800000 in
/-- The normalized small circular column cannot obey the divided Newtonian
    equations if the time derivative drops order by twice the order of
    the vanishing signed length. -/
theorem critical_triangle_small_column_force_false {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m e : ℕ)
    (hDrop : m + 1 = 2 * e)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (β y : Fin 3 → F) (u₀ u₁ u₂ b s : Aˣ)
    (hβ₀ : β 0 = algebraMap A F (u₀ : A))
    (hβ₁ : β 1 = algebraMap A F z ^ e * algebraMap A F (u₁ : A))
    (hβ₂ : β 2 = algebraMap A F z ^ e * algebraMap A F (u₂ : A))
    (hb : y 1 - y 0 = algebraMap A F (b : A))
    (hs : y 2 - y 0 = algebraMap A F z ^ (2 * e) * algebraMap A F (s : A))
    (hForce : ∀ i, D (D (y i)) = triangleNewtonForce β y i) : False := by
  let f := algebraMap A F
  let Z := f z
  let ρ := IsLocalRing.residue A
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hzF : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hn : ((2 * e : ℕ) : ℤ) ≠ 0 := by omega
  obtain ⟨v, hv⟩ := scaled_transverse_derivation_uniformizer_term D hzF hzM m hRegular hc hTransverse s hn
  have hFirst : D (y 2 - y 0) = f (v : A) := by
    rw [hs, ← zpow_natCast, hv, hDrop, sub_self, zpow_zero, one_mul]
  obtain ⟨a, ha⟩ := hRegular (v : A)
  have ha' : f a = Z ^ m * D (f (v : A)) := ha
  have hAccel : f (z ^ (3 * e - m) * a) = Z ^ (3 * e) * D (D (y 2 - y 0)) := by
    rw [hFirst, map_mul, map_pow, ha', ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : m ≤ 3 * e)]
  have hRelative : D (D (y 2 - y 0)) = (y 1 - y 2) / β 1 ^ 3 -
      (2 * (y 2 - y 0)) / β 2 ^ 3 - (y 1 - y 0) / β 0 ^ 3 := by
    rw [map_sub D, map_sub D, hForce 2, hForce 0, triangleNewtonForce_two, triangleNewtonForce_zero]
    simp only [div_eq_mul_inv]
    ring
  have hScale (p : F) (u : Aˣ) : Z ^ (3 * e) * (p / (Z ^ e * f (u : A)) ^ 3) = p / f (u : A) ^ 3 := by
    have hu : f (u : A) ≠ 0 := (u.map f.toMonoidHom).ne_zero
    rw [mul_pow, ← pow_mul, Nat.mul_comm e 3]
    field_simp [hzF, hu]
    ring
  let ys := z ^ (2 * e) * (s : A)
  let force := ((b : A) - ys) * (↑(u₁ ^ 3)⁻¹ : A) - (2 * ys) * (↑(u₂ ^ 3)⁻¹ : A) -
    z ^ (3 * e) * ((b : A) * (↑(u₀ ^ 3)⁻¹ : A))
  have hys : f ys = y 2 - y 0 := by simpa only [ys, map_mul, map_pow] using hs.symm
  have hEdge : y 1 - y 2 = f ((b : A) - ys) := by
    rw [map_sub, ← hb, hys]
    ring
  have hForceScale : f force = Z ^ (3 * e) * D (D (y 2 - y 0)) := by
    rw [hRelative, hβ₀, hβ₁, hβ₂, mul_sub, mul_sub, hScale, hScale, hEdge, hb, ← hys]
    simp only [force, map_sub, map_mul, map_pow, map_ofNat, map_units_inv, Units.val_pow_eq_pow_val,
      div_eq_mul_inv, Z, f]
  have hEq : force = z ^ (3 * e - m) * a := hf (hForceScale.trans hAccel.symm)
  have he₂ : 2 * e ≠ 0 := by omega
  have he₃ : 3 * e ≠ 0 := by omega
  have heₘ : 3 * e - m ≠ 0 := by omega
  have hRes := congrArg ρ hEq
  simp only [force, ys, map_sub, map_mul, map_pow, hzρ, zero_pow he₂, zero_pow he₃, zero_pow heₘ,
    zero_mul, mul_zero, sub_zero] at hRes
  exact (mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit (b : A)).mpr b.isUnit)
    ((IsLocalRing.residue_ne_zero_iff_isUnit (↑(u₁ ^ 3)⁻¹ : A)).mpr ((u₁ ^ 3)⁻¹).isUnit)) hRes

end SaariVerification
