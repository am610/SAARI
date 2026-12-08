import SaariVerification.FiniteAlternatingPathCritical

/-!
For equal length orders the first end acceleration already detects a
pole of physical time on the valuation ring.
-/

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 2100000 in
/-- A nonzero large end separation forces a pole in physical time
when the three alternating-path lengths vanish with the same order. -/
theorem finite_alternating_path_equal_order_physical_time_not_regular {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (Dtime : Derivation k F F)
    {z : A} (hz : Irreducible z) (s : ℕ) (hs : 0 < s)
    (Y : Fin 4 → A) (u e : Fin 3 → Aˣ) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (h13 : W 1 3 = (f (e 2 : A))⁻¹) :
    let r (i : Fin 3) := z ^ s * (u i : A)
    W 0 1 = (f (r 0))⁻¹ → W 1 2 = (f (r 1))⁻¹ → W 2 3 = (f (r 2))⁻¹ →
    (∀ i, Dtime (Dtime (f (Y i))) = ∑ j, (f (Y j) - f (Y i)) * W i j ^ 3) →
    let y := alternatingPathDifferences Y
    let ρ := IsLocalRing.residue A
    ρ (Y 1) = ρ (Y 2) → ρ (y 0) ≠ 0 →
    (∀ a, Dtime (f a) ∈ f.toRingHom.range) → False := by
  intro r h01 h12 h23 hForce y ρ hY hp hRegular
  letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr
    (hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨_, hRelative⟩ :=
    alternating_path_exact_accelerations f Dtime Y r e W hSym h01 h12 h23 h02 h03 h13 hForce
  let ext := alternatingPathDifferences
    (alternatingPathExteriorForce Y (fun j => (↑(e j)⁻¹ : A) ^ 3))
  let n : Fin 3 → ℕ := fun _ => s
  let v := alternatingPathScaledWeight z s n u
  let a := alternatingPathRelativeForce y v 0 + z ^ (3 * s) * ext 0
  have hAccel : f a = f z ^ (3 * s) * Dtime (Dtime (f (y 0))) :=
    alternating_path_scaled_relative_accelerations f Dtime hzF s n u (fun _ => le_rfl) y ext hRelative 0
  obtain ⟨b, hb⟩ := hRegular (y 0)
  change f b = Dtime (f (y 0)) at hb
  obtain ⟨c, hc⟩ := hRegular b
  change f c = Dtime (f b) at hc
  rw [← hb, ← hc, ← map_pow, ← map_mul] at hAccel
  have ha := hf hAccel
  have hzero : ρ a = 0 := by
    rw [ha, map_mul, map_pow, hzρ, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hy : ρ (y 1) = 0 := by change ρ (Y 2 - Y 1) = 0; rw [map_sub, hY, sub_self]
  have hv : v 0 = (↑(u 0)⁻¹ : A) ^ 3 := by
    simp [v, alternatingPathScaledWeight, n]
  have hβ : ρ (↑(u 0)⁻¹ : A) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u 0)⁻¹.isUnit
  have hNonzero : ρ a ≠ 0 := by
    change ρ (-2 * y 0 * v 0 - y 1 * v 1 + z ^ (3 * s) * ext 0) ≠ 0
    simp only [hv, map_add, map_sub, map_mul, map_pow, hzρ, zero_pow (by omega : 3 * s ≠ 0),
      zero_mul, add_zero, hy, sub_zero, map_neg, map_ofNat]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num)) hp) (pow_ne_zero _ hβ)
  exact hNonzero hzero

end SaariVerification
