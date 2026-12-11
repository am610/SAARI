import SaariVerification.LocalDerivation
import SaariVerification.TangentResidueDerivation

/-!
A primitive derivation at a place with ground-field residue is
transverse. At a transverse place with nonnegative regularizing
exponent, repeated differentiation preserves poles.
-/
namespace SaariVerification

/-- A primitive regular derivation cannot be tangent when the
    residue field is supplied by the ground field. -/
theorem primitive_derivation_uniformizer_isUnit_of_residue_surjective {k A : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hz : Irreducible z)
    (hPrimitive : ∃ a, IsUnit (D a))
    (hResidue : Function.Surjective (algebraMap k (IsLocalRing.ResidueField A))) :
    IsUnit (D z) := by
  by_contra h
  have hMax : D z ∈ IsLocalRing.maximalIdeal A := h
  rw [hz.maximalIdeal_eq, Ideal.mem_span_singleton] at hMax
  obtain ⟨d, hd, _⟩ := exists_nonzero_residue_derivation D hz hMax hPrimitive
  apply hd
  ext t
  obtain ⟨c, rfl⟩ := hResidue t
  rw [d.map_algebraMap, Derivation.zero_apply]

set_option maxHeartbeats 2600000 in
/-- For a transverse regularizing derivation, a pole remains a pole
    under any number of physical-time derivatives. -/
theorem transverse_iterate_derivation_preserves_pole {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (Dtime : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, (algebraMap A F z) ^ m * Dtime (algebraMap A F a) ∈ (algebraMap A F).range)
    (c : A) (hc : IsUnit c)
    (hTransverse : (algebraMap A F z) ^ m * Dtime (algebraMap A F z) = algebraMap A F c)
    {a : F} (ha : a ∉ (algebraMap A F).range) (r : ℕ) :
    ((Dtime : F → F)^[r]) a ∉ (algebraMap A F).range := by
  let f := algebraMap A F
  let Z := f z
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hZ : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸
    Ideal.subset_span (Set.mem_singleton _)
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hFactor (a : A) (ha : a ≠ 0) : ∃ (n : ℕ) (u : Aˣ), a = z ^ n * (u : A) := by
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hz
    obtain ⟨u, hu⟩ := hn.symm
    exact ⟨n, u, hu.symm⟩
  have hRep (a : F) (ha : a ≠ 0) :
      ∃ (n : ℤ) (u : Aˣ), a = Z ^ n * f (u : A) := by
    obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (A := A) a
    have hq₀ := nonZeroDivisors.ne_zero hq
    have hp₀ : p ≠ 0 := by
      intro hp
      apply ha
      rw [hp, map_zero, zero_div] at he
      exact he.symm
    obtain ⟨i, u, hi⟩ := hFactor p hp₀
    obtain ⟨j, v, hj⟩ := hFactor q hq₀
    refine ⟨(i : ℤ) - j, u * v⁻¹, ?_⟩
    rw [← he, hi, hj, zpow_sub₀ hZ, zpow_natCast, zpow_natCast]
    simp only [Z, map_mul, map_pow, Units.val_mul, map_units_inv]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have hNeg (n : ℤ) (hn : n < 0) (u : Aˣ) : Z ^ n * f (u : A) ∉ f.range := by
    rintro ⟨b, hb⟩
    change f b = Z ^ n * f (u : A) at hb
    have hp : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have he : z ^ (-n).toNat * b = (u : A) := by
      apply hf
      rw [map_mul, map_pow, ← zpow_natCast, hp, hb, ← mul_assoc, ← zpow_add₀ hZ,
        neg_add_cancel, zpow_zero, one_mul]
    have h := congrArg ρ he
    rw [map_mul, map_pow, hzρ, zero_pow (by omega : (-n).toNat ≠ 0), zero_mul] at h
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit) h.symm
  have hRegularExponent (n : ℤ) (hn : 0 ≤ n) (u : Aˣ) : Z ^ n * f (u : A) ∈ f.range := by
    refine ⟨z ^ n.toNat * (u : A), ?_⟩
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hn]
  let Δ : Derivation k F F := Z ^ m • Dtime
  have hScale (x : F) : Δ x = Z ^ m * Dtime x := rfl
  have hReg (a : A) : ∃ b : A, Δ (f a) = f b := by
    obtain ⟨b, hb⟩ := hRegular a
    exact ⟨b, hb.symm⟩
  have hD : Δ (f z) = f c := hTransverse
  have hStep (a : F) (ha : a ∉ f.range) : Dtime a ∉ f.range := by
    have ha₀ : a ≠ 0 := fun he => ha (he ▸ f.range.zero_mem)
    obtain ⟨n, u, rfl⟩ := hRep a ha₀
    have hn : n < 0 := lt_of_not_ge fun hn => ha (hRegularExponent n hn u)
    obtain ⟨v, hv⟩ :=
      transverse_derivation_uniformizer_term Δ hReg hZ hzM hc hD u (ne_of_lt hn)
    change Δ (Z ^ n * f (u : A)) = Z ^ (n - 1) * f (v : A) at hv
    have he : Dtime (Z ^ n * f (u : A)) = Z ^ (n - 1 - m) * f (v : A) := by
      apply mul_left_cancel₀ (pow_ne_zero m hZ)
      rw [← hScale, hv, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hZ]
      congr 2
      omega
    rw [he]
    exact hNeg _ (by omega) v
  induction r with
  | zero => exact ha
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hStep _ ih

end SaariVerification
