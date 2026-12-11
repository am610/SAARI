import SaariVerification.AlgebraicResidueTransverse
import SaariVerification.TransverseLinearDynamics

/-!
Orders of units in a discrete valuation field, and the consequence
of regular logarithmic derivatives at a transverse place.
-/
namespace SaariVerification

/-- A signed power of a nonzero element in the maximal ideal times a unit
    represents a local unit only at exponent zero. -/
theorem local_zpow_order_zero_of_unit_equality {A F : Type*}
    [CommRing A] [IsLocalRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (hzM : z ∈ IsLocalRing.maximalIdeal A) (u v : Aˣ) {n : ℤ}
    (he : f z ^ n * f (u : A) = f (v : A)) : n = 0 := by
  have huF : f (u : A) ≠ 0 := (u.map f.toMonoidHom).ne_zero
  have hIn : f z ^ n ∈ f.range := by
    refine ⟨(v : A) * (↑u⁻¹ : A), ?_⟩
    rw [map_mul, map_units_inv, ← he, mul_assoc, mul_inv_cancel₀ huF, mul_one]
  have hn := local_zpow_nonneg_of_mem_range f hf hz hzM hIn
  by_contra h
  have hNat : n.toNat ≠ 0 := by omega
  have hEq : z ^ n.toNat * (u : A) = (v : A) := by
    apply hf
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hn, he]
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hRes := congrArg ρ hEq
  rw [map_mul, map_pow, hzρ, zero_pow hNat, zero_mul] at hRes
  exact ((IsLocalRing.residue_ne_zero_iff_isUnit (v : A)).mpr v.isUnit) hRes.symm

/-- Every nonzero element of a discrete valuation fraction field is a
    signed uniformizer power times a unit of the local ring. -/
theorem discrete_valuation_fraction_unit_power {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    [Algebra A F] [IsFractionRing A F] {z : A} (hz : Irreducible z) {a : F} (ha : a ≠ 0) :
    ∃ n : ℤ, ∃ u : Aˣ, a = algebraMap A F z ^ n * algebraMap A F (u : A) := by
  let f := algebraMap A F
  have hzF : f z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (A := A) a
  have hp₀ : p ≠ 0 := by
    intro hp
    apply ha
    rw [hp, map_zero, zero_div] at he
    exact he.symm
  obtain ⟨i, u, hp⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp₀ hz
  obtain ⟨j, v, hq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hq) hz
  refine ⟨(i : ℤ) - j, u * v⁻¹, ?_⟩
  rw [← he, hp, hq, zpow_sub₀ hzF, zpow_natCast, zpow_natCast]
  simp only [map_mul, map_pow, Units.val_mul, map_units_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- An element of the fraction field whose square is a local unit is
    itself a local unit. -/
theorem discrete_valuation_unit_of_square_unit {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    [Algebra A F] [IsFractionRing A F] {z : A} (hz : Irreducible z)
    (a : F) (v : Aˣ) (hSquare : a ^ 2 = algebraMap A F (v : A)) :
    ∃ u : Aˣ, a = algebraMap A F (u : A) := by
  let f := algebraMap A F
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hv : f (v : A) ≠ 0 := (v.map f.toMonoidHom).ne_zero
  have ha : a ≠ 0 := by intro he; rw [he, zero_pow (by decide : 2 ≠ 0)] at hSquare; exact hv hSquare.symm
  obtain ⟨n, u, hu⟩ := discrete_valuation_fraction_unit_power hz ha
  have he : f z ^ (n + n) * f (↑(u ^ 2) : A) = f (v : A) := by
    rw [← hSquare, hu, zpow_add₀ hzF, Units.val_pow_eq_pow_val, map_pow, pow_two, pow_two]
    ring
  have hn := local_zpow_order_zero_of_unit_equality f hf hz.ne_zero hzM (u ^ 2) v he
  have h₀ : n = 0 := by omega
  exact ⟨u, by simpa only [h₀, zpow_zero, one_mul] using hu⟩

/-- A nonunit parameter whose physical derivative is a unit has order
    one plus the transverse scaling exponent. -/
theorem transverse_parameter_unit_determines_order {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F]
    (hf : Function.Injective (algebraMap A F)) (D : Derivation k F F)
    {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    (t : A) (ht : ¬IsUnit t) (v : Aˣ) (hDt : D (algebraMap A F t) = algebraMap A F (v : A)) :
    ∃ u : Aˣ, t = z ^ (m + 1) * (u : A) := by
  let f := algebraMap A F
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have ht₀ : t ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hDt
    exact (v.map f.toMonoidHom).ne_zero hDt.symm
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀ hz
  have hn : n ≠ 0 := by
    intro he
    apply ht
    rw [hu, he, pow_zero, mul_one]
    exact u.isUnit
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hMap : f t = f z ^ (n : ℤ) * f (u : A) := by
    rw [hu, map_mul, map_pow, zpow_natCast, mul_comm]
  obtain ⟨w, hw⟩ := scaled_transverse_derivation_uniformizer_term D hzF hzM m hRegular hc hTransverse u hn'
  have hOrder : f z ^ ((n : ℤ) - (m + 1 : ℕ)) * f (w : A) = f (v : A) := by
    rw [← hw, ← hMap]
    exact hDt
  have hExp := local_zpow_order_zero_of_unit_equality f hf hz.ne_zero hzM w v hOrder
  have he : n = m + 1 := by omega
  exact ⟨u, by simpa only [he, mul_comm] using hu⟩

set_option maxHeartbeats 2300000 in
/-- A nonzero function with regular logarithmic derivative at a
    transverse place is a unit in the local ring. -/
theorem transverse_unit_of_regular_log_derivative {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a : A, algebraMap A F z ^ m * D (algebraMap A F a) ∈ (algebraMap A F).range)
    {c : A} (hc : IsUnit c) (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F c)
    {a : F} (ha : a ≠ 0) (hLog : D a / a ∈ (algebraMap A F).range) :
    ∃ u : Aˣ, a = algebraMap A F (u : A) := by
  let f := algebraMap A F
  let Z := f z
  have hf : Function.Injective f := IsFractionRing.injective A F
  have hzF : Z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨n, u, hu⟩ := discrete_valuation_fraction_unit_power hz ha
  by_cases hn : n = 0
  · exact ⟨u, by simpa only [hn, zpow_zero, one_mul] using hu⟩
  obtain ⟨v, hv⟩ := scaled_transverse_derivation_uniformizer_term D hzF hzM m hRegular hc hTransverse u hn
  let w := v * u⁻¹
  have hEq : D a / a = Z ^ (-((m + 1 : ℕ) : ℤ)) * f (w : A) := by
    rw [hu, hv, div_eq_mul_inv, mul_inv_rev, ← zpow_neg Z n]
    simp only [w, Units.val_mul, map_mul, map_units_inv]
    calc
      _ = (Z ^ (n - (m + 1 : ℕ)) * Z ^ (-n)) * (f (v : A) * (f (u : A))⁻¹) := by ring
      _ = _ := by rw [← zpow_add₀ hzF]; congr 2; omega
  have hLog' : D a / a ∈ f.range := hLog
  rw [hEq] at hLog'
  have hm := f.range.mul_mem hLog' (show f (↑w⁻¹ : A) ∈ f.range from ⟨_, rfl⟩)
  have hwF : f (w : A) ≠ 0 := (w.map f.toMonoidHom).ne_zero
  rw [map_units_inv, mul_assoc, mul_inv_cancel₀ hwF, mul_one] at hm
  have he := local_zpow_nonneg_of_mem_range f hf hz.ne_zero hzM hm
  omega

end SaariVerification
