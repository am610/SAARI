import SaariVerification.DifferentialUniformizerExpansion
import SaariVerification.RationalLogLaurentDerivation

/-!
Expansion in a uniformizer preserves and reflects regularity at
the chosen place.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

/-- The Laurent expansion of a power series has nonnegative order. -/
theorem laurent_order_nonnegative_of_powerSeries {K : Type*} [CommRing K]
    (f : K⟦X⟧) : 0 ≤ (f : K⸨X⸩).order := by
  let g : K⸨X⸩ := f
  by_cases hg : g = 0
  · change 0 ≤ g.order
    rw [hg, HahnSeries.order_zero]
  by_contra! hneg
  apply HahnSeries.coeff_order_ne_zero hg
  change (HahnSeries.ofPowerSeries ℤ K f).coeff g.order = 0
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
  rintro ⟨i, hi⟩
  exact (not_le_of_gt hneg) (hi ▸ Int.natCast_nonneg i)

/-- A power series with unit constant coefficient has Laurent order zero. -/
theorem laurent_order_of_powerSeries_unit {K : Type*} [CommRing K] [Nontrivial K]
    (u : K⟦X⟧ˣ) : (((u : K⟦X⟧) : K⸨X⸩)).order = 0 := by
  have hCoeff : (((u : K⟦X⟧) : K⸨X⸩)).coeff 0 ≠ 0 := by
    change (((u : K⟦X⟧) : K⸨X⸩)).coeff (0 : ℕ) ≠ 0
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (u.map (PowerSeries.constantCoeff K).toMonoidHom).ne_zero
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hCoeff)
    (laurent_order_nonnegative_of_powerSeries (u : K⟦X⟧))

universe u

set_option maxHeartbeats 2100000 in
/-- A uniformizer expansion is regular exactly on the original
discrete valuation ring. -/
theorem uniformizer_expansion_regular_iff {k A F K : Type u}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra k K] {z : A} (hz : Irreducible z)
    (p : A →ₐ[k] K⟦X⟧) (g : F →ₐ[k] K⸨X⸩)
    (hp : p z = PowerSeries.X) (hg : ∀ a, g (algebraMap A F a) = (p a : K⸨X⸩))
    (a : F) : 0 ≤ (g a).order ↔ a ∈ (algebraMap A F).range := by
  let f := algebraMap A F
  have hZ : g (f z) = (HahnSeries.single 1 1 : K⸨X⸩) := by rw [hg z, hp, PowerSeries.coe_X]
  have hOrd (b : A) (n : ℕ) (u : Aˣ) (hb : b = u * z ^ n) : (g (f b)).order = n := by
    have hUnit : (g (f (u : A))).order = 0 := by
      rw [hg]
      exact laurent_order_of_powerSeries_unit (u.map p.toMonoidHom)
    have h₁ : g (f (u : A)) ≠ 0 := ((u.map f.toMonoidHom).map g.toMonoidHom).ne_zero
    have h₂ : g (f z) ≠ 0 := by rw [hZ]; exact HahnSeries.single_ne_zero one_ne_zero
    rw [hb, map_mul, map_mul, map_pow, map_pow, HahnSeries.order_mul h₁ (pow_ne_zero n h₂),
      hUnit, zero_add, HahnSeries.order_pow (g (f z)) n, hZ, HahnSeries.order_single one_ne_zero, nsmul_one]
  constructor
  · intro ha
    by_cases ha₀ : a = 0
    · exact ha₀.symm ▸ f.range.zero_mem
    obtain ⟨b, c, hc, hFrac⟩ := IsFractionRing.div_surjective (A := A) a
    have hc₀ := nonZeroDivisors.ne_zero hc
    have hb : b ≠ 0 := by
      intro h
      apply ha₀
      rw [← hFrac, h, map_zero, zero_div]
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hz
    obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc₀ hz
    have hcF : f c ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hc₀
    have hEq : f b = (f c) * a := by rw [← hFrac, mul_comm, div_mul_cancel₀ _ hcF]
    have he := congrArg (fun x => (g x).order) hEq
    change (g (f b)).order = (g (f c * a)).order at he
    rw [map_mul, HahnSeries.order_mul ((map_ne_zero_iff g g.injective).mpr hcF)
      ((map_ne_zero_iff g g.injective).mpr ha₀), hOrd b n u hu, hOrd c m v hv] at he
    have hmn : m ≤ n := by omega
    let w : A := (↑(u * v⁻¹) : A) * z ^ (n - m)
    have hcw : c * w = b := by
      rw [hu, hv]
      change ((v : A) * z ^ m) * ((u : A) * ↑v⁻¹ * z ^ (n - m)) = _
      calc
        _ = ((v : A) * ↑v⁻¹) * ((u : A) * z ^ (m + (n - m))) := by rw [pow_add]; ring
        _ = (u : A) * z ^ n := by rw [Units.mul_inv, one_mul, Nat.add_sub_of_le hmn]
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ hcF
    rw [← map_mul f, hcw, hEq]
  · rintro ⟨b, rfl⟩
    rw [hg]
    exact laurent_order_nonnegative_of_powerSeries (p b)

end SaariVerification
