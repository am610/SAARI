import SaariVerification.LocalDerivation

/-!
At a transverse rational point, the constants in the fraction field are
exactly the ground field. A nonzero-order term has nonzero derivative,
and a regular constant can be reduced to the positive-order case by
subtracting its residue.
-/
namespace SaariVerification

variable {k A K : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [Field K] [Algebra k A] [Algebra k K] [Algebra A K]
  [IsScalarTower k A K] [IsFractionRing A K]

private theorem nonzero_fraction_eq_uniformizer_power_mul_unit {z : A} (hz : Irreducible z)
    {x : K} (hx : x ≠ 0) :
    ∃ (m : ℤ) (u : Aˣ), x = (algebraMap A K z) ^ m * algebraMap A K (u : A) := by
  let f := algebraMap A K
  have hInjective := IsFractionRing.injective A K
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hInjective).mpr hz.ne_zero
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) x
  have ha : a ≠ 0 := by
    intro he
    exact hx (by simpa only [he, map_zero, zero_div] using hab.symm)
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hz
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hz
  obtain ⟨u, hu⟩ := hr.symm
  obtain ⟨v, hv⟩ := hs.symm
  have hUnit : f (↑(u / v) : A) = f (u : A) / f (v : A) := by
    apply (eq_div_iff (v.isUnit.map f).ne_zero).mpr
    rw [← map_mul]
    exact congrArg (fun e : Aˣ => f (e : A)) (div_mul_cancel u v)
  refine ⟨(r : ℤ) - s, u / v, ?_⟩
  rw [← hab, ← hu, ← hv, map_mul, map_mul, map_pow, map_pow, hUnit,
    zpow_sub₀ hz₀, zpow_natCast, zpow_natCast, div_mul_div_comm]

/-- A rational point with a transverse regular derivation identifies the
    constants in the function field with the ground field. -/
theorem transverse_derivation_constants (D : Derivation k K K) (ev : A →ₐ[k] k)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    {z : A} (hz : Irreducible z) (hD : D (algebraMap A K z) = 1)
    {x : K} (hx : D x = 0) : x ∈ (algebraMap k K).range := by
  let f := algebraMap A K
  have hInjective := IsFractionRing.injective A K
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hInjective).mpr hz.ne_zero
  have hzMax : z ∈ IsLocalRing.maximalIdeal A := hz.not_isUnit
  have hD' : D (f z) = f 1 := by rw [map_one]; exact hD
  have hUnit (y : K) (hy : y ≠ 0) (hDy : D y = 0) :
      ∃ u : Aˣ, f (u : A) = y := by
    obtain ⟨m, u, hu⟩ := nonzero_fraction_eq_uniformizer_power_mul_unit hz hy
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨v, hv⟩ := transverse_derivation_uniformizer_term D hRegular hz₀ hzMax
        isUnit_one hD' u hm
      rw [← hu, hDy] at hv
      exact (mul_ne_zero (zpow_ne_zero _ hz₀) (v.isUnit.map f).ne_zero) hv.symm
    exact ⟨u, by simpa only [hm, zpow_zero, one_mul] using hu.symm⟩
  by_cases hX : x = 0
  · exact ⟨0, by rw [map_zero, hX]⟩
  obtain ⟨u, hu⟩ := hUnit x hX hx
  let a := (u : A)
  let c := ev a
  let b := a - algebraMap k A c
  have hb : f b = x - algebraMap k K c := by
    rw [show b = a - algebraMap k A c from rfl, map_sub, ← IsScalarTower.algebraMap_apply,
      show f a = x from hu]
  have hD_b : D (f b) = 0 := by rw [hb, map_sub, hx, D.map_algebraMap, sub_zero]
  have hb₀ : f b = 0 := by
    by_contra hb₀
    obtain ⟨v, hv⟩ := hUnit (f b) hb₀ hD_b
    have hvb := hInjective hv
    have hEval : ev b = 0 := by
      change ev (a - algebraMap k A c) = 0
      rw [map_sub, ev.commutes]
      exact sub_self c
    exact (v.isUnit.map ev).ne_zero (hvb.symm ▸ hEval)
  exact ⟨c, (sub_eq_zero.mp (hb ▸ hb₀)).symm⟩

omit [IsScalarTower k A K] in
/-- If the first `N` jets of a regular function vanish at a transverse
    point, the function is divisible by the `N`th power of the uniformizer. -/
theorem transverse_derivation_jet_dvd (D : Derivation k K K) (ev : A →ₐ[k] k)
    (hRegular : ∀ a : A, ∃ b : A, D (algebraMap A K a) = algebraMap A K b)
    {z : A} (hz : Irreducible z) (hD : D (algebraMap A K z) = 1)
    (a : A) (N : ℕ)
    (hJets : ∀ j < N, ∃ b : A, (D : K → K)^[j] (algebraMap A K a) = algebraMap A K b ∧
      ev b = 0) :
    z ^ N ∣ a := by
  let f := algebraMap A K
  have hInj := IsFractionRing.injective A K
  have hz₀ : f z ≠ 0 := (map_ne_zero_iff f hInj).mpr hz.ne_zero
  have hzMax : z ∈ IsLocalRing.maximalIdeal A := hz.not_isUnit
  have hD' : D (f z) = f 1 := by rw [map_one]; exact hD
  have hIter (n : ℕ) (u : Aˣ) :
      ∃ v : Aˣ, (D : K → K)^[n] (f z ^ n * f (u : A)) = f (v : A) := by
    induction n generalizing u with
    | zero => exact ⟨u, by simp⟩
    | succ n ih =>
      have hInt : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      obtain ⟨v, hv⟩ := transverse_derivation_uniformizer_term D hRegular hz₀ hzMax
        isUnit_one hD' u hInt
      have hIndex : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hIndex, zpow_natCast, zpow_natCast] at hv
      rw [Function.iterate_succ_apply, hv]
      exact ih v
  by_cases ha : a = 0
  · exact ha.symm ▸ dvd_zero _
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hz
  obtain ⟨u, hu⟩ := hn.symm
  have hLe : N ≤ n := by
    by_contra! hLt
    obtain ⟨b, hb, hbEv⟩ := hJets n hLt
    obtain ⟨v, hv⟩ := hIter n u
    rw [← map_pow, ← map_mul, hu] at hv
    have hEqual : b = (v : A) := hInj (hb.symm.trans hv)
    exact (v.isUnit.map ev).ne_zero (hEqual ▸ hbEv)
  refine ⟨z ^ (n - N) * (u : A), ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hLe, hu]

end SaariVerification
