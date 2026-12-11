import SaariVerification.LogLaurentDerivation

/-!
Coefficient embeddings preserve the valuation of ordinary Laurent
series and commute with compatible Euler derivations.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

/-- Apply a ring homomorphism to all coefficients of a Laurent series. -/
def laurentSeriesMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

theorem laurentSeriesMap_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R⸨X⸩) (n : ℤ) : (laurentSeriesMap f x).coeff n = f (x.coeff n) := rfl

theorem laurentSeriesMap_single {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℤ) (a : R) :
    laurentSeriesMap f (HahnSeries.single n a) = HahnSeries.single n (f a) :=
  HahnSeries.map_single f.toZeroHom

/-- Coefficient embeddings induce an algebra homomorphism on Laurent series. -/
def laurentSeriesMapAlgHom {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) : R⸨X⸩ →ₐ[k] S⸨X⸩ :=
  { laurentSeriesMap f.toRingHom with
    commutes' := fun a => by
      change laurentSeriesMap f.toRingHom (algebraMap k R⸨X⸩ a) = algebraMap k S⸨X⸩ a
      simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, laurentSeriesMap_single]
      rw [show f.toRingHom (algebraMap k R a) = algebraMap k S a from f.commutes a] }

theorem laurentSeriesMap_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (laurentSeriesMap f) := by
  intro x y h
  apply HahnSeries.ext
  funext n
  exact hf (congrArg (fun g : S⸨X⸩ => g.coeff n) h)

/-- Extending the coefficient ring by an injection preserves Laurent order. -/
theorem order_laurentSeriesMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (x : R⸨X⸩) : (laurentSeriesMap f x).order = x.order := by
  by_cases hx : x = 0
  · rw [hx, map_zero, HahnSeries.order_zero, HahnSeries.order_zero]
  let y := laurentSeriesMap f x
  have hy : y ≠ 0 := (map_ne_zero_iff _ (laurentSeriesMap_injective f hf)).mpr hx
  have hLead : y.coeff x.order ≠ 0 := (map_ne_zero_iff f hf).mpr (HahnSeries.coeff_order_ne_zero hx)
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLead)
  by_contra! hBelow
  apply HahnSeries.coeff_order_ne_zero hy
  rw [laurentSeriesMap_coeff, HahnSeries.coeff_eq_zero_of_lt_order hBelow, map_zero]

/-- Compatibility of two coefficient derivations gives compatibility
of their Laurent Euler extensions. -/
theorem laurentSeriesMap_euler_compatible {k R S : Type*} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] (f : R →+* S)
    (D : Derivation k R R) (E : Derivation k S S) (h : ∀ a, E (f a) = f (D a))
    (x : R⸨X⸩) :
      laurentEulerWithCoefficients E (laurentSeriesMap f x) =
        laurentSeriesMap f (laurentEulerWithCoefficients D x) := by
  apply HahnSeries.ext
  funext n
  simp only [laurentSeriesMap_coeff, laurentEulerWithCoefficients_coeff, map_add, map_mul,
    map_intCast, h]


private theorem coeff_coe_powerSeries_negSucc {T : Type*} [CommRing T]
    (q : T⟦X⟧) (i : ℕ) : (q : T⸨X⸩).coeff (Int.negSucc i) = 0 := by
  change (HahnSeries.ofPowerSeries ℤ T q).coeff (Int.negSucc i) = 0
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_range]
  rintro ⟨j, hj⟩
  exact not_le_of_gt (Int.negSucc_lt_zero i) (hj ▸ Int.natCast_nonneg j)

/-- A coefficient map preserves the inclusion of power series into
Laurent series. -/
theorem laurentSeriesMap_powerSeries {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : R⟦X⟧) :
    laurentSeriesMap f (p : R⸨X⸩) = (PowerSeries.map f p : S⸨X⸩) := by
  apply HahnSeries.ext
  funext n
  rw [laurentSeriesMap_coeff]
  cases n with
  | ofNat i =>
    rw [Int.ofNat_eq_coe, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_map]
  | negSucc i => rw [coeff_coe_powerSeries_negSucc, coeff_coe_powerSeries_negSucc, map_zero]

end SaariVerification
