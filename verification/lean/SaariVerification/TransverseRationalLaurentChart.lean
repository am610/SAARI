import SaariVerification.TransverseLogLaurentExpansion
import SaariVerification.LaurentRegularTransfer

/-!
A Laurent expansion at a transverse place extends to rational logarithm
coefficients while reflecting membership in the regular local ring.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

universe u

set_option maxHeartbeats 2000000 in
/-- The transverse Laurent expansion maps the valuation ring to power
series with rational logarithm coefficients and reflects regularity. -/
theorem exists_transverse_rational_laurent_chart
    {k A F : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    {z : A} (hz : Irreducible z) (m : ℕ) (u : Aˣ)
    (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F (u : A)) :
    let K := IsLocalRing.ResidueField A
    let B := (RatFunc K)⟦X⟧
    let L := (RatFunc K)⸨X⸩
    ∃ (p : A →ₐ[k] B) (g : F →ₐ[k] K⸨X⸩) (c : K⸨X⸩),
      let q := (logLaurentToRational (k := k)).comp ((ordinaryLaurentToLog (k := k)).comp g)
      p z = PowerSeries.X ∧
      (∀ a : A, q (algebraMap A F a) = algebraMap B L (p a)) ∧
      (∀ a, q a ∈ (algebraMap B L).range ↔ a ∈ (algebraMap A F).range) ∧
      c.order = -((m + 1 : ℕ) : ℤ) ∧
      ∀ a, g (D a) = c * laurentEulerWithCoefficients (0 : Derivation k K K) (g a) := by
  intro K B L
  obtain ⟨p₀, g, c, hp₀, hg, hc, hd, hReg⟩ :=
    exists_transverse_laurent_coefficient_field D hDim hz m u hTransverse
  let f₁ : K →ₐ[k] Polynomial K := IsScalarTower.toAlgHom k K (Polynomial K)
  let f₂ : Polynomial K →ₐ[k] RatFunc K := IsScalarTower.toAlgHom k (Polynomial K) (RatFunc K)
  let i := ordinaryLaurentToLog (k := k) (K := K)
  let j := logLaurentToRational (k := k) (K := K)
  let p := (PowerSeries.mapAlgHom f₂).comp ((PowerSeries.mapAlgHom f₁).comp p₀)
  let q := j.comp (i.comp g)
  have hp : p z = PowerSeries.X := by
    change PowerSeries.map f₂.toRingHom (PowerSeries.map f₁.toRingHom (p₀ z)) = _
    rw [hp₀, PowerSeries.map_X, PowerSeries.map_X]
  have hq (a : A) : q (algebraMap A F a) = algebraMap B L (p a) := by
    change laurentSeriesMap f₂.toRingHom (laurentSeriesMap f₁.toRingHom (g (algebraMap A F a))) =
      (PowerSeries.map f₂.toRingHom (PowerSeries.map f₁.toRingHom (p₀ a)) : L)
    rw [hg, laurentSeriesMap_powerSeries, laurentSeriesMap_powerSeries]
  have hqReg (a : F) : q a ∈ (algebraMap B L).range ↔ a ∈ (algebraMap A F).range := by
    change laurentSeriesMap f₂.toRingHom (laurentSeriesMap f₁.toRingHom (g a)) ∈
      (algebraMap B L).range ↔ a ∈ (algebraMap A F).range
    rw [← laurent_order_nonnegative_iff_range,
      order_laurentSeriesMap f₂.toRingHom
        (IsFractionRing.injective (Polynomial K) (RatFunc K)),
      order_laurentSeriesMap f₁.toRingHom f₁.injective]
    exact hReg a
  exact ⟨p, g, c, hp, hq, hqReg, hc, hd⟩

end SaariVerification
