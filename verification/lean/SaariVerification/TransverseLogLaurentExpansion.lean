import SaariVerification.UniformizerExpansionOrder
import SaariVerification.LogLaurentCoefficientField
import SaariVerification.CurvePlaceResidue

/-!
A selected transverse curve place gives ordinary Laurent data, then a
compatible logarithmic extension for the horizontal coefficient lifting.
-/
namespace SaariVerification

open scoped LaurentSeries PowerSeries

universe u

set_option maxHeartbeats 2300000 in
/-- Expand a transverse curve in its place uniformizer and choose its
physical Laurent time factor. The regular elements are exactly the
original valuation ring. -/
theorem exists_transverse_laurent_coefficient_field {k A F : Type u}
    [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra k A] [Field F] [Algebra k F]
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (D : Derivation k F F) (hDim : Algebra.trdeg k F ≤ 1)
    {z : A} (hz : Irreducible z) (m : ℕ) (u : Aˣ)
    (hTransverse : algebraMap A F z ^ m * D (algebraMap A F z) = algebraMap A F (u : A)) :
    let K := IsLocalRing.ResidueField A
    ∃ (p : A →ₐ[k] K⟦X⟧) (g : F →ₐ[k] K⸨X⸩) (c : K⸨X⸩),
      p z = PowerSeries.X ∧
      (∀ a, g (algebraMap A F a) = (p a : K⸨X⸩)) ∧
      c.order = -((m + 1 : ℕ) : ℤ) ∧
      (∀ a, g (D a) = c * laurentEulerWithCoefficients (0 : Derivation k K K) (g a)) ∧
      ∀ a, 0 ≤ (g a).order ↔ a ∈ (algebraMap A F).range := by
  intro K
  letI : Algebra.IsAlgebraic k K := curve_place_residue_isAlgebraic (A := A) hDim
  obtain ⟨p, g, hp, -, hg, hd⟩ := exists_differential_uniformizer_expansion D hDim hz m u hTransverse
  let t : K⸨X⸩ := HahnSeries.single 1 1
  let c := t ^ (-((m + 1 : ℕ) : ℤ)) * (p (u : A) : K⸨X⸩)
  have hOrd : c.order = -((m + 1 : ℕ) : ℤ) := by
    let j := -((m + 1 : ℕ) : ℤ)
    have ht : t ^ j = (HahnSeries.single j (1 : K) : K⸨X⸩) := (RatFunc.single_zpow j).symm
    have hu₀ : (HahnSeries.ofPowerSeries ℤ K (p (u : A)) : K⸨X⸩) ≠ 0 :=
      ((u.map p.toMonoidHom).map (algebraMap K⟦X⟧ K⸨X⸩).toMonoidHom).ne_zero
    have hu : ((p (u : A) : K⸨X⸩)).order = 0 :=
      laurent_order_of_powerSeries_unit (u.map p.toMonoidHom)
    change (t ^ j * HahnSeries.ofPowerSeries ℤ K (p (u : A))).order = j
    rw [ht, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hu₀, HahnSeries.order_single one_ne_zero]
    change j + ((p (u : A) : K⸨X⸩)).order = j
    rw [hu, add_zero]
  exact ⟨p, g, c, hp, hg, hOrd, hd, uniformizer_expansion_regular_iff hz p g hp hg⟩

/-- The logarithmic coefficient extension carries normalized time
differentiation and has an antiderivative for every element. -/
theorem normalized_logLaurent_extension {k F K : Type*}
    [Field k] [Field F] [Algebra k F] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation k F F) (g : F →ₐ[k] K⸨X⸩)
    (c : K⸨X⸩) (hc : c ≠ 0)
    (hD : ∀ a, g (D a) = c * laurentEulerWithCoefficients (0 : Derivation k K K) (g a))
    (τ : F) (hτ : τ ≠ 0) :
    let j := ordinaryLaurentToLog (k := k)
    let r := logLaurentToRational (k := k)
    let e := logLaurentTime (k := k) ((g τ)⁻¹ * c)
    let ε := rationalLogLaurentTime (k := k) ((g τ)⁻¹ * c)
    Function.Surjective e ∧
      (∀ a, e (j (g a)) = j (g ((τ⁻¹ • D) a))) ∧
      ∀ a, ε (r a) = r (e a) := by
  intro j r e ε
  refine ⟨logLaurentTime_surjective ((g τ)⁻¹ * c)
    (mul_ne_zero (inv_ne_zero ((map_ne_zero_iff g g.injective).mpr hτ)) hc), ?_, ?_⟩
  · intro a
    change logLaurentTime (k := k) ((g τ)⁻¹ * c) (ordinaryLaurentToLog (k := k) (g a)) =
      ordinaryLaurentToLog (k := k) (g (τ⁻¹ * D a))
    rw [logLaurentTime_on_ordinary, map_mul g, map_inv₀, hD, mul_assoc]
  · exact rationalLogLaurentTime_on_log ((g τ)⁻¹ * c)

end SaariVerification
