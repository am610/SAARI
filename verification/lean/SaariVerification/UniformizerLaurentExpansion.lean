import SaariVerification.UniformizerExpansion
import Mathlib.RingTheory.LaurentSeries

namespace SaariVerification

open scoped LaurentSeries PowerSeries nonZeroDivisors

/-- A normalized place with a section of its residue field embeds its
fraction field into formal Laurent series in the chosen uniformizer. -/
theorem exists_uniformizer_laurent_expansion {k A F : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra k F] [IsScalarTower k A F]
    (s : IsLocalRing.ResidueField A →ₐ[k] A)
    (hs : ∀ c, IsLocalRing.residue A (s c) = c)
    {z : A} (hz : Irreducible z) :
    let K := IsLocalRing.ResidueField A
    ∃ f : A →ₐ[k] K⟦X⟧, ∃ g : F →ₐ[k] K⸨X⸩,
      f z = PowerSeries.X ∧ (∀ a, PowerSeries.constantCoeff K (f a) = IsLocalRing.residue A a) ∧
      (∀ c, f (s c) = PowerSeries.C K c) ∧
      ∀ a, g (algebraMap A F a) = (f a : K⸨X⸩) := by
  intro K
  obtain ⟨f, hfInj, hfZ, hfRes, hfSection⟩ := exists_uniformizer_expansion s hs hz
  let j : K⟦X⟧ →ₐ[k] K⸨X⸩ :=
    { toRingHom := HahnSeries.ofPowerSeries ℤ K
      commutes' := fun _ => rfl }
  let h := j.comp f
  have hInj : Function.Injective h := (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp hfInj
  have hUnit (a : A⁰) : IsUnit (h (a : A)) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff h hInj).mpr (nonZeroDivisors.ne_zero a.property))
  let g : F →ₐ[k] K⸨X⸩ := IsLocalization.liftAlgHom hUnit
  refine ⟨f, g, hfZ, hfRes, hfSection, fun a => ?_⟩
  change g (algebraMap A F a) = h a
  exact IsLocalization.lift_eq hUnit a

end SaariVerification
