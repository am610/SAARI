import SaariVerification.ScaledLogLaurentDerivation

/-!
The Laurent expansion of a curve over its differential constants can
be used over the original ground field with the same time factor.
-/
namespace SaariVerification

open scoped LaurentSeries

section

variable {k C K F : Type*} [Field k] [Field C] [Field K] [Field F]
  [Algebra k C] [Algebra k K] [Algebra C K] [IsScalarTower k C K]
  [Algebra k F] [Algebra C F] [IsScalarTower k C F]

local instance : @IsScalarTower k C K⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => by
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rw [← IsScalarTower.algebraMap_apply k C K]

/-- Restrict the ground field of an ordinary Laurent expansion. -/
def restrictLaurentExpansion (g : F →ₐ[C] K⸨X⸩) : F →ₐ[k] K⸨X⸩ :=
  g.restrictScalars k

theorem restrictLaurentExpansion_apply (g : F →ₐ[C] K⸨X⸩) (a : F) :
    restrictLaurentExpansion (k := k) g a = g a := rfl

/-- The formula for the physical derivative in an ordinary Laurent
expansion is independent of the ground field of the derivation. -/
theorem restrictLaurentExpansion_derivation (D : Derivation C F F) (g : F →ₐ[C] K⸨X⸩)
    (p : K⸨X⸩) (h : ∀ a, g (D a) = p * laurentEulerWithCoefficients (0 : Derivation C K K) (g a))
    (a : F) :
    restrictLaurentExpansion (k := k) g ((D.restrictScalars k) a) =
      p * laurentEulerWithCoefficients (0 : Derivation k K K) (restrictLaurentExpansion (k := k) g a) := by
  change g (D a) = p * laurentEulerWithCoefficients (0 : Derivation k K K) (g a)
  have hZero : (0 : Derivation C K K).restrictScalars k = (0 : Derivation k K K) := by
    ext x
    rw [Derivation.restrictScalars_apply, Derivation.zero_apply, Derivation.zero_apply]
  rw [h, ← hZero, laurentEuler_restrictScalars_apply]

end
end SaariVerification
