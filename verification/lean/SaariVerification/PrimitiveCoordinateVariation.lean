import SaariVerification.LocalRotationApproximation
import SaariVerification.TangentResidueDerivation

/-!
Pass a detected residue derivative to a unit value of the
primitive scaling in the local ring.
-/
namespace SaariVerification

/-- If nonzero residue derivations detect variation of a coordinate,
    a primitive tangent scaling takes a lift of some coordinate to a unit. -/
theorem primitive_tangent_coordinate_derivative_isUnit {k A F ι : Type*}
    [Field k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Field F] [Algebra k F] (f : A →ₐ[k] F) (hf : Function.Injective f)
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℕ)
    (hRegular : ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (c : A) (hTangent : f z ^ m * D (f z) = f (z * c))
    (hPrimitive : ∃ a, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A))
    (r : ι → A)
    (hDetect : ∀ d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A),
      d ≠ 0 → ∃ a, d (IsLocalRing.residue A (r a)) ≠ 0) :
    ∃ (a : ι) (s : A), IsUnit s ∧ f s = f z ^ m * D (f (r a)) := by
  let Δ : Derivation k F F := f z ^ m • D
  have hRange : ∀ a, Δ (f a) ∈ f.toRingHom.range := hRegular
  let E : Derivation k A A := regularDerivationRestrict f hf Δ hRange
  have hE (a : A) : f (E a) = f z ^ m * D (f a) :=
    regularDerivationRestrict_apply f hf Δ hRange a
  have hT : z ∣ E z := ⟨c, hf ((hE z).trans hTangent)⟩
  have hPrimitive' : ∃ a : A, IsUnit (E a) := by
    obtain ⟨a, u, hu⟩ := hPrimitive
    have he : E a = (u : A) := hf ((hE a).trans hu)
    exact ⟨a, he.symm ▸ u.isUnit⟩
  obtain ⟨d, hd, hRes⟩ := exists_nonzero_residue_derivation E hz hT hPrimitive'
  obtain ⟨a, ha⟩ := hDetect d hd
  rw [hRes] at ha
  exact ⟨a, E (r a), (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ha, hE (r a)⟩

end SaariVerification
