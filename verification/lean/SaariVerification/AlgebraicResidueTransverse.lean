import SaariVerification.DifferentialFunctionField
import SaariVerification.LocalRotationApproximation
import SaariVerification.TangentResidueDerivation

/-!
A primitive derivation is transverse at a place with algebraic residue.
-/
namespace SaariVerification

/-- Primitivity forces the uniformizer derivative to be a unit when
    the residue field is algebraic over the ground field. -/
theorem primitive_derivation_uniformizer_isUnit_of_algebraic_residue {k A : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [Algebra.IsAlgebraic k (IsLocalRing.ResidueField A)]
    (D : Derivation k A A) {z : A} (hz : Irreducible z)
    (hPrimitive : ∃ a, IsUnit (D a)) : IsUnit (D z) := by
  by_contra h
  have hMax : D z ∈ IsLocalRing.maximalIdeal A := h
  rw [hz.maximalIdeal_eq, Ideal.mem_span_singleton] at hMax
  obtain ⟨d, hd, _⟩ := exists_nonzero_residue_derivation D hz hMax hPrimitive
  let F := IsLocalRing.ResidueField A
  let K := derivationConstantSubfield d
  let f : k →+* K := (algebraMap k F).codRestrict K (fun x => d.map_algebraMap x)
  letI : Algebra k K := f.toAlgebra
  letI : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : CharZero F := Algebra.charZero_of_charZero k F
  letI : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.tower_top (K := k) K
  exact hd (derivation_eq_zero_of_algebraic_over_constants d)

/-- A negative integral power of a nonzero element of the maximal
    ideal cannot be in the image of the local ring in a field. -/
theorem local_zpow_nonneg_of_mem_range {A F : Type*} [CommRing A] [IsLocalRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : z ≠ 0)
    (hMax : z ∈ IsLocalRing.maximalIdeal A) {m : ℤ}
    (h : f z ^ m ∈ f.range) : 0 ≤ m := by
  by_contra! hm
  obtain ⟨a, ha⟩ := h
  change f a = f z ^ m at ha
  have hzF : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz
  have hn : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  have hn₀ : (-m).toNat ≠ 0 := by omega
  have he : z ^ (-m).toNat * a = 1 := by
    apply hf
    rw [map_mul f, map_pow f, map_one f, ← zpow_natCast, hn, ha, ← zpow_add₀ hzF,
      neg_add_cancel, zpow_zero]
  let ρ := IsLocalRing.residue A
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hMax
  have hEq := congrArg ρ he
  rw [map_mul ρ, map_pow ρ, map_one ρ, hzρ, zero_pow hn₀, zero_mul] at hEq
  exact zero_ne_one hEq

/-- A primitive scaling of a field derivation at an algebraic
    residue place has a unit value on the uniformizer itself. -/
theorem primitive_scaled_uniformizer_unit_of_algebraic_residue {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra k A] [Algebra k F] [Algebra.IsAlgebraic k (IsLocalRing.ResidueField A)]
    (f : A →ₐ[k] F) (hf : Function.Injective f) (D : Derivation k F F)
    {z : A} (hz : Irreducible z) (m : ℤ)
    (hReg : ∀ a, f z ^ m * D (f a) ∈ f.toRingHom.range)
    (hPrim : ∃ a, ∃ u : Aˣ, f z ^ m * D (f a) = f (u : A)) :
    ∃ u : Aˣ, f z ^ m * D (f z) = f (u : A) := by
  let Δ : Derivation k F F := f z ^ m • D
  have hReg' (a : A) : Δ (f a) ∈ f.toRingHom.range := hReg a
  let d : Derivation k A A := regularDerivationRestrict f hf Δ hReg'
  have hScale (a : A) : f (d a) = f z ^ m * D (f a) :=
    regularDerivationRestrict_apply f hf Δ hReg' a
  have hUnit : ∃ a, IsUnit (d a) := by
    obtain ⟨a, u, hu⟩ := hPrim
    have hEq : d a = (u : A) := hf ((hScale a).trans hu)
    exact ⟨a, hEq.symm ▸ u.isUnit⟩
  let h := primitive_derivation_uniformizer_isUnit_of_algebraic_residue d hz hUnit
  exact ⟨h.unit, by rw [h.unit_spec, hScale]⟩

end SaariVerification
