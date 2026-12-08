import SaariVerification.FiniteCurveConstantExtension
import SaariVerification.LocalPolynomialResidueField

/-!
The two local gauge variables preserve finite generation of the residue
field over the original ground field.
-/
namespace SaariVerification

open IntermediateField Polynomial

universe u

set_option maxHeartbeats 2700000 in
/-- An affine model for the initial residue gives an affine model for
the residue after the rotation and time variables are adjoined. -/
theorem local_polynomial_two_residue_has_affine_model {k A B₀ : Type u}
    [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
    [CommRing B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀]
    [Algebra B₀ (IsLocalRing.ResidueField A)] [IsFractionRing B₀ (IsLocalRing.ResidueField A)]
    [IsScalarTower k B₀ (IsLocalRing.ResidueField A)] :
    let A₁ := Localization.AtPrime (polynomialResidueIdeal A)
    let A₂ := Localization.AtPrime (polynomialResidueIdeal A₁)
    let F := IsLocalRing.ResidueField A₂
    ∃ B : Subalgebra k F, Algebra.FiniteType k B ∧ IsFractionRing B F := by
  intro A₁ A₂ F
  let i₁ := localPolynomialResidueAlgHom (k := k) (A := A)
  let i₂ := localPolynomialResidueAlgHom (k := k) (A := A₁)
  let i : IsLocalRing.ResidueField A →ₐ[k] F := i₂.comp i₁
  let r := i₂ (IsLocalRing.residue A₁ (algebraMap A[X] A₁ X))
  let t := IsLocalRing.residue A₂ (algebraMap A₁[X] A₂ X)
  obtain ⟨s, hs, hGen⟩ := exists_finite_generators_of_curve_compositum (B := B₀) (C := k) i
  let S := insert r (insert t s)
  let M := adjoin k S
  have hMono : adjoin k s ≤ M := by
    apply adjoin_le_iff.mpr
    intro a ha
    exact subset_adjoin k S (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))
  have hBase (a : IsLocalRing.ResidueField A) : i a ∈ M := hMono (hGen.symm ▸ subset_adjoin k _ ⟨a, rfl⟩)
  have hr : r ∈ M := subset_adjoin k S (Set.mem_insert _ _)
  have ht : t ∈ M := subset_adjoin k S (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hTop : M = ⊤ := by
    apply top_unique
    intro a _
    exact local_polynomial_two_residue_mem_of_generators (A := A) M.toSubfield hBase hr ht a
  let B := Algebra.adjoin k S
  refine ⟨B, (Subalgebra.fg_iff_finiteType B).mp (Subalgebra.fg_def.mpr
    ⟨S, (hs.insert t).insert r, rfl⟩), ?_⟩
  apply IsFractionRing.of_field
  intro a
  have ha : a ∈ M := by rw [hTop]; trivial
  obtain ⟨x, hx, y, hy, he⟩ := mem_adjoin_iff_div.mp ha
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, he⟩

end SaariVerification
