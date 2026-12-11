import SaariVerification.LocalDifferentialCoefficientField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
A differential curve over its constants has a transcendence basis
consisting of one moving parameter and constant parameters.
-/
namespace SaariVerification

open AlgebraicIndependent

universe u v

/-- A parameter of derivative one, together with a transcendence basis
of the constants, gives a basis over the original ground field. -/
theorem exists_transcendence_basis_with_constant_tail {k K : Type u}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K) (x : K) (hx : D x = 1)
    (hDim : Algebra.trdeg (derivationConstantSubfield D) K ≤ 1) :
    ∃ (ι : Type u) (c : ι → K),
      (∀ i, D (c i) = 0) ∧
        IsTranscendenceBasis k (Sum.elim (fun _ : PUnit.{u + 1} => x) c) := by
  letI : CharZero K := Algebra.charZero_of_charZero k K
  let C := derivationConstantSubfield D
  let inc : k →+* C := (algebraMap k K).codRestrict C (fun a => D.map_algebraMap a)
  letI : Algebra k C := inc.toAlgebra
  letI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨ι, f, hf⟩ := exists_isTranscendenceBasis' k C
  have hInd : AlgebraicIndependent C (fun _ : PUnit.{u + 1} => x) :=
    algebraicIndependent_unique_type_iff.mpr
      (transcendental_iff_injective.mpr (aeval_injective_over_derivation_constants D x hx))
  have hBasis := hInd.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hDim)
  exact ⟨ι, fun i => (f i : K), fun i => (f i).property, hf.sumElim_comp hBasis⟩

/-- A derivation on a characteristic-zero field into a module vanishes
if it vanishes on a transcendence basis. -/
theorem derivation_eq_zero_of_transcendence_basis {k K : Type u} {M : Type v} {ι : Type*}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    (D : Derivation k K M) (b : ι → K) (hb : IsTranscendenceBasis k b)
    (h : ∀ i, D (b i) = 0) : D = 0 := by
  let S := IntermediateField.adjoin k (Set.range b)
  have hS (a : S) : D (a : K) = 0 := by
    refine IntermediateField.adjoin_induction (F := k) (s := Set.range b)
      (p := fun y _ => D y = 0) ?_ ?_ ?_ ?_ ?_ a.property
    · rintro _ ⟨i, rfl⟩
      exact h i
    · exact D.map_algebraMap
    · intro y z _ _ hy hz
      rw [map_add, hy, hz, add_zero]
    · intro y _ hy
      rw [D.leibniz_inv, hy, smul_zero]
    · intro y z _ _ hy hz
      rw [D.leibniz, hy, hz, smul_zero, smul_zero, add_zero]
  let D' : Derivation S K M :=
    { toFun := D
      map_add' := D.map_add
      map_one_eq_zero' := D.map_one_eq_zero
      map_smul' := fun a x => by
        rw [Algebra.smul_def a x, RingHom.id_apply, D.leibniz]
        change (algebraMap S K a) • D x + x • D (a : K) = _
        rw [hS, smul_zero, add_zero, IsScalarTower.algebraMap_smul]
      leibniz' := D.leibniz }
  letI : CharZero S := Algebra.charZero_of_charZero k S
  letI : Algebra.IsAlgebraic S K := hb.isAlgebraic_field
  have hZero := algebraic_derivation_eq_zero_into_module D'
  ext a
  exact congrArg (fun d : Derivation S K M => d a) hZero


/-- Multiplying a field derivation by a nonzero time factor preserves
its differential constants. -/
theorem derivationConstantSubfield_smul_of_ne_zero {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F) {a : F} (ha : a ≠ 0) :
    derivationConstantSubfield (a • D) = derivationConstantSubfield D := by
  ext x
  change a * D x = 0 ↔ D x = 0
  exact mul_eq_zero_iff_left ha

end SaariVerification
