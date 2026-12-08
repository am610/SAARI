import SaariVerification.DifferentialFunctionField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic

/-!
A one-dimensional affine function field is finite over an embedded
rational function field over the same ground field.
-/
namespace SaariVerification

open Polynomial AlgebraicIndependent

universe u

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2600000 in
/-- Finite affine generators of a function field also generate it as a
    finite extension of any embedded rational ground-field extension. -/
theorem finiteDimensional_over_rational_of_affine_function_field {k B F : Type u}
    [Field k] [CommRing B] [IsDomain B] [Field F] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B F] [IsFractionRing B F] [Algebra k F] [IsScalarTower k B F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (hDim : Algebra.trdeg k F ≤ 1) : FiniteDimensional (RatFunc k) F := by
  let K := RatFunc k
  letI : Algebra.Transcendental k K := ⟨algebraMap k[X] K X,
    (transcendental_algebraMap_iff (IsFractionRing.injective k[X] K)).mpr (transcendental_X k)⟩
  letI : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.mp (by
    by_contra! h
    have hLower : (1 : Cardinal) + 1 ≤ Algebra.trdeg k K + Algebra.trdeg K F :=
      add_le_add (Cardinal.one_le_iff_ne_zero.mpr (trdeg_pos k K).ne')
        (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [trdeg_add_eq k K (A := F)] at hLower
    have hBad : (2 : Cardinal) ≤ 1 := by simpa only [one_add_one_eq_two] using hLower.trans hDim
    have hNat : (2 : ℕ) ≤ 1 := by exact_mod_cast hBad
    omega)
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k B).out
  let j := IsScalarTower.toAlgHom k B F
  let values : Set F := j '' (s : Set B)
  let L := IntermediateField.adjoin K values
  letI : Finite values := ((s.finite_toSet).image j).to_subtype
  have hFinite : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  let M : Subalgebra k F := (L.restrictScalars k).toSubalgebra
  have hSub : Algebra.adjoin k (s : Set B) ≤ M.comap j := by
    apply Algebra.adjoin_le
    intro x hx
    exact IntermediateField.subset_adjoin K values ⟨x, hx, rfl⟩
  have hImage (x : B) : algebraMap B F x ∈ L := hSub (by rw [hs]; trivial)
  have hTop : L = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a, b, _, hFrac⟩ := IsFractionRing.div_surjective (A := B) y
    rw [← hFrac]
    exact L.div_mem (hImage a) (hImage b)
  rw [hTop] at hFinite
  letI : FiniteDimensional K (⊤ : IntermediateField K F) := hFinite
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- A nonconstant differential element over an algebraically closed
    ground field yields an injective polynomial evaluation. -/
theorem aeval_injective_of_nonconstant_derivative {k F : Type*}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (D : Derivation k F F) (x : F) (hx : D x ≠ 0) :
    Function.Injective (aeval x : k[X] →ₐ[k] F) := by
  apply transcendental_iff_injective.mp
  intro hAlg
  have hI := hAlg.isIntegral
  have hDegree := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hI)
  have h := minpoly.aeval k x
  rw [eq_X_add_C_of_degree_eq_one hDegree, minpoly.monic hI, C_1, one_mul, map_add, aeval_X, aeval_C] at h
  have hDerivative := congrArg D h
  simp only [map_add, Derivation.map_algebraMap, add_zero, map_zero] at hDerivative
  exact hx hDerivative

end SaariVerification
