import SaariVerification.AdjacentAffineParameterRoots
import SaariVerification.AdjacentExteriorDerivatives

/-!
The affine residue equations of an adjacent collision yield a polynomial
inertia identity and constrain the zeros of the four exterior factors.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- Polynomial representations of the circular components, with their
    inertia and root constraints in a shared residue parameter. -/
structure AdjacentResiduePolynomials {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {d : Derivation k F F} {I U : F} (q : AdjacentHigherResidue d I U) where
  parameter : F
  derivative : d parameter = 1
  p : Fin 6 → (derivationConstantSubfield d)[X]
  affine : ∀ i, ∃ c v, p i = C c * X + C v
  evaluates : ∀ i, aeval parameter (p i) = (![q.h, q.l, q.x, q.y, q.a, q.b] : Fin 6 → F) i
  leading_equal : p 0 * p 4 = p 1 * p 5
  leading_evaluates : aeval parameter (p 0 * p 4) = q.β ^ 2
  inertia : 3 * p 2 * p 3 - p 0 * p 3 - p 1 * p 2 - p 0 * p 1 = C (4 * ⟨I, q.inertia_constant⟩)
  roots : ∀ v, (p 0 * p 4).eval v ≠ 0 →
    (p 2).eval v ≠ 0 ∧ (p 3).eval v ≠ 0 ∧ (p 2 - p 0).eval v ≠ 0 ∧ (p 3 - p 1).eval v ≠ 0

set_option maxHeartbeats 1600000 in
/-- A varying adjacent collision with nonzero inertia admits the affine
    polynomial representation, including the exterior root constraints. -/
theorem adjacent_residue_polynomials {k F : Type*} [CommRing k] [Field F] [CharZero F] [Algebra k F]
    {d : Derivation k F F} {I U : F} (q : AdjacentHigherResidue d I U) (hI : I ≠ 0) :
    Nonempty (AdjacentResiduePolynomials q) := by
  let K := derivationConstantSubfield d
  let z : Fin 6 → F := ![q.h, q.l, q.x, q.y, q.a, q.b]
  have hAffine (i : Fin 6) : d (d (z i)) = 0 := by
    fin_cases i
    · exact q.h_affine
    · exact q.l_affine
    · exact q.x_affine
    · exact q.y_affine
    · exact q.a_affine
    · exact q.b_affine
  have hVar : ∃ i, d (z i) ≠ 0 := by
    rcases q.varies with hh | hl | hx | hy
    · exact ⟨0, hh⟩
    · exact ⟨1, hl⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hy⟩
  obtain ⟨t, ht, c, v, hEval'⟩ := exists_affine_family_parameter d z hAffine hVar
  let p (i : Fin 6) : K[X] := C (c i) * X + C (v i)
  have hEval (i : Fin 6) : aeval t (p i) = z i := (hEval' i).symm
  have hp (i : Fin 6) : ∃ u v : K, p i = C u * X + C v := ⟨c i, v i, rfl⟩
  have hInjective : Function.Injective (aeval t : K[X] →ₐ[K] F) :=
    aeval_injective_over_derivation_constants d t ht
  let B := p 0 * p 4
  let I₀ : K := ⟨I, q.inertia_constant⟩
  let U₀ : K := ⟨U, q.potential_constant⟩
  let ε₀ : K := ⟨q.ε, q.ε_constant⟩
  have hI₀ : I₀ ≠ 0 := fun h => hI (congrArg Subtype.val h)
  have hB : aeval t B = q.β ^ 2 := by
    rw [show B = p 0 * p 4 from rfl, map_mul, hEval, hEval]
    exact q.square_h.symm
  have hBL : B = p 1 * p 5 := by
    apply hInjective
    rw [hB, map_mul, hEval, hEval]
    exact q.square_l
  have hInertia : 3 * p 2 * p 3 - p 0 * p 3 - p 1 * p 2 - p 0 * p 1 = C (4 * I₀) := by
    apply hInjective
    simpa only [map_sub, map_mul, map_ofNat, hEval, aeval_C] using q.inertia
  have hSq (i : Fin 4) : q.r i ^ 2 = aeval t ((![ -(p 0 * p 1), p 2 * p 3,
      (p 2 - p 0) * p 3, p 2 * (p 3 - p 1)] : Fin 4 → K[X]) i) := by
    have h := q.squares i
    fin_cases i <;> simpa [hEval, z] using h
  refine ⟨⟨t, ht, p, hp, hEval, hBL, hB, hInertia, ?_⟩⟩
  intro a ha
  refine adjacent_exterior_affine_roots_of_aeval d t ht a (p 0) (p 1) (p 2) (p 3) B (p 4) (p 5)
    (hp 2) (hp 3) rfl hBL ha I₀ U₀ ε₀ hI₀ hInertia q.β q.β_ne hB.symm q.r q.r_ne hSq ?_
  have hT : aeval t (p 0 * p 1) = q.h * q.l := by
    rw [map_mul (aeval t : K[X] →ₐ[K] F), hEval, hEval]
    rfl
  dsimp only
  rw [hT]
  exact q.force

end SaariVerification
