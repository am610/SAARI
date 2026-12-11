import SaariVerification.FiniteTriangleProfileIrreducibility
import SaariVerification.FiniteTriangleConicScalarValues
import Mathlib.Algebra.Polynomial.SpecificDegree

namespace SaariVerification

open Polynomial

/-- The monic shape polynomial for either terminal certificate. -/
noncomputable def triangleTerminalProfilePolynomial (independent : Bool) : ℤ[X] :=
  if independent then triangleProfilePolynomial true else polynomialOfCoefficients ([-1, -1] ++ [1])

theorem triangleTerminalProfilePolynomial_monic (independent : Bool) :
    (triangleTerminalProfilePolynomial independent).Monic := by
  cases independent
  · exact leadingCoeff_polynomialOfCoefficients_append _ one_ne_zero
  · exact triangleProfilePolynomial_monic true

private instance prime2 : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem golden_profile_irreducible : Irreducible (triangleTerminalProfilePolynomial false) := by
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    (triangleTerminalProfilePolynomial_monic false)
  let g := (triangleTerminalProfilePolynomial false).map (Int.castRingHom (ZMod 2))
  have hg : g = polynomialOfCoefficients ([1, 1, 1] : List (ZMod 2)) := by
    change (polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).map _ = _
    rw [map_polynomialOfCoefficients]
    congr 1
  have hd : g.natDegree = 2 := by
    rw [hg]
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_polynomialOfCoefficients_le _ _ (by decide))
    rw [coeff_polynomialOfCoefficients]
    decide
  change Irreducible g
  rw [((triangleTerminalProfilePolynomial_monic false).map _).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; decide), Multiset.eq_zero_iff_forall_not_mem]
  intro r hr
  have hz := (mem_roots ((triangleTerminalProfilePolynomial_monic false).map _).ne_zero).mp hr
  change g.eval r = 0 at hz
  rw [hg, eval_polynomialOfCoefficients] at hz
  fin_cases r <;> exact (by decide : ¬ _) hz

theorem triangleTerminalProfilePolynomial_rational_irreducible (independent : Bool) :
    Irreducible ((triangleTerminalProfilePolynomial independent).map (Int.castRingHom ℚ)) := by
  cases independent
  · exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (triangleTerminalProfilePolynomial_monic false).isPrimitive).mp golden_profile_irreducible
  · exact independent_triangle_profile_rational_irreducible

theorem triangleGolden_residue_root :
    (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom (ZMod 89)) 10 = 0 := by
  rw [← eval_map]
  change ((polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).map _).eval 10 = _
  rw [map_polynomialOfCoefficients, eval_polynomialOfCoefficients]
  decide +kernel

theorem triangleIndependent_residue_root :
    (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom (ZMod 113)) 100 = 0 := by
  change (triangleProfilePolynomial true).eval₂ (Int.castRingHom (ZMod 113)) 100 = 0
  rw [eval₂_triangleProfilePolynomial]
  decide +kernel

noncomputable def triangleGoldenResidue :
    AdjoinRoot (triangleTerminalProfilePolynomial false) →+* ZMod 89 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 89)) 10 triangleGolden_residue_root

noncomputable def triangleIndependentResidue :
    AdjoinRoot (triangleTerminalProfilePolynomial true) →+* ZMod 113 :=
  AdjoinRoot.lift (Int.castRingHom (ZMod 113)) 100 triangleIndependent_residue_root

/-- Evaluation at a characteristic-zero profile root is injective on
its integer coefficient ring. -/
theorem adjoinRoot_int_lift_injective {K : Type*} [Field K] [CharZero K]
    (H : ℤ[X]) (hH : H.Monic) (hIrr : Irreducible (H.map (Int.castRingHom ℚ)))
    (r : K) (hr : H.eval₂ (Int.castRingHom K) r = 0) :
    Function.Injective (AdjoinRoot.lift (Int.castRingHom K) r hr) := by
  let f := Int.castRingHom ℚ
  let Q := H.map f
  letI : Fact (Irreducible Q) := ⟨hIrr⟩
  have hComp : (Rat.castHom K).comp f = Int.castRingHom K := Subsingleton.elim _ _
  have hrQ : Q.eval₂ (Rat.castHom K) r = 0 := by
    change (H.map f).eval₂ (Rat.castHom K) r = 0
    rwa [eval₂_map, hComp]
  let e := AdjoinRoot.lift (Rat.castHom K) r hrQ
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  induction a using AdjoinRoot.induction_on with
  | _ p =>
    intro hp
    rw [AdjoinRoot.lift_mk] at hp
    have he : e (AdjoinRoot.mk Q (p.map f)) = 0 := by
      change (AdjoinRoot.lift (Rat.castHom K) r hrQ) (AdjoinRoot.mk Q (p.map f)) = 0
      rwa [AdjoinRoot.lift_mk, eval₂_map, hComp]
    apply AdjoinRoot.mk_eq_zero.mpr
    apply (Polynomial.map_dvd_map f Int.cast_injective hH).mp
    exact AdjoinRoot.mk_eq_zero.mp (e.injective (he.trans (map_zero e).symm))

/-- Inverting a chart denominator preserves the injective evaluation
into the characteristic-zero field. -/
theorem triangleTerminalProfile_localization_injective {K : Type*} [Field K] [CharZero K]
    (independent : Bool) (r : K) (hr : (triangleTerminalProfilePolynomial independent).eval₂ (Int.castRingHom K) r = 0)
    (D : AdjoinRoot (triangleTerminalProfilePolynomial independent))
    (hD : AdjoinRoot.lift (Int.castRingHom K) r hr D ≠ 0) :
    Function.Injective (IsLocalization.Away.lift D (g := AdjoinRoot.lift (Int.castRingHom K) r hr)
      (isUnit_iff_ne_zero.mpr hD) : Localization.Away D →+* K) := by
  let f := AdjoinRoot.lift (Int.castRingHom K) r hr
  let F : Localization.Away D →+* K := IsLocalization.Away.lift D (g := f) (isUnit_iff_ne_zero.mpr hD)
  have hf : Function.Injective f := adjoinRoot_int_lift_injective _
    (triangleTerminalProfilePolynomial_monic independent)
    (triangleTerminalProfilePolynomial_rational_irreducible independent) r hr
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) F).mpr
  intro a b
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  exact ⟨fun h => hf (by simpa only [F, IsLocalization.Away.lift_eq] using congrArg F h) ▸ rfl,
    fun h => congrArg (algebraMap _ _) (hf h)⟩

end SaariVerification
