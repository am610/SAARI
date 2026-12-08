import SaariVerification.DifferentialFunctionField
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
Extending a field derivation algebraically and describing its constants
in an algebraically closed ambient field.
-/
namespace SaariVerification

open Polynomial

universe u

/-- A derivation extends along a separable algebraic field extension. -/
theorem exists_separable_field_derivation_extension {k F L : Type u}
    [CommRing k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [Algebra.IsSeparable F L] (D : Derivation k F F) :
    ∃ E : Derivation k L L, ∀ a, E (algebraMap F L a) = algebraMap F L (D a) := by
  letI : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let f := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F L
  let g := (f.liftBaseChange L).comp e.symm.toLinearMap
  let E := g.compDer (KaehlerDifferential.D k L)
  refine ⟨E, fun a => ?_⟩
  change f.liftBaseChange L (e.symm (KaehlerDifferential.D k L (algebraMap F L a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  change algebraMap F L (D.liftKaehlerDifferential (KaehlerDifferential.D k F a)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

/-- In characteristic zero, an element algebraic over the differential
    constants is itself a differential constant. -/
theorem derivation_zero_of_isAlgebraic_over_constants {k F : Type*}
    [CommRing k] [Field F] [CharZero F] [Algebra k F] (D : Derivation k F F)
    {a : F} (ha : IsAlgebraic (derivationConstantSubfield D) a) : D a = 0 := by
  let C := derivationConstantSubfield D
  let p := minpoly C a
  have hp : aeval a p = 0 := minpoly.aeval C a
  have hSep : p.Separable := (minpoly.irreducible ha.isIntegral).separable
  have hProd : aeval a p.derivative * D a = 0 := by
    have he := derivation_aeval_constant_coefficients D a p
    rw [hp, map_zero] at he
    exact he.symm
  exact (mul_eq_zero.mp hProd).resolve_left (hSep.aeval_derivative_ne_zero hp)

/-- The field of differential constants in an algebraically closed field
    of characteristic zero is algebraically closed. -/
theorem isAlgClosed_derivationConstantSubfield {k F : Type u} [CommRing k] [Field F]
    [CharZero F] [IsAlgClosed F] [Algebra k F] (D : Derivation k F F) :
    IsAlgClosed (derivationConstantSubfield D) := by
  let C := derivationConstantSubfield D
  apply IsAlgClosed.of_exists_root
  intro p hMonic hIrr
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero F p (degree_pos_of_irreducible hIrr).ne'
  have hD : D x = 0 := derivation_zero_of_isAlgebraic_over_constants D ⟨p, hMonic.ne_zero, hx⟩
  let y : C := ⟨x, hD⟩
  refine ⟨y, ?_⟩
  apply (algebraMap C F).injective
  rw [map_zero]
  change algebraMap C F (p.eval₂ (RingHom.id C) y) = 0
  rw [Polynomial.hom_eval₂]
  exact hx

end SaariVerification
