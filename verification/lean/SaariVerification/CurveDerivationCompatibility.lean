import SaariVerification.LocalDifferentialCoefficientField

/-!
A derivation on a curve's function field is determined along a field
embedding by its action on one transcendental parameter.
-/
namespace SaariVerification

open Polynomial AlgebraicIndependent
open scoped nonZeroDivisors

universe u v

set_option maxHeartbeats 2300000 in
/-- A field embedding of a characteristic-zero curve commutes with the
derivations if the derivations agree on a transcendental parameter. -/
theorem curve_derivation_compatible_of_parameter {k F : Type u} {L : Type v}
    [Field k] [CharZero k] [Field F] [Algebra k F] [Field L] [Algebra k L]
    (g : F →ₐ[k] L) (D : Derivation k F F) (E : Derivation k L L)
    (x : F) (hx : Transcendental k x) (hDim : Algebra.trdeg k F ≤ 1)
    (hX : E (g x) = g (D x)) : ∀ a, E (g a) = g (D a) := by
  let R := RatFunc k
  let p : k[X] →ₐ[k] F := aeval x
  have hp : Function.Injective p := transcendental_iff_injective.mp hx
  have hUnit (a : k[X]⁰) : IsUnit (p (a : k[X])) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff p hp).mpr (nonZeroDivisors.ne_zero a.property))
  let j : R →ₐ[k] F := IsLocalization.liftAlgHom hUnit
  letI : Algebra R F := j.toRingHom.toAlgebra
  letI : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  letI : Algebra.Transcendental k R := ⟨algebraMap k[X] R X,
    (transcendental_algebraMap_iff (IsFractionRing.injective k[X] R)).mpr (transcendental_X k)⟩
  letI : Algebra.IsAlgebraic R F := trdeg_eq_zero_iff.mp (by
    by_contra! h
    have hLower : (1 : Cardinal) + 1 ≤ Algebra.trdeg k R + Algebra.trdeg R F :=
      add_le_add (Cardinal.one_le_iff_ne_zero.mpr (trdeg_pos k R).ne')
        (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [trdeg_add_eq k R (A := F)] at hLower
    have hBad : (2 : Cardinal) ≤ 1 := by simpa only [one_add_one_eq_two] using hLower.trans hDim
    have hNat : (2 : ℕ) ≤ 1 := by exact_mod_cast hBad
    omega)
  letI : Algebra F L := g.toRingHom.toAlgebra
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
  letI : Algebra R L := ((g.comp j).toRingHom).toAlgebra
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let Δ : Derivation k F L := E.compAlgebraMap F - (Algebra.linearMap F L).compDer D
  have hΔx : Δ x = 0 := sub_eq_zero.mpr hX
  have hPolynomial (P : k[X]) : Δ (j (algebraMap k[X] R P)) = 0 := by
    rw [show j (algebraMap k[X] R P) = aeval x P from IsLocalization.lift_eq hUnit P,
      Δ.map_aeval, hΔx, smul_zero]
  have hR (a : R) : Δ (j a) = 0 := by
    obtain ⟨⟨P, s⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors k[X]) a
    have he := congrArg (fun b => Δ (j b)) ha
    change Δ (j (a * algebraMap k[X] R (s : k[X]))) = Δ (j (algebraMap k[X] R P)) at he
    rw [map_mul, Δ.leibniz, hPolynomial, hPolynomial, smul_zero, zero_add] at he
    exact (smul_eq_zero.mp he).resolve_left ((map_ne_zero_iff j j.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective k[X] R)).mpr (nonZeroDivisors.ne_zero s.property)))
  let Δ' : Derivation R F L :=
    { toFun := Δ
      map_add' := Δ.map_add
      map_smul' := fun a b => by
        rw [Algebra.smul_def a b, RingHom.id_apply, Δ.leibniz]
        change (j a) • Δ b + b • Δ (j a) = _
        rw [hR, smul_zero, add_zero]
        exact IsScalarTower.algebraMap_smul F a (Δ b)
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := Δ.leibniz }
  letI : CharZero R := Algebra.charZero_of_charZero k R
  have hZero := algebraic_derivation_eq_zero_into_module Δ'
  intro a
  have h := congrArg (fun d : Derivation R F L => d a) hZero
  change E (g a) - g (D a) = 0 at h
  exact sub_eq_zero.mp h

end SaariVerification
