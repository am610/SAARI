import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

/-!
An exterior target gives one simple zero of an exterior squared length.
The potential then has a pole on any local branch of the signed lengths.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- A nonzero outer separation and a varying large column give one simple
    exterior root, with both other exterior squared lengths nonzero. -/
theorem critical_triangle_exterior_simple_root {K : Type*} [Field K]
    (w : K) (hw : w ≠ 0) (p : Fin 3 → K) (hp : Function.Injective p)
    (num den : K[X]) (a : K) (i : Fin 3) (hpi : p i ≠ 0) (hDen : den.eval a ≠ 0)
    (hTarget : num.eval a = (-w / p i) * den.eval a)
    (hDerivative : num.derivative.eval a * den.eval a - num.eval a * den.derivative.eval a ≠ 0) :
    let R (j : Fin 3) := C w * (C w * den + C (p j) * num)
    (R i).eval a = 0 ∧ (R i).derivative.eval a ≠ 0 ∧
      ∀ j, j ≠ i → (R j).eval a ≠ 0 := by
  intro R
  have hVal : w * den.eval a + p i * num.eval a = 0 := by
    rw [hTarget]
    field_simp [hpi]
    ring
  have hNum : num.eval a ≠ 0 := by
    rw [hTarget]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hw) hpi) hDen
  have hEval (j : Fin 3) : (R j).eval a = w * (w * den.eval a + p j * num.eval a) := by
    simp only [R, eval_mul, eval_add, eval_C]
  refine ⟨by rw [hEval i, hVal, mul_zero], ?_, ?_⟩
  · intro he
    simp only [R, derivative_mul, derivative_C, zero_mul, zero_add, derivative_add,
      eval_mul, eval_add, eval_C] at he
    have hD := (mul_eq_zero.mp he).resolve_left hw
    apply hDerivative
    apply mul_left_cancel₀ hpi
    linear_combination den.eval a * hD - den.derivative.eval a * hVal
  · intro j hji he
    rw [hEval] at he
    have hJ := (mul_eq_zero.mp he).resolve_left hw
    have hDiff : (p j - p i) * num.eval a = 0 := by linear_combination hJ - hVal
    exact mul_ne_zero (sub_ne_zero.mpr (hp.ne hji)) hNum hDiff

/-- When one signed length has zero residue and the others are units,
    their signed reciprocal sum cannot be a local element. -/
theorem signed_reciprocal_sum_not_regular_of_unique_zero {A F E : Type*}
    [CommRing A] [IsLocalRing A] [Field F] [Fintype E] [DecidableEq E]
    (f : A →+* F) (hf : Function.Injective f) (r : E → A) (i : E)
    (hi : f (r i) ≠ 0) (hZero : IsLocalRing.residue A (r i) = 0)
    (hOther : ∀ j, j ≠ i → IsLocalRing.residue A (r j) ≠ 0) :
    (∑ j, (f (r j))⁻¹) ∉ f.range := by
  intro hSum
  have hRegularOther : (∑ j ∈ Finset.univ.erase i, (f (r j))⁻¹) ∈ f.range := by
    apply f.range.sum_mem
    intro j hj
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit (r j)).mp
      (hOther j (Finset.mem_erase.mp hj).1)
    obtain ⟨u, hu⟩ := hu
    exact ⟨(↑u⁻¹ : A), by rw [← hu, map_units_inv]⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hSum
  have hOne := f.range.sub_mem hSum hRegularOther
  rw [add_sub_cancel_left] at hOne
  obtain ⟨b, hb⟩ := hOne
  have hUnit : r i * b = 1 := by
    apply hf
    rw [map_mul, hb, mul_inv_cancel₀ hi, map_one]
  have h := congrArg (IsLocalRing.residue A) hUnit
  rw [map_mul, map_one, hZero, zero_mul] at h
  exact zero_ne_one h

end SaariVerification
