import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
Rational functions whose numerator and denominator both have nonzero
values at a finite parameter lift to units at places above that value.
-/
namespace SaariVerification

open Polynomial

/-- A polynomial quotient with nonzero numerator and denominator at the
    indicated finite parameter. -/
def RationalUnitAt {k F : Type*} [Field k] [Field F] [Algebra k F] (x : F) (a : k) (v : F) : Prop :=
  ∃ P Q : k[X], P.eval a ≠ 0 ∧ Q.eval a ≠ 0 ∧ v = aeval x P / aeval x Q

namespace RationalUnitAt

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F} {a : k} {u v : F}

theorem polynomial (P : k[X]) (h : P.eval a ≠ 0) : RationalUnitAt x a (aeval x P : F) := by
  exact ⟨P, 1, h, by simp, by simp⟩

theorem constant (c : k) (hc : c ≠ 0) : RationalUnitAt x a (algebraMap k F c) := by
  simpa only [aeval_C] using polynomial (x := x) (a := a) (C c) (by simpa only [eval_C] using hc)

theorem parameter (ha : a ≠ 0) : RationalUnitAt x a x := by
  simpa only [aeval_X] using polynomial (x := x) (a := a) X (by simpa only [eval_X] using ha)

theorem mul (hu : RationalUnitAt x a u) (hv : RationalUnitAt x a v) : RationalUnitAt x a (u * v) := by
  obtain ⟨P, Q, hP, hQ, hU⟩ := hu
  obtain ⟨R, S, hR, hS, hV⟩ := hv
  refine ⟨P * R, Q * S, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hP hR
  · rw [eval_mul]; exact mul_ne_zero hQ hS
  · rw [hU, hV, map_mul, map_mul, div_mul_div_comm]

theorem div (hu : RationalUnitAt x a u) (hv : RationalUnitAt x a v) : RationalUnitAt x a (u / v) := by
  obtain ⟨P, Q, hP, hQ, hU⟩ := hu
  obtain ⟨R, S, hR, hS, hV⟩ := hv
  refine ⟨P * S, Q * R, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hP hS
  · rw [eval_mul]; exact mul_ne_zero hQ hR
  · rw [hU, hV, map_mul, map_mul, div_eq_mul_inv (aeval x P / aeval x Q), inv_div, div_mul_div_comm]

theorem pow (hu : RationalUnitAt x a u) (n : ℕ) : RationalUnitAt x a (u ^ n) := by
  obtain ⟨P, Q, hP, hQ, hU⟩ := hu
  refine ⟨P ^ n, Q ^ n, ?_, ?_, ?_⟩
  · rw [eval_pow]; exact pow_ne_zero n hP
  · rw [eval_pow]; exact pow_ne_zero n hQ
  · rw [hU, map_pow, map_pow, div_pow]

end RationalUnitAt

end SaariVerification
