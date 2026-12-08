import SaariVerification.AffineWronskianDegree
import Mathlib.RingTheory.Derivation.Basic

/-!
The derivative numerator recurrence for a reciprocal square root holds
in a differential field with a parameter of derivative one.
-/
namespace SaariVerification

open Polynomial

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem reciprocalSqrt_iterate_derivation (D : Derivation k K K)
    {t w : K} (ht : D t = 1) (p : k[X]) (hRec : w ^ 2 * aeval t p = 1) (n : ℕ) :
    (D : K → K)^[n] w = w * aeval t (reciprocalSqrtDerivativeNumerator p n) / aeval t p ^ n := by
  let e : k[X] →ₐ[k] K := aeval t
  let q := e p
  have hq : q ≠ 0 := right_ne_zero_of_mul_eq_one hRec
  have hw : w ≠ 0 := by
    intro hw
    simp [hw] at hRec
  have hEval (a : k[X]) : D (e a) = e a.derivative := by
    simpa only [e, ht, smul_eq_mul, mul_one] using D.map_aeval a t
  have hQ : D q = e p.derivative := hEval p
  have hC (c : k) : e (C c) = algebraMap k K c := aeval_C _ _
  have hW : D w = -(1 / 2 : K) * e p.derivative * w / q := by
    have hDiff := congrArg D hRec
    change D (w ^ 2 * e p) = D 1 at hDiff
    rw [D.leibniz, D.leibniz_pow, hEval, D.map_one_eq_zero] at hDiff
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hDiff
    apply mul_left_cancel₀ hw
    field_simp [hq]
    linear_combination hDiff
  have hIter : ∀ j : ℕ, (D : K → K)^[j] w =
      w * e (reciprocalSqrtDerivativeNumerator p j) * q ^ (-(j : ℤ)) := by
    intro j
    induction j with
    | zero => simp [reciprocalSqrtDerivativeNumerator]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, reciprocalSqrtDerivativeNumerator]
      have hAdd : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 := by omega
      have hPow : q ^ (-(j : ℤ)) = q ^ (-(j : ℤ) - 1) * q := by
        rw [zpow_sub₀ hq, zpow_one, div_mul_cancel₀ _ hq]
      simp only [D.leibniz, D.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, hEval, hQ, hW,
        map_sub, map_mul, hC, hAdd]
      change _ = w * (q * e (reciprocalSqrtDerivativeNumerator p j).derivative -
        algebraMap k K ((j : k) + 1 / 2) * e p.derivative *
        e (reciprocalSqrtDerivativeNumerator p j)) * q ^ (-(j : ℤ) - 1)
      rw [hPow]
      simp only [map_add, map_div₀, map_natCast, map_one, map_ofNat, Int.cast_neg, Int.cast_natCast]
      field_simp [hq]
      ring
  rw [hIter n, zpow_neg, zpow_natCast, div_eq_mul_inv]

end SaariVerification
