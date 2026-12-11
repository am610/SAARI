import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace SaariVerification.RectangleCertificates

open Polynomial
open scoped BigOperators

/-- Clear the denominator of the substitution `t = z / (1 + z)` at
the supplied degree bound. Positive `z` covers the physical interval. -/
noncomputable def physicalIntervalTransform (p : ℤ[X]) (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * X ^ i * (1 + X) ^ (n - i)

theorem eval₂_physicalIntervalTransform (p : ℤ[X]) (n : ℕ) (hn : p.natDegree ≤ n)
    (z : ℝ) (hz : 1 + z ≠ 0) :
    (physicalIntervalTransform p n).eval₂ (Int.castRingHom ℝ) z =
      (1 + z) ^ n * p.eval₂ (Int.castRingHom ℝ) (z / (1 + z)) := by
  rw [eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hn)]
  simp only [physicalIntervalTransform, eval₂_finset_sum, eval₂_mul, eval₂_pow, eval₂_C,
    eval₂_add, eval₂_one, eval₂_X, Finset.mul_sum, RingHom.coe_coe]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow, div_eq_mul_inv, pow_sub₀ (1 + z) hz hi']
  ring

private theorem eval₂_pos_of_nonneg_coefficients (p : ℤ[X]) (h : p ≠ 0)
    (hCoeff : ∀ i, 0 ≤ p.coeff i) (z : ℝ) (hz : 0 < z) :
    0 < p.eval₂ (Int.castRingHom ℝ) z := by
  rw [eval₂_eq_sum_range]
  apply Finset.sum_pos'
  · intro i _
    refine mul_nonneg ?_ (pow_nonneg hz.le i)
    change 0 ≤ (p.coeff i : ℝ)
    exact_mod_cast hCoeff i
  · refine ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    have hLead : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h
    refine mul_pos ?_ (pow_pos hz _)
    change 0 < (p.coeff p.natDegree : ℝ)
    exact_mod_cast lt_of_le_of_ne (hCoeff _) hLead.symm

/-- A nonzero transformed polynomial with nonnegative coefficients
has no physical parameter root. -/
theorem no_root_physicalInterval_of_nonneg_transformed_coefficients (p : ℤ[X]) (n : ℕ)
    (hn : p.natDegree ≤ n) (hTransform : physicalIntervalTransform p n ≠ 0)
    (hCoeff : ∀ i, 0 ≤ (physicalIntervalTransform p n).coeff i)
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) : p.eval₂ (Int.castRingHom ℝ) t ≠ 0 := by
  let z := t / (1 - t)
  have hDen : 0 < 1 - t := sub_pos.mpr ht₁
  have hz : 0 < z := div_pos ht hDen
  have hOne : 0 < 1 + z := by positivity
  have he : z / (1 + z) = t := by
    apply (div_eq_iff hOne.ne').mpr
    dsimp only [z]
    field_simp [hDen.ne']
  have hp := eval₂_pos_of_nonneg_coefficients _ hTransform hCoeff z hz
  rw [eval₂_physicalIntervalTransform p n hn z hOne.ne', he] at hp
  exact (pos_of_mul_pos_right hp (pow_nonneg hOne.le _)).ne'

end SaariVerification.RectangleCertificates
