import Mathlib.Algebra.Polynomial.Expand
import SaariVerification.PolynomialCoefficientBound

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- Encode the inner parameter in powers spaced by `step`. The
outer ratio occupies the positions between them. -/
noncomputable def packBivariate (step : ℕ) : ℤ[X][X] →+* ℤ[X] :=
  eval₂RingHom (expand ℤ step) X

theorem packBivariate_coefficient {step : ℕ} (hs : 0 < step) (p : ℤ[X][X])
    (hp : p.natDegree < step) (i j : ℕ) (hj : j < step) :
    (packBivariate step p).coeff (step * i + j) = (p.coeff j).coeff i := by
  have hSum : packBivariate step p =
      ∑ k ∈ Finset.range step, expand ℤ step (p.coeff k) * X ^ k := by
    change p.eval₂ (expand ℤ step).toRingHom (X : ℤ[X]) = _
    exact eval₂_eq_sum_range' (expand ℤ step).toRingHom hp X
  rw [hSum, finset_sum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [coeff_mul_X_pow', Nat.add_sub_cancel, if_pos (Nat.le_add_left _ _), coeff_expand_mul' hs]
  · intro k hk hkj
    rw [coeff_mul_X_pow']
    split_ifs with h
    · rw [coeff_expand hs, if_neg]
      intro hD
      have hk' := Finset.mem_range.mp hk
      have hMod : (step * i + j) % step = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hMod' : ((step * i + j - k) + k) % step = k := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hD, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk']
      rw [Nat.sub_add_cancel h, hMod] at hMod'
      exact hkj hMod'.symm
    · rfl

theorem packBivariate_injective_on_degree {step : ℕ} (hs : 0 < step) {p q : ℤ[X][X]}
    (hp : p.natDegree < step) (hq : q.natDegree < step) (he : packBivariate step p = packBivariate step q) :
    p = q := by
  apply Polynomial.ext
  intro j
  by_cases hj : j < step
  · apply Polynomial.ext
    intro i
    rw [← packBivariate_coefficient hs p hp i j hj, ← packBivariate_coefficient hs q hq i j hj, he]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt hj)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_le (le_of_not_gt hj))]

theorem coefficientAbsSum_expand_le (step : ℕ) (p : ℤ[X]) :
    coefficientAbsSum (expand ℤ step p) ≤ coefficientAbsSum p := by
  have hEq : expand ℤ step p = ∑ i ∈ p.support, C (p.coeff i) * X ^ (step * i) := by
    calc
      _ = expand ℤ step (∑ i ∈ p.support, monomial i (p.coeff i)) :=
        congrArg (expand ℤ step) p.sum_monomial_eq.symm
      _ = _ := by
        rw [map_sum]
        simp only [expand_monomial, C_mul_X_pow_eq_monomial, mul_comm step]
  rw [hEq]
  refine (coefficientAbsSum_sum_le _ _).trans ?_
  change (∑ i ∈ p.support, coefficientAbsSum (C (p.coeff i) * X ^ (step * i))) ≤
    ∑ i ∈ p.support, (p.coeff i).natAbs
  apply Finset.sum_le_sum
  intro i _
  rw [C_mul_X_pow_eq_monomial, coefficientAbsSum_monomial]

end SaariVerification
