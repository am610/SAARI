import SaariVerification.SignedSumRecovery

namespace SaariVerification

open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem omittedProduct_mul_factor (w : ι → R) (U : R) (s : ι → Bool) :
    (U - signedSum w s) * signedSumOmittedProduct w U s = signedSumNorm w U := by
  exact Finset.mul_prod_erase Finset.univ (fun k => U - signedSum w k) (Finset.mem_univ s)

private theorem omittedProduct_mul_of_norm_zero (w : ι → R) (U : R) (hU : signedSumNorm w U = 0)
    (s t : ι → Bool) (hst : s ≠ t) : signedSumOmittedProduct w U s * signedSumOmittedProduct w U t = 0 := by
  let factor := fun (i : ι → Bool) => U - signedSum w i
  let other := (Finset.univ.erase s).erase t
  have ht : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ _⟩
  have hs : signedSumOmittedProduct w U s = factor t * ∏ i ∈ other, factor i :=
    (Finset.mul_prod_erase _ factor ht).symm
  rw [hs, mul_right_comm, show factor t * signedSumOmittedProduct w U t = 0 from
    (omittedProduct_mul_factor w U t).trans hU, zero_mul]

/-- On the norm level, the recovery numerators sum to the prescribed
potential times the common recovery denominator. -/
theorem signedSumRecoveryNumerators_sum (w : ι → R) (U : R) (hU : signedSumNorm w U = 0) :
    (∑ i, signedSumRecoveryNumerator w U i) = U * signedSumNormDerivative w U := by
  simp only [signedSumRecoveryNumerator, signedSumNormDerivative]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul]
  change signedSum w s * signedSumOmittedProduct w U s = _
  have h := (omittedProduct_mul_factor w U s).trans hU
  linear_combination -h

/-- A recovery numerator squared equals the squared reciprocal times
the square of the recovery denominator on the norm level. -/
theorem signedSumRecoveryNumerator_sq (w : ι → R) (U : R) (i : ι) (hU : signedSumNorm w U = 0) :
    signedSumRecoveryNumerator w U i ^ 2 = w i ^ 2 * signedSumNormDerivative w U ^ 2 := by
  let a := fun s : ι → Bool => if s i then -w i else w i
  let m := signedSumOmittedProduct w U
  change (∑ s, a s * m s) ^ 2 = w i ^ 2 * (∑ s, m s) ^ 2
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases hst : s = t
  · subst t
    have hA : a s * a s = w i * w i := by
      by_cases hsign : s i = true <;> simp [a, hsign]
    rw [mul_mul_mul_comm, hA]
  · have hM : m t * m s = 0 := omittedProduct_mul_of_norm_zero w U hU t s (Ne.symm hst)
    rw [mul_mul_mul_comm]
    simp only [hM, mul_zero]

end SaariVerification
