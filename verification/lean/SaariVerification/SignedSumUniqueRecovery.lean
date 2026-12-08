import SaariVerification.SignedSumNormRecovery
import SaariVerification.SignedSumSquarePolynomial

namespace SaariVerification

open scoped BigOperators

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/-- A simple root of the signed norm determines one reciprocal profile
with the prescribed squares and sum. -/
theorem signedSum_recovered_profile_unique (w : ι → K) (U : K)
    (hNorm : signedSumNorm w U = 0) (hD : signedSumNormDerivative w U ≠ 0) :
    ∃! z : ι → K, (∀ i, z i ^ 2 = w i ^ 2) ∧ (∑ i, z i) = U := by
  let D := signedSumNormDerivative w U
  let z : ι → K := fun i => signedSumRecoveryNumerator w U i / D
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · intro i
    change (signedSumRecoveryNumerator w U i / D) ^ 2 = w i ^ 2
    rw [div_pow, signedSumRecoveryNumerator_sq w U i hNorm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hD)
  · change (∑ i, signedSumRecoveryNumerator w U i / D) = U
    rw [← Finset.sum_div, signedSumRecoveryNumerators_sum w U hNorm]
    exact mul_div_cancel_right₀ U hD
  · intro y hy
    have hSq : (fun i => y i ^ 2) = (fun i => w i ^ 2) := funext hy.1
    obtain ⟨p, hp⟩ := exists_signedSumNormDerivative_square_polynomial (σ := ι) U
    have hDy : signedSumNormDerivative y U = D := by
      rw [← hp y, hSq, hp w]
    funext i
    obtain ⟨q, hq⟩ := exists_signedSumRecoveryNumerator_square_polynomial U i
    have hNy : signedSumRecoveryNumerator y U i = signedSumRecoveryNumerator w U i := by
      rw [← hq y, hSq, hq w]
    have he := signedSumRecoveryNumerator_at_sum y i
    rw [hy.2, hNy, hDy] at he
    change y i = signedSumRecoveryNumerator w U i / D
    exact (eq_div_iff hD).mpr he.symm

end SaariVerification
