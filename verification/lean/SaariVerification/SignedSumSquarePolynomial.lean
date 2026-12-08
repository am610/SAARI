import SaariVerification.PolynomialSquareSubstitution
import SaariVerification.SignedSumRecovery

namespace SaariVerification

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]

private theorem exists_square_polynomial_of_eval_signChange (f : MvPolynomial σ K)
    (h : ∀ (ε : σ → Bool) (v : σ → K), eval (signChange ε v) f = eval v f) :
    ∃ g : MvPolynomial σ K, ∀ x : σ → K, eval x f = eval (fun i => x i ^ 2) g := by
  apply exists_polynomial_in_squares
  intro i
  apply MvPolynomial.funext
  intro x
  rw [eval_scalePolynomialVariables]
  have hs : (fun j => (if j = i then (-1 : K) else 1) * x j) = signChange (fun j => decide (j = i)) x := by
    funext j
    by_cases hj : j = i <;> simp [hj, signChange]
  rw [hs, h]

theorem exists_signedSumNorm_square_polynomial (U : K) :
    ∃ g : MvPolynomial σ K, ∀ w : σ → K, eval (fun i => w i ^ 2) g = signedSumNorm w U := by
  let f : MvPolynomial σ K := signedSumNorm X (C U)
  have he (w : σ → K) : eval w f = signedSumNorm w U := by
    simp only [f, map_signedSumNorm, eval_C, Function.comp_def, eval_X]
  obtain ⟨g, hg⟩ := exists_square_polynomial_of_eval_signChange f
    (fun ε v => by rw [he, he, signedSumNorm_signChange])
  exact ⟨g, fun w => (hg w).symm.trans (he w)⟩

theorem exists_signedSumNormDerivative_square_polynomial (U : K) :
    ∃ g : MvPolynomial σ K, ∀ w : σ → K, eval (fun i => w i ^ 2) g = signedSumNormDerivative w U := by
  let f : MvPolynomial σ K := signedSumNormDerivative X (C U)
  have he (w : σ → K) : eval w f = signedSumNormDerivative w U := by
    simp only [f, map_signedSumNormDerivative, eval_C, Function.comp_def, eval_X]
  obtain ⟨g, hg⟩ := exists_square_polynomial_of_eval_signChange f
    (fun ε v => by rw [he, he, signedSumNormDerivative_signChange])
  exact ⟨g, fun w => (hg w).symm.trans (he w)⟩

theorem exists_signedSumRecoveryNumerator_square_polynomial (U : K) (i : σ) :
    ∃ g : MvPolynomial σ K, ∀ w : σ → K, eval (fun j => w j ^ 2) g = signedSumRecoveryNumerator w U i := by
  let f : MvPolynomial σ K := signedSumRecoveryNumerator X (C U) i
  have he (w : σ → K) : eval w f = signedSumRecoveryNumerator w U i := by
    simp only [f, map_signedSumRecoveryNumerator, eval_C, Function.comp_def, eval_X]
  obtain ⟨g, hg⟩ := exists_square_polynomial_of_eval_signChange f
    (fun ε v => by rw [he, he, signedSumRecoveryNumerator_signChange])
  exact ⟨g, fun w => (hg w).symm.trans (he w)⟩

end SaariVerification
