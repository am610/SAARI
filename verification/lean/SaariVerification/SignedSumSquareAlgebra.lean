import SaariVerification.SignedSumSquarePolynomial
import Mathlib.Algebra.MvPolynomial.Monad

namespace SaariVerification

open MvPolynomial

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
variable {S : Type*} [CommRing S] [Algebra K S]

omit [Fintype σ] [DecidableEq σ] in
private theorem aeval_square_identity (p q : MvPolynomial σ K)
    (h : ∀ v : σ → K, eval (fun i => v i ^ 2) q = eval v p) (v : σ → S) :
    aeval (fun i => v i ^ 2) q = aeval v p := by
  let θ : σ → MvPolynomial σ K := fun i => X i ^ 2
  have he : bind₁ θ q = p := by
    apply MvPolynomial.funext
    intro x
    change aeval x (bind₁ θ q) = aeval x p
    rw [aeval_bind₁]
    simpa only [θ, map_pow, aeval_X] using h x
  rw [← he, aeval_bind₁]
  simp only [θ, map_pow, aeval_X]

/-- The norm polynomial in squared reciprocals can be evaluated in
any coefficient algebra using the same product identity. -/
theorem exists_signedSumNorm_square_algebra (U : K) :
    ∃ g : MvPolynomial σ K, ∀ {S : Type*} [CommRing S] [Algebra K S] (w : σ → S),
      aeval (fun i => w i ^ 2) g = signedSumNorm w (algebraMap K S U) := by
  obtain ⟨g, hg⟩ := exists_signedSumNorm_square_polynomial (σ := σ) U
  let p : MvPolynomial σ K := signedSumNorm X (C U)
  have hp (v : σ → K) : eval (fun i => v i ^ 2) g = eval v p := by
    simpa only [p, map_signedSumNorm, eval_C, Function.comp_def, eval_X] using hg v
  refine ⟨g, ?_⟩
  intro S _ _ w
  rw [aeval_square_identity p g hp w]
  have he : aeval w p = signedSumNorm (fun j => aeval w (X j)) (aeval w (C U)) :=
    map_signedSumNorm (aeval w).toRingHom X (C U)
  simpa only [aeval_C, aeval_X] using he

theorem exists_signedSumNormDerivative_square_algebra (U : K) :
    ∃ g : MvPolynomial σ K, ∀ {S : Type*} [CommRing S] [Algebra K S] (w : σ → S),
      aeval (fun i => w i ^ 2) g = signedSumNormDerivative w (algebraMap K S U) := by
  obtain ⟨g, hg⟩ := exists_signedSumNormDerivative_square_polynomial (σ := σ) U
  let p : MvPolynomial σ K := signedSumNormDerivative X (C U)
  have hp (v : σ → K) : eval (fun i => v i ^ 2) g = eval v p := by
    simpa only [p, map_signedSumNormDerivative, eval_C, Function.comp_def, eval_X] using hg v
  refine ⟨g, ?_⟩
  intro S _ _ w
  rw [aeval_square_identity p g hp w]
  have he : aeval w p = signedSumNormDerivative (fun j => aeval w (X j)) (aeval w (C U)) :=
    map_signedSumNormDerivative (aeval w).toRingHom X (C U)
  simpa only [aeval_C, aeval_X] using he

theorem exists_signedSumRecoveryNumerator_square_algebra (U : K) (i : σ) :
    ∃ g : MvPolynomial σ K, ∀ {S : Type*} [CommRing S] [Algebra K S] (w : σ → S),
      aeval (fun j => w j ^ 2) g = signedSumRecoveryNumerator w (algebraMap K S U) i := by
  obtain ⟨g, hg⟩ := exists_signedSumRecoveryNumerator_square_polynomial U i
  let p : MvPolynomial σ K := signedSumRecoveryNumerator X (C U) i
  have hp (v : σ → K) : eval (fun j => v j ^ 2) g = eval v p := by
    simpa only [p, map_signedSumRecoveryNumerator, eval_C, Function.comp_def, eval_X] using hg v
  refine ⟨g, ?_⟩
  intro S _ _ w
  rw [aeval_square_identity p g hp w]
  have he : aeval w p = signedSumRecoveryNumerator (fun j => aeval w (X j)) (aeval w (C U)) i :=
    map_signedSumRecoveryNumerator (aeval w).toRingHom X (C U) i
  simpa only [aeval_C, aeval_X] using he

end SaariVerification
