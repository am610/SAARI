import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic
import SaariVerification.SignedSumSquareAlgebra
import SaariVerification.SignedSumNormRecovery

namespace SaariVerification

open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Polynomial equations for the sum of signed square roots and for
recovering each root at a simple zero. -/
structure SignedSumSquareModel (ι : Type) [Fintype ι] [DecidableEq ι] (U : ℂ) where
  norm : MvPolynomial ι ℂ
  derivative : MvPolynomial ι ℂ
  numerator : ι → MvPolynomial ι ℂ
  norm_eval : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (w : ι → A),
    MvPolynomial.aeval (fun i => w i ^ 2) norm = signedSumNorm w (algebraMap ℂ A U)
  derivative_eval : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (w : ι → A),
    MvPolynomial.aeval (fun i => w i ^ 2) derivative = signedSumNormDerivative w (algebraMap ℂ A U)
  numerator_eval : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (w : ι → A) (i : ι),
    MvPolynomial.aeval (fun j => w j ^ 2) (numerator i) = signedSumRecoveryNumerator w (algebraMap ℂ A U) i

theorem signedSumSquareModel_nonempty (U : ℂ) : Nonempty (SignedSumSquareModel ι U) := by
  classical
  obtain ⟨n, hn⟩ := exists_signedSumNorm_square_algebra (σ := ι) U
  obtain ⟨d, hd⟩ := exists_signedSumNormDerivative_square_algebra (σ := ι) U
  have h (i : ι) := exists_signedSumRecoveryNumerator_square_algebra U i
  choose m hm using h
  exact ⟨⟨n, d, m, @hn, @hd, fun {_} _ _ w i => hm i w⟩⟩

namespace SignedSumSquareModel

variable {U : ℂ} (M : SignedSumSquareModel ι U)
variable {K : Type} [Field K] [Algebra ℂ K]

noncomputable def recover (s : ι → K) (i : ι) : K :=
  MvPolynomial.aeval s (M.numerator i) / MvPolynomial.aeval s M.derivative

/-- The recovery formulas give roots in the original field. An algebraic
closure supplies auxiliary roots for verifying the polynomial identities. -/
theorem recover_sq_and_sum (s : ι → K) (hN : MvPolynomial.aeval s M.norm = 0)
    (hD : MvPolynomial.aeval s M.derivative ≠ 0) :
    (∀ i, M.recover s i ^ 2 = s i) ∧ (∑ i, M.recover s i) = algebraMap ℂ K U := by
  classical
  let E := AlgebraicClosure K
  let e : K →ₐ[ℂ] E := IsScalarTower.toAlgHom ℂ K E
  have hs (i : ι) : ∃ z : E, z ^ 2 = e (s i) := IsAlgClosed.exists_pow_nat_eq (e (s i)) (by decide)
  choose w hw using hs
  have he (p : MvPolynomial ι ℂ) : e (MvPolynomial.aeval s p) = MvPolynomial.aeval (fun i => w i ^ 2) p := by
    rw [MvPolynomial.comp_aeval_apply]
    simp only [hw]
  let T := algebraMap ℂ E U
  let D := signedSumNormDerivative w T
  have hNorm : signedSumNorm w T = 0 := by
    rw [← M.norm_eval w, ← he, hN, map_zero]
  have hDeriv : e (MvPolynomial.aeval s M.derivative) = D := (he _).trans (M.derivative_eval w)
  have hD' : D ≠ 0 := hDeriv ▸ (map_ne_zero_iff e e.injective).mpr hD
  have hRec (i : ι) : e (M.recover s i) = signedSumRecoveryNumerator w T i / D := by
    rw [recover, map_div₀, hDeriv, he, M.numerator_eval]
  constructor
  · intro i
    apply e.injective
    rw [map_pow]
    change e (M.recover s i) ^ 2 = e (s i)
    rw [hRec, ← hw, div_pow, signedSumRecoveryNumerator_sq w T i hNorm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hD')
  · apply e.injective
    rw [map_sum]
    change (∑ i, e (M.recover s i)) = e (algebraMap ℂ K U)
    simp only [hRec]
    rw [← Finset.sum_div, signedSumRecoveryNumerators_sum w T hNorm, mul_div_cancel_right₀ _ hD']
    exact (e.commutes U).symm

theorem recover_eq_of_sum (w : ι → K) (h : (∑ i, w i) = algebraMap ℂ K U)
    (hD : MvPolynomial.aeval (fun i => w i ^ 2) M.derivative ≠ 0) (i : ι) :
    M.recover (fun j => w j ^ 2) i = w i := by
  have he := signedSumRecoveryNumerator_at_sum w i
  rw [h] at he
  unfold recover
  rw [M.numerator_eval, he, ← M.derivative_eval, mul_div_cancel_right₀ _ hD]

end SignedSumSquareModel
end SaariVerification
