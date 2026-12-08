import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace SaariVerification

open MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [CommRing K]

/-- Scale each velocity variable by a fixed scalar. -/
noncomputable def scalePolynomialVariables (s : σ → K) : MvPolynomial σ K →+* MvPolynomial σ K :=
  eval₂Hom C (fun i => C (s i) * X i)

theorem eval_scalePolynomialVariables (s v : σ → K) (f : MvPolynomial σ K) :
    eval v (scalePolynomialVariables s f) = eval (fun i => s i * v i) f := by
  rw [scalePolynomialVariables, map_eval₂Hom]
  have hc : (eval v).comp (C : K →+* MvPolynomial σ K) = RingHom.id K := RingHom.ext fun r => eval_C r
  rw [hc]
  have hv : (fun i => eval v (C (s i) * X i)) = fun i => s i * v i := by
    funext i
    simp only [map_mul, eval_C, eval_X]
  exact congrArg (fun g : σ → K => eval₂Hom (RingHom.id K) g f) hv

private theorem scalePolynomialVariables_monomial (s : σ → K) (m : σ →₀ ℕ) (r : K) :
    scalePolynomialVariables s (monomial m r) = monomial m (r * m.prod (fun i n => s i ^ n)) := by
  classical
  simp only [scalePolynomialVariables, eval₂Hom_monomial]
  have h : (m.prod fun i n => (C (s i) * X i) ^ n : MvPolynomial σ K) =
      C (m.prod (fun i n => s i ^ n)) * monomial m 1 := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← RingHom.map_pow, ← map_prod, prod_X_pow_eq_monomial]
  rw [h, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem coeff_scalePolynomialVariables (s : σ → K) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (scalePolynomialVariables s f) = coeff m f * m.prod (fun i n => s i ^ n) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m' r =>
    rw [scalePolynomialVariables_monomial, coeff_monomial, coeff_monomial]
    split_ifs with hm
    · subst m'
      rfl
    · rw [zero_mul]
  | add f g hf hg =>
    rw [map_add, coeff_add, coeff_add, hf, hg, add_mul]

theorem coeff_scalePolynomialVariables_fintype [Fintype σ] (s : σ → K) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (scalePolynomialVariables s f) = coeff m f * ∏ i, s i ^ m i := by
  classical
  rw [coeff_scalePolynomialVariables]
  apply congrArg (coeff m f * ·)
  unfold Finsupp.prod
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ h
  rw [Finsupp.not_mem_support_iff.mp h]
  exact pow_zero _

end SaariVerification
