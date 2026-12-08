import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
Scaling all variables multiplies each monomial coefficient by the
corresponding power of the scale. A scaling identity at two therefore
certifies homogeneity over the complex numbers.
-/
namespace SaariVerification

open scoped BigOperators

noncomputable section

variable {σ : Type*} {R : Type*} [CommSemiring R]

/-- Substitute a common scalar multiple of each polynomial variable. -/
def scalePolynomial (c : R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)

private theorem scalePolynomial_monomial (c : R) (d : σ →₀ ℕ) (r : R) :
    scalePolynomial c (MvPolynomial.monomial d r) = MvPolynomial.C (c ^ d.degree) *
      MvPolynomial.monomial d r := by
  rw [scalePolynomial, MvPolynomial.aeval_monomial]
  simp_rw [mul_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [← MvPolynomial.C_pow, Finsupp.degree, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.monomial_eq]
  simp only [Finsupp.prod]
  exact mul_left_comm _ _ _

theorem coeff_scalePolynomial (c : R) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (scalePolynomial c p).coeff d = c ^ d.degree * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    rw [scalePolynomial_monomial, MvPolynomial.coeff_C_mul]
    by_cases h : e = d
    · subst e
      simp only [MvPolynomial.coeff_monomial, if_pos rfl]
    · simp [MvPolynomial.coeff_monomial, h, Ne.symm h]
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- Scaling the variables by two and obtaining the factor `2^n`
    certifies homogeneity of degree `n` in characteristic zero. -/
theorem isHomogeneous_of_scalePolynomial_two [IsDomain R] [CharZero R] (p : MvPolynomial σ R) (n : ℕ)
    (h : scalePolynomial 2 p = MvPolynomial.C ((2 : R) ^ n) * p) :
    p.IsHomogeneous n := by
  intro d hd
  have he := congrArg (MvPolynomial.coeff d) h
  simp only [coeff_scalePolynomial, MvPolynomial.coeff_C_mul] at he
  have he' : (2 : R) ^ d.degree = (2 : R) ^ n := mul_right_cancel₀ hd he
  have hn : (2 : ℕ) ^ d.degree = 2 ^ n := by exact_mod_cast he'
  have hdeg := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hn
  change Finsupp.weight (fun _ : σ => (1 : ℕ)) d = n
  rwa [← Finsupp.degree_eq_weight_one]

end
end SaariVerification
