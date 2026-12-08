import SaariVerification.PolynomialVelocitySigns

namespace SaariVerification

open MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]

private theorem exponent_even_of_sign_invariance (f : MvPolynomial σ K)
    (hSign : ∀ i : σ, scalePolynomialVariables (fun j => if j = i then -1 else 1) f = f)
    (m : σ →₀ ℕ) (hm : m ∈ f.support) (i : σ) : Even (m i) := by
  have hc : coeff m f ≠ 0 := mem_support_iff.mp hm
  have h := congrArg (coeff m) (hSign i)
  rw [coeff_scalePolynomialVariables_fintype] at h
  have hProduct : (∏ j : σ, (if j = i then (-1 : K) else 1) ^ m j) = (-1 : K) ^ m i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hProduct] at h
  have hEven : (-1 : K) ^ m i = 1 := mul_left_cancel₀ hc (h.trans (mul_one _).symm)
  rcases Nat.even_or_odd (m i) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hEven
    norm_num at hEven

/-- A polynomial invariant under the independent coordinate sign
changes factors through coordinatewise squaring. -/
theorem exists_polynomial_in_squares (f : MvPolynomial σ K)
    (hSign : ∀ i : σ, scalePolynomialVariables (fun j => if j = i then -1 else 1) f = f) :
    ∃ g : MvPolynomial σ K, ∀ x : σ → K, eval x f = eval (fun i => x i ^ 2) g := by
  let half (m : σ →₀ ℕ) := m.mapRange (fun d => d / 2) rfl
  let g := ∑ m ∈ f.support, monomial (half m) (coeff m f)
  refine ⟨g, fun x => ?_⟩
  conv_lhs => rw [f.as_sum]
  simp only [g, map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Finset.prod_congr rfl
  intro i _
  have hEven := exponent_even_of_sign_invariance f hSign m hm i
  have hExponent : 2 * (m i / 2) = m i := by
    obtain ⟨k, hk⟩ := hEven
    omega
  rw [← pow_mul]
  change x i ^ m i = x i ^ (2 * (m i / 2))
  rw [hExponent]

end SaariVerification
