import SaariVerification.PolynomialVelocitySigns

namespace SaariVerification

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def exponents (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem exponents_values (a b c : ℕ) (i : Fin 3) : exponents a b c i = ![a, b, c] i := by
  fin_cases i <;> simp [exponents]

private theorem even_of_neg_one_pow_eq_one (m : ℕ) (h : (-1 : K) ^ m = 1) : m % 2 = 0 := by
  by_contra hn
  have hOdd : Odd m := ⟨m / 2, by omega⟩
  have he : (-1 : K) ^ m = -1 := hOdd.neg_one_pow
  have hBad : (-1 : K) = 1 := he.symm.trans h
  norm_num at hBad

private theorem odd_of_neg_one_pow_eq_neg_one (m : ℕ) (h : (-1 : K) ^ m = -1) : m % 2 = 1 := by
  by_contra hn
  have hEven : Even m := ⟨m / 2, by omega⟩
  have he : (-1 : K) ^ m = 1 := hEven.neg_one_pow
  have hBad : (1 : K) = -1 := he.symm.trans h
  norm_num at hBad

private theorem mixed_support (f : MvPolynomial (Fin 3) K) (hDegree : f.totalDegree ≤ 5)
    (hx : scalePolynomialVariables ![-1, 1, -1] f = f)
    (hy : scalePolynomialVariables ![-1, -1, 1] f = f)
    (ht : scalePolynomialVariables ![-1, -1, -1] f = -f)
    (d : Fin 3 →₀ ℕ) (hd : d ∈ f.support) :
    d = exponents 1 1 1 ∨ d = exponents 3 1 1 ∨ d = exponents 1 3 1 ∨ d = exponents 1 1 3 := by
  have hc : coeff d f ≠ 0 := mem_support_iff.mp hd
  have hx' := congrArg (coeff d) hx
  have hy' := congrArg (coeff d) hy
  have ht' := congrArg (coeff d) ht
  simp only [coeff_scalePolynomialVariables_fintype, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    one_pow, mul_one, one_mul, coeff_neg] at hx' hy' ht'
  have hx'' : (-1 : K) ^ (d 0 + d 2) = 1 := by
    rw [pow_add]
    exact mul_left_cancel₀ hc (hx'.trans (mul_one _).symm)
  have hy'' : (-1 : K) ^ (d 0 + d 1) = 1 := by
    rw [pow_add]
    exact mul_left_cancel₀ hc (hy'.trans (mul_one _).symm)
  have ht'' : (-1 : K) ^ (d 0 + d 1 + d 2) = -1 := by
    rw [pow_add, pow_add]
    exact mul_left_cancel₀ hc (ht'.trans (by simp))
  have hxParity := even_of_neg_one_pow_eq_one _ hx''
  have hyParity := even_of_neg_one_pow_eq_one _ hy''
  have htParity := odd_of_neg_one_pow_eq_neg_one _ ht''
  have hSum := (le_totalDegree hd).trans hDegree
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hSum
  have hi : d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 1 ∨ d 0 = 3 ∧ d 1 = 1 ∧ d 2 = 1 ∨
      d 0 = 1 ∧ d 1 = 3 ∧ d 2 = 1 ∨ d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 3 := by omega
  have hEquality (a b c : ℕ) (h : d 0 = a ∧ d 1 = b ∧ d 2 = c) : d = exponents a b c := by
    ext i
    rw [exponents_values]
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rcases hi with h | h | h | h
  · exact Or.inl (hEquality _ _ _ h)
  · exact Or.inr (Or.inl (hEquality _ _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hEquality _ _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hEquality _ _ _ h)))

omit [CharZero K] in
private theorem eval_mixedMonomial (a b c : ℕ) (r B P Q : K) :
    eval (![B, P, Q] : Fin 3 → K) (monomial (exponents a b c) r) = r * (B ^ a * P ^ b * Q ^ c) := by
  change eval₂ (RingHom.id K) (![B, P, Q] : Fin 3 → K) _ = _
  rw [eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [exponents_values]

/-- A degree-five velocity polynomial with these two reflection symmetries
and odd time parity is a product of the three modes and a linear form in their squares. -/
theorem exists_mixed_velocity_linear_row (f : MvPolynomial (Fin 3) K) (hDegree : f.totalDegree ≤ 5)
    (hx : scalePolynomialVariables ![-1, 1, -1] f = f)
    (hy : scalePolynomialVariables ![-1, -1, 1] f = f)
    (ht : scalePolynomialVariables ![-1, -1, -1] f = -f) :
    ∃ L A B C : K, ∀ v w z : K, eval (![v, w, z] : Fin 3 → K) f = v * w * z * (L + A * v ^ 2 + B * w ^ 2 + C * z ^ 2) := by
  classical
  let e₀ := exponents 1 1 1
  let e₁ := exponents 3 1 1
  let e₂ := exponents 1 3 1
  let e₃ := exponents 1 1 3
  have h01 : e₀ ≠ e₁ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 0) h; simp [e₀, e₁, exponents_values] at h'
  have h02 : e₀ ≠ e₂ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 1) h; simp [e₀, e₂, exponents_values] at h'
  have h03 : e₀ ≠ e₃ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 2) h; simp [e₀, e₃, exponents_values] at h'
  have h12 : e₁ ≠ e₂ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 0) h; simp [e₁, e₂, exponents_values] at h'
  have h13 : e₁ ≠ e₃ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 0) h; simp [e₁, e₃, exponents_values] at h'
  have h23 : e₂ ≠ e₃ := by intro h; have h' := congrArg (fun e : Fin 3 →₀ ℕ => e 1) h; simp [e₂, e₃, exponents_values] at h'
  have he : f = monomial e₀ (coeff e₀ f) + monomial e₁ (coeff e₁ f) +
      monomial e₂ (coeff e₂ f) + monomial e₃ (coeff e₃ f) := by
    ext m
    simp only [coeff_add, coeff_monomial]
    by_cases hm₀ : m = e₀
    · subst m
      simp [h01, h02, h03, Ne.symm]
    by_cases hm₁ : m = e₁
    · subst m
      simp [h01, h12, h13, Ne.symm]
    by_cases hm₂ : m = e₂
    · subst m
      simp [h02, h12, h23, Ne.symm]
    by_cases hm₃ : m = e₃
    · subst m
      simp [h03, h13, h23, Ne.symm]
    have hz : coeff m f = 0 := by
      by_contra hne
      rcases mixed_support f hDegree hx hy ht m (mem_support_iff.mpr hne) with h | h | h | h
      · exact hm₀ h
      · exact hm₁ h
      · exact hm₂ h
      · exact hm₃ h
    simp [hz, hm₀, hm₁, hm₂, hm₃, Ne.symm]
  refine ⟨coeff e₀ f, coeff e₁ f, coeff e₂ f, coeff e₃ f, fun v w z => ?_⟩
  conv_lhs => rw [he]
  simp only [map_add, e₀, e₁, e₂, e₃, eval_mixedMonomial]
  ring

end SaariVerification
