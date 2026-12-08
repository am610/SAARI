import SaariVerification.PolynomialSylvesterRemainder

namespace SaariVerification

open scoped BigOperators

variable {R I : Type*} [CommMonoid R] [Fintype I]

/-- Evaluate the monomial specified by a finite list of factor exponents. -/
def factorPowerProduct (f : I → R) (e : I → ℕ) : R := ∏ j, f j ^ e j

theorem factorPowerProduct_mul (f : I → R) (e g : I → ℕ) :
    factorPowerProduct f e * factorPowerProduct f g = factorPowerProduct f (fun j => e j + g j) := by
  simp only [factorPowerProduct, pow_add, Finset.prod_mul_distrib]

theorem factorPowerProduct_pow (f : I → R) (e : I → ℕ) (n : ℕ) :
    factorPowerProduct f e ^ n = factorPowerProduct f (fun j => e j * n) := by
  simp only [factorPowerProduct, ← Finset.prod_pow, pow_mul]

private theorem factorPowerProduct_prod {J : Type*} (s : Finset J) (f : I → R) (e : J → I → ℕ) :
    (∏ i ∈ s, factorPowerProduct f (e i)) = factorPowerProduct f (fun j => ∑ i ∈ s, e i j) := by
  unfold factorPowerProduct
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun j _ => Finset.prod_pow_eq_pow_sum s (fun i => e i j) (f j))

/-- To compare chains of factored polynomials, compare the scalar units
and the sum of the exponents of each factor. -/
theorem determinant_eq_of_factored_chain {S : Type*} [CommRing S] [IsDomain S]
    (A B D : ℕ → S) (n : ℕ) (w : S) (f : I → S)
    (a b : ℕ → S) (e g : ℕ → I → ℕ) (c : S) (v : I → ℕ)
    (hStep : ∀ i < n, A i * D i = B i * D (i + 1)) (hA : ∀ i < n, A i ≠ 0)
    (hTail : D n = 1)
    (hLeft : ∀ i < n, A i = a i * factorPowerProduct f (e i))
    (hRight : ∀ i < n, B i = b i * factorPowerProduct f (g i))
    (hW : w = c * factorPowerProduct f v)
    (hUnit : (∏ i ∈ Finset.range n, a i) * c = ∏ i ∈ Finset.range n, b i)
    (hCounts : ∀ j, (∑ i ∈ Finset.range n, e i j) + v j = ∑ i ∈ Finset.range n, g i j) : D 0 = w := by
  apply determinant_eq_of_chain_product A B D n w hStep hA
  rw [hTail, mul_one, hW]
  have hL : (∏ i ∈ Finset.range n, A i) = ∏ i ∈ Finset.range n, a i * factorPowerProduct f (e i) :=
    Finset.prod_congr rfl (fun i hi => hLeft i (Finset.mem_range.mp hi))
  have hR : (∏ i ∈ Finset.range n, B i) = ∏ i ∈ Finset.range n, b i * factorPowerProduct f (g i) :=
    Finset.prod_congr rfl (fun i hi => hRight i (Finset.mem_range.mp hi))
  rw [hL, hR, Finset.prod_mul_distrib, Finset.prod_mul_distrib, factorPowerProduct_prod, factorPowerProduct_prod]
  calc
    _ = ((∏ i ∈ Finset.range n, a i) * c) *
        (factorPowerProduct f (fun j => ∑ i ∈ Finset.range n, e i j) * factorPowerProduct f v) := by ac_rfl
    _ = _ := by rw [hUnit, factorPowerProduct_mul, funext hCounts]

/-- Assemble the determinant from factorizations of the individual
pseudo-remainder scales, contents, and leading coefficients. -/
theorem determinant_eq_of_factored_scaled_steps {S : Type*} [CommRing S] [IsDomain S]
    (scale content leading D : ℕ → S) (degree gap : ℕ → ℕ) (n : ℕ) (w : S) (f : I → S)
    (a b c : ℕ → S) (e g k : ℕ → I → ℕ) (unit : S) (v : I → ℕ)
    (hStep : ∀ i < n, scale i ^ degree i * D i = content i ^ degree i * D (i + 1) * leading i ^ gap i)
    (hScale : ∀ i < n, scale i ≠ 0) (hTail : D n = 1)
    (hA : ∀ i < n, scale i = a i * factorPowerProduct f (e i))
    (hB : ∀ i < n, content i = b i * factorPowerProduct f (g i))
    (hC : ∀ i < n, leading i = c i * factorPowerProduct f (k i))
    (hW : w = unit * factorPowerProduct f v)
    (hUnit : (∏ i ∈ Finset.range n, a i ^ degree i) * unit =
      ∏ i ∈ Finset.range n, b i ^ degree i * c i ^ gap i)
    (hCounts : ∀ j, (∑ i ∈ Finset.range n, e i j * degree i) + v j =
      ∑ i ∈ Finset.range n, (g i j * degree i + k i j * gap i)) : D 0 = w := by
  refine determinant_eq_of_factored_chain (fun i => scale i ^ degree i)
    (fun i => content i ^ degree i * leading i ^ gap i) D n w f
    (fun i => a i ^ degree i) (fun i => b i ^ degree i * c i ^ gap i)
    (fun i j => e i j * degree i) (fun i j => g i j * degree i + k i j * gap i)
    unit v ?_ (fun i hi => pow_ne_zero _ (hScale i hi)) hTail ?_ ?_ hW hUnit hCounts
  · intro i hi
    exact (hStep i hi).trans (by ac_rfl)
  · intro i hi
    dsimp only
    rw [hA i hi, mul_pow, factorPowerProduct_pow]
  · intro i hi
    dsimp only
    rw [hB i hi, hC i hi, mul_pow, mul_pow, factorPowerProduct_pow, factorPowerProduct_pow,
      ← factorPowerProduct_mul]
    ac_rfl

end SaariVerification
