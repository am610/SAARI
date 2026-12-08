import SaariVerification.PolynomialFlow
import SaariVerification.TransverseTaylorSeries

namespace SaariVerification

open MvPolynomial
open scoped PowerSeries

noncomputable section

variable {ι : Type*}

/-- The coordinate series of a formal solution to a polynomial vector
field, obtained by evaluating normalized Lie derivatives. -/
def polynomialTaylorFlow (V : ι → PhasePolynomial ι) (s : ι → ℂ) (i : ι) : ℂ⟦X⟧ :=
  derivationTaylor (aeval s) (lieDerivative V) (X i)

theorem polynomialTaylorFlow_eval (V : ι → PhasePolynomial ι) (s : ι → ℂ) :
    aeval (polynomialTaylorFlow V s) = derivationTaylor (aeval s) (lieDerivative V) := by
  apply MvPolynomial.algHom_ext
  intro i
  exact aeval_X _ _

theorem polynomialTaylorFlow_constantCoeff (V : ι → PhasePolynomial ι) (s : ι → ℂ) (i : ι) :
    PowerSeries.constantCoeff ℂ (polynomialTaylorFlow V s i) = s i := by
  rw [polynomialTaylorFlow, derivationTaylor_constantCoeff, aeval_X]

/-- The order-n coefficient of the evaluated polynomial is its Lie jet
divided by n factorial, including for polynomial observables. -/
theorem polynomialTaylorFlow_coeff (V : ι → PhasePolynomial ι) (s : ι → ℂ)
    (p : PhasePolynomial ι) (n : ℕ) :
    PowerSeries.coeff ℂ n (aeval (polynomialTaylorFlow V s) p) =
      aeval s (lieJet V p n) / (n.factorial : ℂ) := by
  rw [polynomialTaylorFlow_eval, derivationTaylor_coeff]
  rfl

theorem polynomialTaylorFlow_derivative (V : ι → PhasePolynomial ι) (s : ι → ℂ) (i : ι) :
    PowerSeries.derivative ℂ (polynomialTaylorFlow V s i) = aeval (polynomialTaylorFlow V s) (V i) := by
  rw [polynomialTaylorFlow_eval, polynomialTaylorFlow, derivationTaylor_derivative, lieDerivative_X]

/-- The coordinate recursion used by the Taylor coefficient calculation. -/
theorem polynomialTaylorFlow_coeff_succ (V : ι → PhasePolynomial ι) (s : ι → ℂ) (i : ι) (n : ℕ) :
    PowerSeries.coeff ℂ (n + 1) (polynomialTaylorFlow V s i) =
      PowerSeries.coeff ℂ n (aeval (polynomialTaylorFlow V s) (V i)) / ((n : ℂ) + 1) := by
  have h := congrArg (PowerSeries.coeff ℂ n) (polynomialTaylorFlow_derivative V s i)
  rw [PowerSeries.coeff_derivative] at h
  have hn : (n : ℂ) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (eq_div_iff hn).mpr h

end

end SaariVerification
