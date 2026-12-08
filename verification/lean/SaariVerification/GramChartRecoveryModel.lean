import SaariVerification.GramChartNorm
import SaariVerification.SignedSumSquareModel

namespace SaariVerification

open scoped BigOperators

/-- A polynomial after substitution of the six squared reciprocals
and clearing a common denominator in the Gram chart. -/
structure GramChartNumerator (S : ℝ) (g : MvPolynomial (Fin 6) ℂ) where
  polynomial : ChartPolynomials
  power : ℕ
  evaluate : ∀ {K : Type} [Field K] [Algebra ℂ K] (x : Fin 4 → K) (s : Fin 6 → K),
    (∀ i, MvPolynomial.aeval x (chartNumerators S i) ≠ 0) →
    (∀ i, s i * MvPolynomial.aeval x (chartNumerators S i) = MvPolynomial.aeval x chartDenominator) →
    MvPolynomial.aeval x polynomial = (MvPolynomial.aeval x (chartLengthProduct S)) ^ power * MvPolynomial.aeval s g

theorem gramChartNumerator_nonempty (S : ℝ) (g : MvPolynomial (Fin 6) ℂ) :
    Nonempty (GramChartNumerator S g) := by
  obtain ⟨n, p, hp⟩ := gramChart_polynomial_numerator S g
  exact ⟨⟨p, n, @hp⟩⟩

structure GramChartRecoveryModel (S U : ℝ) where
  model : SignedSumSquareModel (Fin 6) (U : ℂ)
  norm : GramChartNumerator S model.norm
  derivative : GramChartNumerator S model.derivative
  numerator : (i : Fin 6) → GramChartNumerator S (model.numerator i)

theorem gramChartRecoveryModel_nonempty (S U : ℝ) : Nonempty (GramChartRecoveryModel S U) := by
  classical
  obtain ⟨m⟩ := signedSumSquareModel_nonempty (ι := Fin 6) (U : ℂ)
  exact ⟨⟨m, Classical.choice (gramChartNumerator_nonempty S m.norm),
    Classical.choice (gramChartNumerator_nonempty S m.derivative),
    fun i => Classical.choice (gramChartNumerator_nonempty S (m.numerator i))⟩⟩

namespace GramChartRecoveryModel

variable {S U : ℝ} (M : GramChartRecoveryModel S U)
variable {K : Type} [Field K] [Algebra ℂ K]

noncomputable def lengthNumerator (i : Fin 6) : ChartPolynomials :=
  M.derivative.polynomial * chartLengthProduct S ^ (M.numerator i).power

noncomputable def lengthDenominator (i : Fin 6) : ChartPolynomials :=
  (M.numerator i).polynomial * chartLengthProduct S ^ M.derivative.power

/-- Clear the chart denominators on the locus where the norm has a
simple zero. Every signed length is a rational function in the Gram coordinates. -/
theorem recover_lengths (x : Fin 4 → K)
    (hH : MvPolynomial.aeval x chartDenominator ≠ 0)
    (hN : ∀ i, MvPolynomial.aeval x (chartNumerators S i) ≠ 0)
    (hNorm : MvPolynomial.aeval x M.norm.polynomial = 0)
    (hDeriv : MvPolynomial.aeval x M.derivative.polynomial ≠ 0) :
    ∃ w : Fin 6 → K, (∑ i, w i) = algebraMap ℂ K (U : ℂ) ∧
      (∀ i, w i ^ 2 * MvPolynomial.aeval x (chartNumerators S i) = MvPolynomial.aeval x chartDenominator) ∧
      ∀ i, MvPolynomial.aeval x (M.lengthDenominator i) ≠ 0 ∧
        (w i)⁻¹ = MvPolynomial.aeval x (M.lengthNumerator i) / MvPolynomial.aeval x (M.lengthDenominator i) := by
  let s (i : Fin 6) := MvPolynomial.aeval x chartDenominator / MvPolynomial.aeval x (chartNumerators S i)
  let p := MvPolynomial.aeval x (chartLengthProduct S)
  let e : ChartPolynomials →ₐ[ℂ] K := MvPolynomial.aeval x
  let f : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] K := MvPolynomial.aeval s
  have hp : p ≠ 0 := by
    dsimp only [p, chartLengthProduct]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hN i)
  have hs (i : Fin 6) : s i * e (chartNumerators S i) = e chartDenominator := div_mul_cancel₀ _ (hN i)
  have hEq : e M.norm.polynomial = p ^ M.norm.power * f M.model.norm := M.norm.evaluate x s hN hs
  have hDeq : e M.derivative.polynomial = p ^ M.derivative.power * f M.model.derivative :=
    M.derivative.evaluate x s hN hs
  have hMeq (i : Fin 6) : e (M.numerator i).polynomial = p ^ (M.numerator i).power * f (M.model.numerator i) :=
    (M.numerator i).evaluate x s hN hs
  have hz : f M.model.norm = 0 := (mul_eq_zero.mp (hEq.symm.trans hNorm)).resolve_left (pow_ne_zero _ hp)
  have hD : f M.model.derivative ≠ 0 := fun hz => hDeriv (by rw [hDeq, hz, mul_zero])
  let w := M.model.recover s
  have hw := M.model.recover_sq_and_sum s hz hD
  refine ⟨w, hw.2, fun i => (congrArg (· * e (chartNumerators S i)) (hw.1 i)).trans (hs i), ?_⟩
  intro i
  have hi : w i ≠ 0 := by
    intro he
    have hwi : w i ^ 2 = s i := hw.1 i
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hwi
    exact (div_ne_zero hH (hN i)) hwi.symm
  have hm : f (M.model.numerator i) ≠ 0 := fun hz => hi (by
    change f (M.model.numerator i) / f M.model.derivative = 0
    rw [hz, zero_div])
  have hNum : e (M.lengthNumerator i) = (p ^ M.derivative.power * f M.model.derivative) * p ^ (M.numerator i).power := by
    rw [lengthNumerator, map_mul, map_pow, hDeq]
  have hDen : e (M.lengthDenominator i) = (p ^ (M.numerator i).power * f (M.model.numerator i)) * p ^ M.derivative.power := by
    rw [lengthDenominator, map_mul, map_pow, hMeq]
  refine ⟨hDen.symm ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) hm) (pow_ne_zero _ hp), ?_⟩
  change (f (M.model.numerator i) / f M.model.derivative)⁻¹ = e (M.lengthNumerator i) / e (M.lengthDenominator i)
  rw [hNum, hDen, inv_div]
  field_simp [hp, hm]
  ring

end GramChartRecoveryModel
end SaariVerification
