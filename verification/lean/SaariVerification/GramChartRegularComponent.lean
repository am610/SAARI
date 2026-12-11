import SaariVerification.GramChartNorm
import SaariVerification.RegularPrincipalComponent
import SaariVerification.SignedSumLevelDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace SaariVerification

open Filter Topology
open scoped BigOperators

private theorem gramChart_eval_differentiableAt (x : ℝ → Fin 4 → ℂ)
    (hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0) (p : ChartPolynomials) :
    DifferentiableAt ℝ (fun t => MvPolynomial.aeval (x t) p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    change DifferentiableAt ℝ (fun _ : ℝ => a) 0
    exact differentiableAt_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hx i)

/-- A nonzero derivative of the Gram polynomial along one curve gives
uniqueness of its algebraic component at the starting point. -/
theorem gramChart_principal_minimalPrimes_unique (x : ℝ → Fin 4 → ℂ)
    (hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0) (p : ChartPolynomials)
    (hp : MvPolynomial.aeval (x 0) p = 0)
    (hd : deriv (fun t => MvPolynomial.aeval (x t) p) 0 ≠ 0)
    {P Q : Ideal ChartPolynomials} (hP : P ∈ (Ideal.span {p}).minimalPrimes)
    (hQ : Q ∈ (Ideal.span {p}).minimalPrimes)
    (hPe : P ≤ RingHom.ker (MvPolynomial.aeval (x 0)).toRingHom)
    (hQe : Q ≤ RingHom.ker (MvPolynomial.aeval (x 0)).toRingHom) : P = Q := by
  let e : ChartPolynomials →ₐ[ℂ] ℂ := MvPolynomial.aeval (x 0)
  let δ (q : ChartPolynomials) : ℂ := deriv (fun t => MvPolynomial.aeval (x t) q) 0
  have hZero : δ 0 = 0 := by simp [δ]
  have hMul (a b : ChartPolynomials) : δ (a * b) = e a * δ b + e b * δ a := by
    simp only [δ, e, map_mul]
    rw [deriv_mul (gramChart_eval_differentiableAt x hx a) (gramChart_eval_differentiableAt x hx b)]
    ring
  exact principal_minimalPrimes_unique_of_direction e.toRingHom δ hZero hMul p hp hd hP hQ hPe hQe

/-- A cleared norm numerator has nonzero derivative when its real
potential factor has nonzero derivative and the chart denominator stays nonzero. -/
theorem gramChart_norm_regular_of_eventual_scaling (S : ℝ) (n : ℕ) (p : ChartPolynomials)
    (x : ℝ → Fin 4 → ℂ) (w : ℝ → Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) 0) (hpos : ∀ i, 0 < w 0 i) (hv : (∑ i, v i) ≠ 0)
    (hn : ∀ i, MvPolynomial.aeval (x 0) (chartNumerators S i) ≠ 0)
    (hEq : (fun t => MvPolynomial.aeval (x t) p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (MvPolynomial.aeval (x t) (chartLengthProduct S)) ^ n *
        ((signedSumNorm (w t) (∑ i, w 0 i) : ℝ) : ℂ)) :
    MvPolynomial.aeval (x 0) p = 0 ∧ deriv (fun t => MvPolynomial.aeval (x t) p) 0 ≠ 0 := by
  let U := ∑ i, w 0 i
  let A (t : ℝ) := (MvPolynomial.aeval (x t) (chartLengthProduct S)) ^ n
  let B (t : ℝ) := ((signedSumNorm (w t) U : ℝ) : ℂ)
  have hB₀ : B 0 = 0 := by
    change (↑(signedSumNorm (w 0) U) : ℂ) = 0
    have hz : signedSumNorm (w 0) U = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin 6 => false))
      simp [signedSum, U]
    rw [hz, Complex.ofReal_zero]
  have hA₀ : A 0 ≠ 0 := by
    apply pow_ne_zero
    rw [chartLengthProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hADeriv : DifferentiableAt ℝ A 0 := (gramChart_eval_differentiableAt x hx (chartLengthProduct S)).pow n
  obtain ⟨b, hb, hBDeriv⟩ := signedSumNorm_nonzero_derivative w v hw hpos hv
  have hB : HasDerivAt B (b : ℂ) 0 := hBDeriv.ofReal_comp
  have hD : HasDerivAt (fun t => A t * B t) (A 0 * (b : ℂ)) 0 := by
    simpa only [hB₀, mul_zero, zero_add] using hADeriv.hasDerivAt.mul hB
  constructor
  · exact hEq.self_of_nhds.trans (by
      change A 0 * B 0 = 0
      rw [hB₀, mul_zero])
  · rw [(hD.congr_of_eventuallyEq hEq).deriv]
    exact mul_ne_zero hA₀ (Complex.ofReal_ne_zero.mpr hb)

/-- The Gram numerator is regular wherever the positive reciprocal
sum has a nonzero derivative along a curve in the Gram chart. -/
theorem gramChart_signedSumNorm_regular (S : ℝ) (x : ℝ → Fin 4 → ℂ) (w : ℝ → Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) 0) (hpos : ∀ i, 0 < w 0 i) (hv : (∑ i, v i) ≠ 0)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, MvPolynomial.aeval (x t) (chartNumerators S i) ≠ 0)
    (hChart : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (w t i : ℂ) ^ 2 * MvPolynomial.aeval (x t) (chartNumerators S i) =
      MvPolynomial.aeval (x t) chartDenominator) :
    let U := ∑ i, w 0 i
    ∃ n : ℕ, ∃ p : ChartPolynomials,
      MvPolynomial.aeval (x 0) p = 0 ∧ deriv (fun t => MvPolynomial.aeval (x t) p) 0 ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra ℂ E] (y : Fin 4 → E) (z : Fin 6 → E),
        (∀ i, MvPolynomial.aeval y (chartNumerators S i) ≠ 0) →
        (∀ i, z i ^ 2 * MvPolynomial.aeval y (chartNumerators S i) = MvPolynomial.aeval y chartDenominator) →
        MvPolynomial.aeval y p = (MvPolynomial.aeval y (chartLengthProduct S)) ^ n *
          signedSumNorm z (algebraMap ℂ E (U : ℂ)) := by
  intro U
  obtain ⟨n, p, hp⟩ := gramChart_signedSumNorm_numerator S U
  let A (t : ℝ) := (MvPolynomial.aeval (x t) (chartLengthProduct S)) ^ n
  let B (t : ℝ) := ((signedSumNorm (w t) U : ℝ) : ℂ)
  have hEq : (fun t => MvPolynomial.aeval (x t) p) =ᶠ[𝓝 (0 : ℝ)] fun t => A t * B t := by
    filter_upwards [hn, hChart] with t htN htC
    rw [hp (x t) (fun i => (w t i : ℂ)) htN htC]
    have h := map_signedSumNorm Complex.ofRealHom (w t) U
    change A t * signedSumNorm (fun i => (w t i : ℂ)) (U : ℂ) = A t * B t
    exact congrArg (A t * ·) h.symm
  obtain ⟨hp₀, hdp⟩ := gramChart_norm_regular_of_eventual_scaling S n p x w v hx hw hpos hv hn.self_of_nhds hEq
  refine ⟨n, p, hp₀, hdp, ?_⟩
  intro E i₁ i₂ y z hy hz
  exact @hp E i₁ i₂ y z hy hz

end SaariVerification
