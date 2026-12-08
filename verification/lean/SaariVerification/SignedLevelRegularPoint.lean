import SaariVerification.GramChartRegularComponent
import SaariVerification.GramChartCompatibleLevelPrime

namespace SaariVerification.NewtonianTrajectory

open Filter Topology
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- A positive signed-length point admits only one level component when
the reciprocal sum varies to first order in the rank-two inertia chart. -/
theorem signedLevel_minimalPrimes_unique_of_positive_curve (I : ℝ) (r₀ : Fin 6 → ℂ)
    (x : ℝ → Fin 4 → ℂ) (w : ℝ → Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hr₀ : ∀ i, r₀ i ≠ 0) (hMinor : squaredProfileGramMinor (fun i => r₀ i ^ 2) ≠ 0)
    (hX₀ : x 0 = squaredProfileChartCoordinates (fun i => r₀ i ^ 2))
    (hH : MvPolynomial.aeval (x 0) chartDenominator ≠ 0)
    (hx : ∀ i, DifferentiableAt ℝ (fun t => x t i) 0)
    (hw : ∀ i, HasDerivAt (fun t => w t i) (v i) 0) (hpos : ∀ i, 0 < w 0 i) (hv : (∑ i, v i) ≠ 0)
    (hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, MvPolynomial.aeval (x t) (chartNumerators (4 * I) i) ≠ 0)
    (hChart : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (w t i : ℂ) ^ 2 * MvPolynomial.aeval (x t) (chartNumerators (4 * I) i) =
      MvPolynomial.aeval (x t) chartDenominator) :
    let U := ∑ i, w 0 i
    ∀ P Q : Ideal (DistancePolynomial (Fin 4)), P ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      Q ∈ (signedLengthLevelIdeal I U).minimalPrimes →
      P ≤ RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths r₀) :
        DistancePolynomial (Fin 4) →ₐ[ℂ] ℂ).toRingHom →
      Q ≤ RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths r₀) :
        DistancePolynomial (Fin 4) →ₐ[ℂ] ℂ).toRingHom → P = Q := by
  intro U P Q hP hQ hP₀ hQ₀
  obtain ⟨M⟩ := gramChartRecoveryModel_nonempty (4 * I) U
  have hEq : (fun t => MvPolynomial.aeval (x t) M.norm.polynomial) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (MvPolynomial.aeval (x t) (chartLengthProduct (4 * I))) ^ M.norm.power *
        ((signedSumNorm (w t) U : ℝ) : ℂ) := by
    filter_upwards [hn, hChart] with t htN htC
    rw [M.norm.evaluate (x t) (fun i => (w t i : ℂ) ^ 2) htN htC, M.model.norm_eval]
    have h := map_signedSumNorm Complex.ofRealHom (w t) U
    exact congrArg (fun z => (MvPolynomial.aeval (x t) (chartLengthProduct (4 * I))) ^ M.norm.power * z) h.symm
  obtain ⟨hNorm, hREG⟩ := gramChart_norm_regular_of_eventual_scaling (4 * I) M.norm.power M.norm.polynomial
    x w v hx hw hpos hv hn.self_of_nhds hEq
  have hDeriv : MvPolynomial.aeval (x 0) M.derivative.polynomial ≠ 0 := by
    have he := M.derivative.evaluate (x 0) (fun i => (w 0 i : ℂ) ^ 2) hn.self_of_nhds hChart.self_of_nhds
    rw [M.model.derivative_eval] at he
    have hd : signedSumNormDerivative (fun i => (w 0 i : ℂ)) (algebraMap ℂ ℂ (U : ℂ)) ≠ 0 := by
      have h := map_signedSumNormDerivative Complex.ofRealHom (w 0) U
      exact h ▸ (Complex.ofReal_ne_zero.mpr (signedSumNormDerivative_positive _ hpos).ne')
    have hprod : MvPolynomial.aeval (x 0) (chartLengthProduct (4 * I)) ≠ 0 := by
      rw [chartLengthProduct, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hn.self_of_nhds i
    exact he.symm ▸ mul_ne_zero (pow_ne_zero _ hprod) hd
  letI : P.IsPrime := hP.1.1
  letI : Q.IsPrime := hQ.1.1
  have hD₀ := hDeriv
  have hH₀ := hH
  rw [hX₀] at hD₀ hH₀
  obtain ⟨cP⟩ := levelPrimeGramProfile_of_signedAnchor I U M r₀ P hP.1.2 hP₀ hr₀ hMinor hH₀ hD₀
  obtain ⟨cQ⟩ := levelPrimeGramProfile_of_signedAnchor I U M r₀ Q hQ.1.2 hQ₀ hr₀ hMinor hH₀ hD₀
  exact signedLevel_minimalPrimes_unique_of_gram I U M (x 0) hH hn.self_of_nhds hNorm hDeriv
    (fun _ _ hA hB hA₀ hB₀ => gramChart_principal_minimalPrimes_unique x hx M.norm.polynomial hNorm hREG hA hB hA₀ hB₀)
    P Q hP hQ (hX₀.symm ▸ cP) (hX₀.symm ▸ cQ)

end SaariVerification.NewtonianTrajectory
