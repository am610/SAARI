import SaariVerification.GramChartComponentUniqueness
import SaariVerification.SignedDistanceChartSpecialization

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Every level prime passing through a signed anchor with nonzero
reference minor and recovery derivative is compatible with the same
Gram chart. -/
theorem levelPrimeGramProfile_of_signedAnchor (I U : ℝ) (M : GramChartRecoveryModel (4 * I) U)
    (r₀ : Fin 6 → ℂ) (P : Ideal (DistancePolynomial (Fin 4))) [P.IsPrime]
    (hP : signedLengthLevelIdeal I U ≤ P)
    (hAnchor : P ≤ RingHom.ker (MvPolynomial.aeval (profileOfSignedLengths r₀)).toRingHom)
    (hr₀ : ∀ i, r₀ i ≠ 0) (hMinor : squaredProfileGramMinor (fun i => r₀ i ^ 2) ≠ 0)
    (hH : MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => r₀ i ^ 2)) chartDenominator ≠ 0)
    (hDeriv : MvPolynomial.aeval (squaredProfileChartCoordinates (fun i => r₀ i ^ 2)) M.derivative.polynomial ≠ 0) :
    Nonempty (LevelPrimeGramProfile M (squaredProfileChartCoordinates (fun i => r₀ i ^ 2)) P) := by
  let K := SignedLevelFractionField P
  let g : DistancePolynomial (Fin 4) →ₐ[ℂ] ℂ := MvPolynomial.aeval (profileOfSignedLengths r₀)
  let f : DistancePolynomial (Fin 4) →ₐ[ℂ] K := levelFractionEvaluation P
  let r (i : Fin 6) := f (signedLengthEdge i)
  let w (i : Fin 6) := (r i)⁻¹
  let x₀ := squaredProfileChartCoordinates (fun i => r₀ i ^ 2)
  let x := squaredProfileChartCoordinates (fun i => r i ^ 2)
  let e₀ : ChartPolynomials →ₐ[ℂ] ℂ := MvPolynomial.aeval x₀
  let e : ChartPolynomials →ₐ[ℂ] K := MvPolynomial.aeval x
  have hfg : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    rw [show RingHom.ker f.toRingHom = P from levelFractionEvaluation_ker P]
    exact hAnchor
  have hgEdge (i : Fin 6) : g (signedLengthEdge i) = r₀ i := by
    simp only [g, signedLengthEdge, MvPolynomial.aeval_X, profileOfSignedLengths_edge]
  have hgSq : (fun i => g (signedLengthEdge i) ^ 2) = (fun i => r₀ i ^ 2) := funext fun i => by rw [hgEdge]
  have hgMinor : squaredProfileGramMinor (fun i => g (signedLengthEdge i) ^ 2) ≠ 0 := hgSq.symm ▸ hMinor
  have hs : RingHom.ker e.toRingHom ≤ RingHom.ker e₀.toRingHom := by
    have h := chartCoordinates_kernel_le_of_signed_kernel_le f g hfg hgMinor
    rw [hgSq] at h
    exact h
  have hfNe (p : DistancePolynomial (Fin 4)) (hp : g p ≠ 0) : f p ≠ 0 := fun he =>
    hp (RingHom.mem_ker.mp (hfg (RingHom.mem_ker.mpr he)))
  have hNe (p : ChartPolynomials) (hp : e₀ p ≠ 0) : e p ≠ 0 := fun he =>
    hp (RingHom.mem_ker.mp (hs (RingHom.mem_ker.mpr he)))
  have hr (i : Fin 6) : r i ≠ 0 := hfNe _ (hgEdge i ▸ hr₀ i)
  have hΔ : squaredProfileGramMinor (fun i => r i ^ 2) ≠ 0 := by
    rw [← map_signedReferenceMinor f]
    apply hfNe
    rw [map_signedReferenceMinor, hgSq]
    exact hMinor
  obtain ⟨hGram, hSum, hU⟩ := signedLengthLevel_fraction_equations I U P hP hr
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hwEq (i : Fin 6) : w i ^ 2 * e (chartNumerators (4 * I) i) = e chartDenominator := by
    simpa only [e, aeval_chartNumerators, aeval_chartDenominator] using
      signedProfile_chart_reciprocal_equations (algebraMap ℂ K ((4 * I : ℝ) : ℂ)) r hr hSum hGram hΔ i
  have hN (i : Fin 6) : e (chartNumerators (4 * I) i) ≠ 0 := by
    intro hz
    have he := hwEq i
    rw [hz, mul_zero] at he
    exact hNe _ hH he.symm
  have hwNorm : signedSumNorm w (algebraMap ℂ K (U : ℂ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin 6 => false))
    simp only [signedSum, Bool.false_eq_true, ↓reduceIte]
    exact sub_eq_zero.mpr hU.symm
  have hNorm : e M.norm.polynomial = 0 := by
    have h := M.norm.evaluate x (fun i => w i ^ 2) hN hwEq
    rw [M.model.norm_eval, hwNorm, mul_zero] at h
    exact h
  obtain ⟨y, hySum, hyEq, hyLen⟩ := M.recover_lengths x (hNe _ hH) hN hNorm (hNe _ hDeriv)
  have hSq : (fun i => y i ^ 2) = (fun i => w i ^ 2) :=
    funext fun i => mul_right_cancel₀ (hN i) ((hyEq i).trans (hwEq i).symm)
  have hDw : MvPolynomial.aeval (fun i => w i ^ 2) M.model.derivative ≠ 0 := by
    intro hz
    have h := M.derivative.evaluate x (fun i => w i ^ 2) hN hwEq
    rw [hz, mul_zero] at h
    exact hNe _ hDeriv h
  have hDy : MvPolynomial.aeval (fun i => y i ^ 2) M.model.derivative ≠ 0 := hSq.symm ▸ hDw
  have hwy (i : Fin 6) : w i = y i := by
    have he := M.model.recover_eq_of_sum y hySum hDy i
    rw [hSq, M.model.recover_eq_of_sum w hU hDw] at he
    exact he
  refine ⟨⟨x, hs, hNorm, fun i => (hyLen i).1, fun i => ?_⟩⟩
  change r i = _
  rw [← (hyLen i).2, ← hwy i]
  exact (inv_inv (r i)).symm

end

end SaariVerification.NewtonianTrajectory
