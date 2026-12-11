import SaariVerification.ReducedCurveInfinityStar
import SaariVerification.InfinityStarCurve

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 12000000 in
/-- Every signed length has nonpositive order at a normalized place at
infinity of a nonrigid four-body distance curve. -/
theorem reducedField_normalized_curve_infinite_zero_false
    {K L : Type} [Field K] [Field L] [Algebra ℂ K] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (hij : i ≠ j) (e₀ : q.ReducedPhaseFunctionField i j ≃ₐ[ℂ] L)
    (ho : IsOpen times) (hc : IsPreconnected times) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hcenter : q.IsCentered) (hI : ∀ t ∈ times, q.moment t = q.moment t₀) (hn : ¬ q.IsRigidRotation)
    (hDim : ((Algebra.trdeg ℂ K).toNat : WithBot ℕ∞) = 1)
    (D : Derivation ℂ L L)
    (hD : ∀ x, D (e₀ x) = e₀ (q.reducedPhaseFieldDerivation ho hc ⟨t₀, ht₀⟩ hij x))
    (coords : Option (Fin 6) → K) (hOne : coords none = 1)
    (hGen : IntermediateField.adjoin ℂ (Set.range coords) = ⊤)
    (hCoords : ∀ a, algebraMap K L (coords (some a)) =
      e₀ (q.signedDistanceFieldToReducedPhaseFunctionField hij (q.signedLength a)))
    (I U : ℂ) (hInertia : (∑ a : Fin 6, coords (some a) ^ 2) = algebraMap ℂ K I)
    (hGram : doubledGram (coords (some 0) ^ 2) (coords (some 1) ^ 2) (coords (some 2) ^ 2)
      (coords (some 3) ^ 2) (coords (some 4) ^ 2) (coords (some 5) ^ 2) = 0)
    (hPotential : (∑ a : Fin 6, (coords (some a))⁻¹) = algebraMap ℂ K U)
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hp₀ : p ≠ ⊥) (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInf : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (hPole : ∃ e, (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f) : False := by
  let ρ (e : Fin 6) := normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e))
  letI : DecidableEq (IsLocalRing.ResidueField (Localization.AtPrime p)) := Classical.decEq _
  let E := Finset.univ.filter (fun e => ρ e ≠ 0)
  have hStar : E.card = 3 ∧ ∃ a : Fin 4, ∀ e ∈ E, (fourPairs e).1 = a ∨ (fourPairs e).2 = a :=
    q.reducedField_normalized_curve_infinity_only_star hij e₀ ho hc ht₀ hcenter hI hn hDim D hD
      coords hOne hGen hCoords I U hInertia hGram hPotential hChart p hp₀ f hfC hInf hPole
  obtain ⟨hSize, a, hCenter⟩ := hStar
  obtain ⟨B, hField, hChar, hAlg, n, m, c, I', J, U', T, x, y, r, hMoment, hn', hc', hc₀,
    hX, hY, hR, hNZ, hVanishing⟩ :=
    q.reducedField_normalized_curve_infinity_laurent_chart hij e₀ ho hc ht₀ hcenter hI hn hDim D hD
      coords hOne hGen hCoords hChart p hp₀ f hfC hInf
  have hSupport (e : Fin 6) : r e ≠ 0 ↔ e ∈ E := by
    dsimp only [E]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hNZ e
  obtain ⟨e, he⟩ := hPole
  exact T.star_maximal_poles_false (k := ℂ) c (-(n : ℤ)) m (neg_neg_of_pos (by exact_mod_cast hn'))
    hc' hc₀ hMoment x y r hX hY hR E hSupport hSize a hCenter ⟨e, hVanishing e he⟩

end

end SaariVerification.NewtonianTrajectory
