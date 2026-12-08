import SaariVerification.ReducedNormalizedInfinityLaurentChart

namespace SaariVerification.NewtonianTrajectory

open scoped LaurentSeries

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 10000000 in
/-- A normalized place at infinity on a nonrigid distance curve, with
exactly two maximal signed-length poles, has no signed-length zero. -/
theorem reducedField_normalized_curve_infinite_two_poles_false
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
    {chart : Option (Fin 6)} (hChart : coords chart ≠ 0)
    (p : Ideal (integralClosure (projectiveChartRing ℂ coords chart) L)) [hp : p.IsPrime]
    [hDvr : @IsDiscreteValuationRing (Localization.AtPrime p)
      (OreLocalization.instCommRing (S := p.primeCompl)) (IsLocalization.isDomain_of_local_atPrime hp)]
    (hp₀ : p ≠ ⊥) (f : Localization.AtPrime p →+* L)
    (hfC : ∀ a : integralClosure (projectiveChartRing ℂ coords chart) L,
      f (algebraMap _ (Localization.AtPrime p) a) = algebraMap _ L a)
    (hInfinite : normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart none) = 0)
    (a b : Fin 6) (hab : a ≠ b)
    (hSupport : ∀ e, normalizedChartResidue coords chart p (projectiveChartCoordinate coords chart (some e)) ≠ 0 ↔
      e = a ∨ e = b)
    (hPole : ∃ e, (algebraMap K L (coords (some e)))⁻¹ ∉ Set.range f) : False := by
  obtain ⟨B, hField, hChar, hAlg, n, m, c, I, J, U, S, x, y, r, hI₀, hn', hc', hc₀, hX, hY, hR, hNZ, hVanishing⟩ :=
    q.reducedField_normalized_curve_infinity_laurent_chart hij e₀ ho hc ht₀ hcenter hI hn hDim D hD
      coords hOne hGen hCoords hChart p hp₀ f hfC hInfinite
  obtain ⟨e, he⟩ := hPole
  exact S.two_maximal_poles_false (k := ℂ) c (-(n : ℤ)) m (neg_neg_of_pos (by exact_mod_cast hn'))
    hc' hc₀ hI₀ x y r hX hY hR a b hab ((hNZ a).mpr ((hSupport a).mpr (Or.inl rfl)))
    (fun d hd => (hNZ d).trans ((hSupport d).trans ⟨fun h => h.resolve_left hd, Or.inr⟩))
    ⟨e, hVanishing e he⟩

end

end SaariVerification.NewtonianTrajectory
