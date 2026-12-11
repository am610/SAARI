import SaariVerification.ReducedCurveInfinityZero
import SaariVerification.ReducedCurvePairedInfinity
import SaariVerification.InfinityPairedPotentialRegularity

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators LaurentSeries

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times)
  [q.phaseIdeal.IsPrime] [q.signedDistanceIdeal.IsPrime]
  {i j : Fin 4} [(q.reducedPhaseIdeal i j).IsPrime]

set_option synthInstance.maxHeartbeats 340000 in
set_option maxRecDepth 4600 in
set_option maxHeartbeats 13000000 in
/-- At every normalized infinity place, constant complementary
potentials agree and the signed length sum is integral. -/
theorem normalized_paired_potential_sum_regular
    (C : Fin 3 → ℝ) (hC : ∀ e, 0 < C e)
    (hConst : ∀ e, q.complementaryPotential e = algebraMap ℂ q.SignedDistanceField (C e : ℂ))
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
    : (∀ i, C i = C 0) ∧
      ∃ u : Localization.AtPrime p, f u = algebraMap K L (∑ e : Fin 6, coords (some e)) := by
  classical
  let g := e₀.toAlgHom.comp (q.signedDistanceFieldToReducedPhaseFunctionField hij)
  have hNoZero (e : Fin 6) : (algebraMap K L (coords (some e)))⁻¹ ∈ f.range := by
    apply Classical.byContradiction
    intro he
    exact q.reducedField_normalized_curve_infinite_zero_false hij e₀
      ho hc ht₀ hcenter hI hn hDim D hD coords hOne hGen hCoords I U
      hInertia hGram hPotential hChart p hp₀ f hfC hInf ⟨e, he⟩
  obtain ⟨F, hf, hChar, hAlg, n, m, c, I₁, J, U₁, S, x, y, r, hI₀, hn₀, hc', hc₀, hX, hY, hR, hRes,
    _, G, hEdge, hLocal⟩ := q.reducedField_normalized_curve_infinity_laurent_chart_with_embedding
      hij e₀ ho hc ht₀ hcenter hI hn hDim D hD coords hOne hGen hCoords hChart p hp₀ f hfC hInf
  let H := G.comp g
  have hMap (e : Fin 6) : S.edge e = H (q.signedLength e) := (hEdge e).trans (congrArg G (hCoords e))
  have hReg (e : Fin 6) (l : ℤ) (hl : l < 0) : (H (q.signedLength e)⁻¹).coeff l = 0 := by
    change (G (g (q.signedLength e)⁻¹)).coeff l = 0
    have he : g (q.signedLength e) = algebraMap K L (coords (some e)) := (hCoords e).symm
    rw [map_inv₀, he]
    exact ((hLocal _).mpr (hNoZero e)) l hl
  obtain ⟨hW, hPair⟩ := q.paired_infinity_reciprocal_data S C hConst H hMap hReg
  have hTwo := normalized_infinite_chart_at_least_two_nonzero coords hOne I hInertia hChart p hInf
  have hAny : ∃ e, r e ≠ 0 := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hTwo)
    exact ⟨e, (hRes e).mpr (Finset.mem_filter.mp he).2⟩
  obtain ⟨hEqual, hTerm⟩ := S.paired_potential_chart_total_length_regular c (n : ℤ) m
    (by exact_mod_cast hn₀) hc' hc₀ x y r hX hY hR hAny hW
    (C ∘ complementaryPairIndex) (fun e => hC _) hPair
  refine ⟨fun a => ?_, (hLocal _).mp (fun l hl => ?_)⟩
  · fin_cases a
    · rfl
    · exact hEqual 1
    · exact hEqual 2
  · rw [map_sum, map_sum]
    simp_rw [← hEdge]
    exact (hTerm.earlier hl).coeff

end

end SaariVerification.NewtonianTrajectory
