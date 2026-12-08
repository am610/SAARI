import SaariVerification.FiniteTriangleGoldenPackedSpecialization
import SaariVerification.FiniteTriangleGoldenPackedPotentialValues
import SaariVerification.FiniteTriangleGoldenSecondNormalization

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

open scoped SparseJet BigOperators
open ComputableMonoidAlgebra (monomial)

noncomputable section

private def packedDenominator : PackedSlope := packSlope denominator

private def clearedTerm (entry : SparseJet.Degrees × PackedSlope) : ReplayRing :=
  let p := entry.1
  monomial (7 + p.1 - p.2.2.1, p.2.1, 0, 0) (entry.2 * packedDenominator ^ (14 - p.2.2.2))

/-- Clear the formal inverses in the recorded second potential. -/
def clearedRecordedPotential : ReplayRing := (recordedPotentialEntries.map clearedTerm).sum

private theorem recordedPotentialEntries_bounds (entry : SparseJet.Degrees × PackedSlope)
    (he : entry ∈ recordedPotentialEntries) :
    entry.1.2.2.1 ≤ 7 + entry.1.1 ∧ entry.1.2.2.2 ≤ 14 := by
  have h : (recordedPotentialEntries.all fun e =>
      decide (e.1.2.2.1 ≤ 7 + e.1.1 ∧ e.1.2.2.2 ≤ 14)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h entry he)

variable {K : Type*} [Field K] [CharZero K]

theorem evaluatePhysical_clearedRecordedPotential (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0)
    (hh : h ≠ 0) (hd : goldenConicDenominator (1 / 3 : K) φ q ≠ 0) :
    evaluatePhysical φ q h ℓ hφ clearedRecordedPotential =
      h ^ 7 * goldenConicDenominator (1 / 3 : K) φ q ^ 14 *
        evaluatePhysical φ q h ℓ hφ recordedPotential := by
  let D := goldenConicDenominator (1 / 3 : K) φ q
  let f := evaluatePhysical φ q h ℓ hφ
  have hD : evaluateSlope φ q hφ packedDenominator = D :=
    (DFunLike.congr_fun (evaluateSlope_comp_packSlope φ q hφ) _).trans
      (evaluateSlope_denominator_eq φ hφ q)
  have hClear (e : SparseJet.Degrees × PackedSlope) (he : e ∈ recordedPotentialEntries) :
      f (clearedTerm e) = (h ^ 7 * D ^ 14) * f (monomial e.1 e.2) := by
    obtain ⟨hScale, hDen⟩ := recordedPotentialEntries_bounds e he
    change evaluatePhysical φ q h ℓ hφ (clearedTerm e) = _ * evaluatePhysical φ q h ℓ hφ (monomial e.1 e.2)
    simp only [clearedTerm, evaluatePhysical_monomial, map_mul, map_pow, pow_zero, mul_one, hD]
    rw [pow_sub₀ h hh hScale, pow_sub₀ D hd hDen, pow_add, ← inv_pow, ← inv_pow]
    dsimp only [D]
    ring
  have hn : (recordedPotentialEntries.map Prod.fst).Nodup := by decide +kernel
  rw [clearedRecordedPotential, map_list_sum, List.map_map, recordedPotential,
    evaluatePhysical_ofEntries _ _ _ _ _ _ hn]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hClear e he

/-- Pack the eight checked normalization rows into the same ring as
the cleared recorded potential. -/
def normalizedPackedSecondPotential : ReplayRing :=
  ∑ i : Fin 8,
    let p := goldenSecondPotentialNormalizationReplayTerm (packSlope.comp rationalSlope)
      (packSlope (ComputablePolynomial.C phi)) (packSlope slope) false i
    monomial (p.1, p.2.1, 0, 0) p.2.2

theorem evaluatePhysical_normalizedPackedSecondPotential (φ q h ℓ : K) (hφ : φ ^ 2 - φ - 1 = 0) :
    evaluatePhysical φ q h ℓ hφ normalizedPackedSecondPotential =
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom q) h) ℓ)
        (goldenSecondPotentialNormalizationPolynomial φ false) := by
  let f := evaluateSlope φ q hφ
  have hPack := evaluateSlope_comp_packSlope φ q hφ
  have hRatio : f.comp (packSlope.comp rationalSlope) = Rat.castHom K := Subsingleton.elim _ _
  have hPhi : f (packSlope (ComputablePolynomial.C phi)) = φ :=
    (DFunLike.congr_fun hPack _).trans
      ((ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi φ hφ))
  have hSlope : f (packSlope slope) = q :=
    (DFunLike.congr_fun hPack _).trans (ComputablePolynomial.eval₂_X _ _)
  rw [normalizedPackedSecondPotential, map_sum, eval_goldenSecondPotentialNormalizationPolynomial]
  apply Finset.sum_congr rfl
  intro i _
  simp only [evaluatePhysical_monomial, pow_zero, mul_one]
  change f _ * _ = _
  rw [map_goldenSecondPotentialNormalizationReplayTerm, hRatio, hPhi, hSlope]
  ac_rfl

end

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
