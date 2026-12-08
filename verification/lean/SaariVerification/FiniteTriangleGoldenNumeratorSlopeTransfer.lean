import SaariVerification.FiniteTriangleGoldenNumeratorSlopeChecks

namespace SaariVerification.GoldenNumeratorSlopeChecks

open Polynomial TriangleCoefficient GoldenConicPolynomials PhysicalJetGrid
open NewtonianTrajectory.RectangleCertificate

private theorem inv_den : sampleDenominator * invertShape sampleDenominator = 1 := by decide +kernel

theorem transfer {K : Type} [Field K] [CharZero K] (i : Fin 4) (s t : Fin 7) (a : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (cell : physicalValue i s t = numeratorValue i s t) :
    let p := terminalColumns false a
    let h : K := ((s.val+1 : ℕ) : K)
    let w : K := t.val
    let j := i.val+2
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    multiplier false i a 2 * (h^(j+1) *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) (j+1)).potentialCoeff j) =
      h^(i.val%2) * terminalRecordedJet false a 2 h w i := by
  intro p h w j hg
  obtain ⟨hφ, _⟩ := triangleGoldenAngular_parameters a ha
  let x := triangleColumnFromDifferences (1 : K) a
  have hp : p = (x, x, ![1, 1-a, a-2]) := by
    change (triangleProportionalColumn (1-a), triangleProportionalColumn (1-a),
      triangleNormalizedReciprocals (1-a)) = _
    rw [triangle_golden_column a hφ]
    congr 2
    funext k
    fin_cases k
    · rfl
    · rfl
    · change -1-(1-a) = a-2
      ring
  rw [hp] at hg ⊢
  let f := evaluateShape a hφ
  let ν : ℚ →+* Shape := SparseSquareExtension.C
  have hRat : f.comp ν = Rat.castHom K := Subsingleton.elim _ _
  have hν (v : ℚ) : f (ν v) = (Rat.castHom K) v := DFunLike.congr_fun hRat v
  have hf : f phi = a := evaluateShape_phi a hφ
  have hq : f 2 = 2 := map_ofNat f 2
  have hr : f (ν (1/3)) = (1/3 : K) := by rw [hν, map_div₀, map_one, map_ofNat]
  have hd : f sampleDenominator = goldenConicDenominator (1/3 : K) a 2 := by
    have hthird : f (SparseSquareExtension.C (1 / 3 : ℚ)) = (1 / 3 : K) := hr
    unfold sampleDenominator goldenConicDenominator
    simp only [map_mul, map_goldenConicSlopeFactors, hthird, hf, hq]
  have hi : f (invertShape sampleDenominator) = (goldenConicDenominator (1/3 : K) a 2)⁻¹ := by
    have he := congrArg f inv_den
    rw [map_mul, map_one, hd] at he
    exact (inv_eq_of_mul_eq_one_right he).symm
  let z : ℚ := s.val+1
  have hz : f (ν z) = h := by simp [hν, h, z]
  have hzi : f (ν z⁻¹) = h⁻¹ := by rw [hν, map_inv₀, ← hν, hz]
  have hy : f (ν (t.val : ℚ)) = w := by simp [hν, w]
  have hpval := map_goldenConicPotentialReplay f ν phi 2 (ν z) (ν z⁻¹)
    (invertShape sampleDenominator) (ν (t.val : ℚ)) j
  rw [hf, hq, hz, hzi, hi, hy] at hpval
  have hphys := hpval hφ rfl rfl hg
  have he := congrArg f cell
  change f (multiplierModel (ν (1/3)) phi 2 i * ((ν z)^(j+1) * _)) =
    f ((ν z)^(i.val%2) * archive false i phi 2 (ν z) (ν (t.val : ℚ))) at he
  simp only [map_mul, map_pow, map_model, map_archive, hr, hf, hq, hz, hy, hphys, archive_eq, model_eq a 2 i ha] at he
  change multiplier false i a 2 * (h^(j+1) * f (goldenConicPotentialReplay ν phi 2 (ν z) (ν z⁻¹)
    (invertShape sampleDenominator) (ν (t.val : ℚ)) j)) = h^(i.val%2) * terminalRecordedJet false a 2 h w i at he
  rw [hphys] at he
  exact he

theorem all_scales_at_two (i : Fin 4) (cells : ∀ s t, physicalValue i s t = numeratorValue i s t)
    {K : Type} [Field K] [CharZero K] (a h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) (hh : h ≠ 0) :
    let p := terminalColumns false a
    let j := i.val+2
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) →
    multiplier false i a 2 * (h^(j+1) *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 2 h w) (j+1)).potentialCoeff j) =
      h^(i.val%2) * terminalRecordedJet false a 2 h w i := by
  intro p j hg
  exact equality_at_of_cells false i a 2 h w _ ha hh hg (fun s t => transfer i s t a ha (cells s t) hg)

end SaariVerification.GoldenNumeratorSlopeChecks
