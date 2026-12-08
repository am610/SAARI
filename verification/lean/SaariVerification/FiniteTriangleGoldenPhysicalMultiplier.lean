import SaariVerification.FiniteTrianglePhysicalJetMultipliers

namespace SaariVerification.GoldenSecondNumerator

open Polynomial TriangleCoefficient QuadraticJetReplay
open FiniteTriangleGoldenQuadraticInput

set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

private theorem factor_balance {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    common.evaluateAt (Int.castRingHom K) a q * PhysicalJetGrid.multiplier false 0 a q =
      860934420 * goldenConicDenominator (1/3 : K) a q ^ 14 := by
  let t := triangleChartTNum false a / triangleChartDen false a
  let z := triangleChartZNum false a / triangleChartDen false a
  let F := fun n : Fin 7 => (finiteTriangleScaleBoundaryFactor t z n).eval q
  obtain ⟨hφ, ht⟩ := triangleGoldenAngular_parameters a ha
  have ht' : t = a-1 := ht
  have hs : a+1 ≠ 0 := by
    intro h
    have hh : a = -1 := by linear_combination h
    rw [hh] at hφ
    norm_num at hφ
  have hz : z = (1/3 : K)*a := by
    change (1+2*a)/(3*(a+1)) = _
    field_simp [hs]
    linear_combination -3*hφ
  have hd : goldenConicDenominator (1/3 : K) a q = F 0 * F 1 * F 2 * F 3 * F 4 * F 5 * F 6 := by
    simp [F, finiteTriangleScaleBoundaryFactor, ht', hz, goldenConicDenominator, goldenConicSlopeFactors] <;> ring
  have h0 : (triangleAngularExactRow a factor0).eval q = (1 : K) * F 0 := by
    have he : triangleAngularExactRow a factor0 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 0 :=
      AngularPackedRow.normalized false a ha 0 factor0 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h1 : (triangleAngularExactRow a factor1).eval q = (1 : K) * F 1 := by
    have he : triangleAngularExactRow a factor1 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 1 :=
      AngularPackedRow.normalized false a ha 1 factor1 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h2 : (triangleAngularExactRow a factor2).eval q = (1 : K) * F 2 := by
    have he : triangleAngularExactRow a factor2 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 2 :=
      AngularPackedRow.normalized false a ha 2 factor2 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h3 : (triangleAngularExactRow a factor3).eval q = (1 : K) * F 3 := by
    have he : triangleAngularExactRow a factor3 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 3 :=
      AngularPackedRow.normalized false a ha 3 factor3 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h4 : (triangleAngularExactRow a factor4).eval q = (1 : K) * F 4 := by
    have he : triangleAngularExactRow a factor4 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 4 :=
      AngularPackedRow.normalized false a ha 4 factor4 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h5 : (triangleAngularExactRow a factor5).eval q = (1 : K) * F 5 := by
    have he : triangleAngularExactRow a factor5 = C ((1 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 5 :=
      AngularPackedRow.normalized false a ha 5 factor5 1 (by decide +kernel)
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have h6 : (triangleAngularExactRow a factor6).eval q = (3 : K) * F 6 := by
    have he : triangleAngularExactRow a factor6 = C ((3 : ℤ) : K) * finiteTriangleScaleBoundaryFactor t z 6 :=
      FiniteTriangleGoldenExactAngular.quartic_numerator a ha
    rw [he, eval_mul, eval_C]
    norm_num [F]
  have hc := common_factorization a q ha
  simp only [value_mul, value_scalar, value_pow, Int.cast_one] at hc
  simp only [value_rows, h0, h1, h2, h3, h4, h5, h6] at hc
  have hm : PhysicalJetGrid.multiplier false 0 a q =
      540 * (F 0)^1 * (F 1)^1 * (F 2)^0 * (F 3)^4 * (F 4)^6 * (F 5)^6 * (F 6)^1 := by
    simp [PhysicalJetGrid.multiplier, PhysicalJetGrid.integerClearing, PhysicalJetGrid.denominatorOrders,
      Fin.prod_univ_succ, F, t, z, mul_assoc]
  rw [hc, hm, hd]
  ring

/-- The exact archived integer multiplier for order two gives all 49 symbolic
golden cells and in fact agrees at every nonzero scale and every angle. -/
theorem exact_second {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    PhysicalJetGrid.multiplier false 0 a q * (h^3 *
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w) 3).potentialCoeff 2) =
      FiniteTriangleGoldenRecordedJet.p2 a q h w := by
  intro p hg
  obtain ⟨hφ, _⟩ := triangleGoldenAngular_parameters a ha
  let x := triangleColumnFromDifferences (1 : K) a
  have hp : p = (x, x, ![1, 1-a, a-2]) := by
    change (triangleProportionalColumn (1-a), triangleProportionalColumn (1-a),
      triangleNormalizedReciprocals (1-a)) = _
    rw [triangle_golden_column a hφ]
    congr 2
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -1-(1-a) = a-2
      ring
  obtain ⟨ht, hz⟩ := terminal_boundary_parameters false a q ha hg
  have hD := conic_scale_boundary_ne_zero p.1 p.2.1 p.2.2 q h hh hg
  dsimp only [p] at hD
  rw [ht,hz] at hD
  have hn := common_ne_zero a q ha hD
  have hg' := hg
  rw [hp] at hg'
  have hv := GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.evaluate_normalizedSecondPotential
    a q h w hφ hh hg'
  have hnorm := physical_normalization a q h w ha
  rw [hv] at hnorm
  rw [hp]
  have hb := factor_balance a q ha
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hh) hn)
  rw [← hnorm]
  linear_combination (h^7 * (TriangleJetCoefficients.calculate
    (TriangleJetSeed.ofConic x x ![1, 1-a, a-2] q h w) 3).potentialCoeff 2) * hb


theorem exact_cells (s t : Fin 7) : PhysicalJetGrid.ExactCell false 0 s t := by
  intro K _ _ a q ha p hg h w j
  have hh : h ≠ 0 := by dsimp [h]; exact_mod_cast (Nat.succ_ne_zero s.val)
  change PhysicalJetGrid.multiplier false 0 a q * (h^3 * _) = h^0 * FiniteTriangleGoldenRecordedJet.p2 a q h w
  rw [pow_zero, one_mul]
  exact exact_second a q h w ha hh hg

end SaariVerification.GoldenSecondNumerator
