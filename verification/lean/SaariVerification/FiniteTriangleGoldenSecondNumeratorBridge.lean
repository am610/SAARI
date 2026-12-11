import SaariVerification.FiniteTriangleGoldenSecondNumeratorRows
import SaariVerification.FiniteTriangleRecordedJetInputs
import SaariVerification.FiniteTriangleGoldenPhysicalAngular

namespace SaariVerification.GoldenSecondNumerator

open Polynomial TriangleCoefficient

private theorem combine {K : Type*} [Field K] (L Q h w : K)
    (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : K)
    (e0 : L*y0=Q*x0)
    (e1 : L*y1=Q*x1)
    (e2 : L*y2=Q*x2)
    (e3 : L*y3=Q*x3)
    (e4 : L*y4=Q*x4)
    (e5 : L*y5=Q*x5)
    (e6 : L*y6=Q*x6)
    (e7 : L*y7=Q*x7) :
    L * (y0*h^4*w^0 + (y1*h^4*w^1 + (y2*h^4*w^2 + (y3*h^5*w^0 + (y4*h^5*w^1 + (y5*h^5*w^2 + (y6*h^6*w^0 + (y7*h^7*w^0 + 0)))))))) = h^4 * Q * ((x2+h*(x5+h*0))*w^2 + (x1+h*(x4+h*0))*w + (x0+h*(x3+h*(x6+h*(x7+h*0))))) := by
  linear_combination (h^4*w^0)*e0 + (h^4*w^1)*e1 + (h^4*w^2)*e2 + (h^5*w^0)*e3 + (h^5*w^1)*e4 + (h^5*w^2)*e5 + (h^6*w^0)*e6 + (h^7*w^0)*e7

/-- Compare the angular and scale evaluation of the eight normalized rows
with the exported integer second jet at an arbitrary slope. -/
theorem physical_normalization {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    (860934420 : K) * (eval₂RingHom (eval₂RingHom (evalRingHom q) h) w)
      (goldenSecondPotentialNormalizationPolynomial a true) =
      h^4 * common.evaluateAt (Int.castRingHom K) a q * FiniteTriangleGoldenRecordedJet.p2 a q h w := by
  rw [eval_goldenSecondPotentialNormalizationPolynomial]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_empty]
  simp only [FiniteTriangleGoldenRecordedJet.p2, NumeratorVanishing.eval2, QuadraticJetReplay.scalePolynomial,
    FiniteTriangleGoldenQuadraticInput.jet2A, FiniteTriangleGoldenQuadraticInput.jet2B,
    FiniteTriangleGoldenQuadraticInput.jet2C, List.map_cons, List.map_nil,
    polynomialOfCoefficients, eval_add, eval_mul, eval_C, eval_X, eval_zero]
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (row0 a q ha) (row1 a q ha) (row2 a q ha) (row3 a q ha) (row4 a q ha) (row5 a q ha) (row6 a q ha) (row7 a q ha)

/-- A vanishing physical second potential coefficient forces the archived
golden second numerator to vanish at the same shape, slope, scale and angle. -/
theorem physical_zero {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hh : h ≠ 0) :
    let p := terminalColumns false a
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
    (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q h w) 3).potentialCoeff 2 = 0 →
    FiniteTriangleGoldenRecordedJet.p2 a q h w = 0 := by
  intro p hg hj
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
  rw [hp] at hg hj
  have hv := GoldenConicPolynomials.PackedJet.SecondPotentialPrefix.evaluate_normalizedSecondPotential
    a q h w hφ hh hg
  have he := physical_normalization a q h w ha
  rw [hv, hj, mul_zero, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hh) hn)

end SaariVerification.GoldenSecondNumerator
