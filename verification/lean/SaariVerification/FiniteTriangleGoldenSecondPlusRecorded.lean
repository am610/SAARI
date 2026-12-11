import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow0
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow1
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow2
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow3
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow4
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow5
import SaariVerification.FiniteTriangleGoldenSecondPlusSlopeRow6

namespace SaariVerification.GoldenConicPolynomials

open ComputablePolynomial (C)

def recordedSecondPlusCoefficients (j : Fin 7) : Fin 3 → Slope :=
  match j.val with
  | 0 => SecondPlusSlopeRow0.recorded
  | 1 => SecondPlusSlopeRow1.recorded
  | 2 => SecondPlusSlopeRow2.recorded
  | 3 => SecondPlusSlopeRow3.recorded
  | 4 => SecondPlusSlopeRow4.recorded
  | 5 => SecondPlusSlopeRow5.recorded
  | _ => SecondPlusSlopeRow6.recorded

theorem secondPlusSlopeCoefficients_eq_recorded (j : Fin 7) (i : Fin 3) :
    secondPlusSlopeCoefficients j i = recordedSecondPlusCoefficients j i := by
  fin_cases j
  · exact SecondPlusSlopeRow0.checked i
  · exact SecondPlusSlopeRow1.checked i
  · exact SecondPlusSlopeRow2.checked i
  · exact SecondPlusSlopeRow3.checked i
  · exact SecondPlusSlopeRow4.checked i
  · exact SecondPlusSlopeRow5.checked i
  · exact SecondPlusSlopeRow6.checked i

/-- Evaluate the recorded general-slope initial jet by its seven monomials. -/
def recordedSecondPlusReplay {R : Type*} [CommRing R] (f : Slope →+* R) (h hi di ℓ : R) (i : Fin 3) : R :=
  let c (j : Fin 7) := f (recordedSecondPlusCoefficients j i)
  c 0 + c 1 * (ℓ * hi ^ 2 * di ^ 2) + c 2 * (ℓ ^ 2 * hi ^ 2 * di ^ 2) +
    c 3 * (h ^ 2 * hi ^ 3 * di ^ 2) + c 4 * (h ^ 2 * hi ^ 3 * di ^ 3) +
    c 5 * (h ^ 2 * hi ^ 3 * di ^ 5) + c 6 * (h ^ 2 * hi ^ 3 * di ^ 6)

theorem goldenConicSeedReplay_secondPlus_eq_recorded {R : Type*} [CommRing R] (f : Slope →+* R)
    (h hi di ℓ : R) (i : Fin 3) :
    (goldenConicSeedReplay (f.comp rationalSlope) (f (C phi)) (f slope) h hi di ℓ).x₂ i =
      recordedSecondPlusReplay f h hi di ℓ i := by
  rw [goldenConicSeedReplay_secondPlusMonomials]
  have hCoeff (j : Fin 7) : goldenSecondPlusCoefficients rationalSlope (C phi) slope j i =
      recordedSecondPlusCoefficients j i := secondPlusSlopeCoefficients_eq_recorded j i
  simp only [← map_goldenSecondPlusCoefficients, hCoeff, recordedSecondPlusReplay]

/-- Use the checked second plus column without recomputing its prefix. -/
def goldenConicRecordedSeedReplay {R : Type*} [CommRing R] (f : Slope →+* R)
    (h hi di ℓ : R) : TriangleJetSeed R :=
  let S := goldenConicSeedReplay (f.comp rationalSlope) (f (C phi)) (f slope) h hi di ℓ
  { S with x₂ := recordedSecondPlusReplay f h hi di ℓ }

theorem goldenConicRecordedSeedReplay_eq {R : Type*} [CommRing R] (f : Slope →+* R)
    (h hi di ℓ : R) : goldenConicRecordedSeedReplay f h hi di ℓ =
      goldenConicSeedReplay (f.comp rationalSlope) (f (C phi)) (f slope) h hi di ℓ := by
  unfold goldenConicRecordedSeedReplay
  simp only [← funext (goldenConicSeedReplay_secondPlus_eq_recorded f h hi di ℓ)]

theorem goldenConic_secondPlus_eq_recorded {K : Type*} [Field K] [CharZero K]
    (φ q h ℓ : K) (i : Fin 3) (hφ : φ ^ 2 - φ - 1 = 0) :
    let x := triangleColumnFromDifferences (1 : K) φ
    let r : Fin 3 → K := ![1, 1 - φ, φ - 2]
    TriangleCoefficient.ConicDenominatorsNonzero x x r q →
      (TriangleJetSeed.ofConic x x r q h ℓ).x₂ i =
        recordedSecondPlusReplay (evaluateSlope φ hφ q) h h⁻¹
          (goldenConicDenominator (1 / 3 : K) φ q)⁻¹ ℓ i := by
  intro x r hGeom
  let f := evaluateSlope φ hφ q
  have hPhi : f (C phi) = φ := (ComputablePolynomial.eval₂_C _ _ _).trans (evaluateShape_phi φ hφ)
  have hSlope : f slope = q := ComputablePolynomial.eval₂_X _ _
  have hRat : f.comp rationalSlope = Rat.castHom K := Subsingleton.elim _ _
  have he := goldenConicSeedReplay_secondPlus_eq_recorded f h h⁻¹
    (goldenConicDenominator (1 / 3 : K) φ q)⁻¹ ℓ i
  rw [hRat, hPhi, hSlope, goldenConicSeedReplay_specialize φ q h ℓ hφ hGeom] at he
  exact he

end SaariVerification.GoldenConicPolynomials
