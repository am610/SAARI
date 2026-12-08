import SaariVerification.FiniteTriangleGoldenConicPolynomials
import SaariVerification.FiniteTriangleSecondPlusMonomials

namespace SaariVerification.GoldenConicPolynomials

open ComputablePolynomial (C)

/-- Golden second-plus coefficients before substituting the scale, angle,
and inverse monomials. -/
def goldenSecondPlusCoefficients {R : Type*} [CommRing R] (ν : ℚ →+* R) (φ q : R) : Fin 7 → Fin 3 → R :=
  let scalars := (TriangleJetScalars.ofField ℚ).map ν
  let d := goldenConicSlopeFactors scalars.third φ q
  let X := -scalars.third * (2 + φ)
  let x : Fin 3 → R := ![X, X + 1, X + 1 + φ]
  let r : Fin 3 → R := ![1, 1 - φ, φ - 2]
  let dx := 1 + φ
  let dxInv := 2 - φ
  let invS := d 1 * d 2 * d 3 * d 4
  let invD := d 0 * d 2 * d 3 * d 4
  let invU := d 0 * d 1 * d 3 * d 4
  let invV := d 0 * d 1 * d 2 * d 4
  let invW := d 0 * d 1 * d 2 * d 3
  let a := -dx * d 4 * scalars.quarter * invS
  let b := -4 * d 0 * dxInv * invD ^ 2
  let aInv := -4 * d 0 * dxInv * invW
  let bInv := -dx * d 1 ^ 2 * scalars.quarter * invS
  let pairingInv := ν (1 / 10) + ν (1 / 20) * φ
  TriangleJetSeed.secondPlusMonomialCoefficients scalars x x r
    a b (d 1 * invU) (-(d 1 * invV)) aInv bInv pairingInv

def secondPlusSlopeCoefficients : Fin 7 → Fin 3 → Slope :=
  goldenSecondPlusCoefficients rationalSlope (C phi) slope

theorem map_goldenSecondPlusCoefficients {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (ν : ℚ →+* R) (φ q : R) (j : Fin 7) (i : Fin 3) :
    f (goldenSecondPlusCoefficients ν φ q j i) =
      goldenSecondPlusCoefficients (f.comp ν) (f φ) (f q) j i := by
  unfold goldenSecondPlusCoefficients
  rw [TriangleJetSeed.map_secondPlusMonomialCoefficients]
  congr 1
  all_goals first
    | rfl
    | funext k
      fin_cases k <;> simp [TriangleJetScalars.map, Function.comp_def, map_ofNat]
    | simp [TriangleJetScalars.map, map_goldenConicSlopeFactors, map_ofNat]

theorem goldenConicSeedReplay_secondPlusMonomials {R : Type*} [CommRing R]
    (ν : ℚ →+* R) (φ q h hi di ℓ : R) (i : Fin 3) :
    let coeff := goldenSecondPlusCoefficients ν φ q
    (goldenConicSeedReplay ν φ q h hi di ℓ).x₂ i =
      coeff 0 i + coeff 1 i * (ℓ * hi ^ 2 * di ^ 2) + coeff 2 i * (ℓ ^ 2 * hi ^ 2 * di ^ 2) +
        coeff 3 i * (h ^ 2 * hi ^ 3 * di ^ 2) + coeff 4 i * (h ^ 2 * hi ^ 3 * di ^ 3) +
        coeff 5 i * (h ^ 2 * hi ^ 3 * di ^ 5) + coeff 6 i * (h ^ 2 * hi ^ 3 * di ^ 6) := by
  let scalars := (TriangleJetScalars.ofField ℚ).map ν
  let d := goldenConicSlopeFactors scalars.third φ q
  let X := -scalars.third * (2 + φ)
  let x : Fin 3 → R := ![X, X + 1, X + 1 + φ]
  let r : Fin 3 → R := ![1, 1 - φ, φ - 2]
  let dx := 1 + φ
  let dxInv := 2 - φ
  let invS := d 1 * d 2 * d 3 * d 4
  let invD := d 0 * d 2 * d 3 * d 4
  let invU := d 0 * d 1 * d 3 * d 4
  let invV := d 0 * d 1 * d 2 * d 4
  let invW := d 0 * d 1 * d 2 * d 3
  let a := -dx * d 4 * scalars.quarter * invS
  let b := -4 * d 0 * dxInv * invD ^ 2
  let aInv := -4 * d 0 * dxInv * invW
  let bInv := -dx * d 1 ^ 2 * scalars.quarter * invS
  let pairingInv := ν (1 / 10) + ν (1 / 20) * φ
  have hQuarter : (4 : R) * scalars.quarter = 1 := by
    change (4 : R) * ν (1 / 4) = 1
    rw [← map_ofNat ν 4, ← map_mul, show (4 : ℚ) * (1 / 4) = 1 by norm_num, map_one]
  have he := TriangleJetSeed.ofExteriorWith_secondPlusMonomials scalars x x r
    a b (d 1 * invU) (-(d 1 * invV)) aInv bInv pairingInv h hi di ℓ hQuarter i
  simpa only [goldenConicSeedReplay, TriangleJetSeed.ofExteriorWithPrefixReplay_eq,
    goldenSecondPlusCoefficients, scalars, d, X, x, r, dx, dxInv, invS, invD, invU, invV, invW,
    a, b, aInv, bInv, pairingInv, mul_pow, neg_mul, mul_assoc] using he

end SaariVerification.GoldenConicPolynomials
