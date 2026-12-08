import SaariVerification.FiniteTriangleConicFactors
import SaariVerification.FiniteTriangleConicRatios
import SaariVerification.FiniteTrianglePrefixReplay
import SaariVerification.FiniteTriangleProportionalGolden

namespace SaariVerification

/-- The slope factors in the canonical golden chart. -/
def goldenConicSlopeFactors {R : Type*} [CommRing R] (third φ q : R) : Fin 5 → R :=
  let t := φ - 1
  let z := third * φ
  ![q * (q - 1) * (q - t), q ^ 2 - t, q ^ 2 - 2 * q + t, q ^ 2 - 2 * t * q + t,
    q ^ 4 - 4 * z * q ^ 3 + (-2 * t + 4 * z * (1 + t)) * q ^ 2 - 4 * z * t * q + t ^ 2]

def goldenConicDenominator {R : Type*} [CommRing R] (third φ q : R) : R :=
  let d := goldenConicSlopeFactors third φ q
  d 0 * d 1 * d 2 * d 3 * d 4

theorem goldenConicDenominator_eq_boundary {K : Type*} [Field K] [CharZero K] (φ q : K)
    (hφ : φ ^ 2 - φ - 1 = 0) :
    goldenConicDenominator (1 / 3 : K) φ q = finiteTriangleGoldenBoundary φ q := by
  change q * (q - 1) * (q - (φ - 1)) * (q ^ 2 - (φ - 1)) * (q ^ 2 - 2 * q + (φ - 1)) *
    (q ^ 2 - 2 * (φ - 1) * q + (φ - 1)) *
    (q ^ 4 - 4 * ((1 / 3 : K) * φ) * q ^ 3 +
      (-2 * (φ - 1) + 4 * ((1 / 3 : K) * φ) * (1 + (φ - 1))) * q ^ 2 -
      4 * ((1 / 3 : K) * φ) * (φ - 1) * q + (φ - 1) ^ 2) = _
  have hU : q ^ 2 - 2 * q + (φ - 1) = (q - φ) * (q + φ - 2) := by linear_combination hφ
  rw [hU]
  unfold finiteTriangleGoldenBoundary
  have hT : (φ - 1) ^ 2 = 2 - φ := by linear_combination hφ
  have hQ : (q ^ 4 - 4 * ((1 / 3 : K) * φ) * q ^ 3 +
      (-2 * (φ - 1) + 4 * ((1 / 3 : K) * φ) * (1 + (φ - 1))) * q ^ 2 -
      4 * ((1 / 3 : K) * φ) * (φ - 1) * q + (φ - 1) ^ 2) =
      q ^ 4 - (4 / 3 : K) * φ * q ^ 3 + ((10 / 3 : K) - (2 / 3 : K) * φ) * q ^ 2 -
        (4 / 3 : K) * q + 2 - φ := by
    rw [hT]
    linear_combination ((4 / 3 : K) * q ^ 2 - (4 / 3 : K) * q) * hφ
  rw [hQ]
  ring

/-- Build the canonical golden seed using ring operations and two
formal inverses. This form can be evaluated in a polynomial ring. -/
def goldenConicSeedReplay {R : Type*} [CommRing R] (ν : ℚ →+* R)
    (φ q h hi di ℓ : R) : TriangleJetSeed R :=
  let C := (TriangleJetScalars.ofField ℚ).map ν
  let d := goldenConicSlopeFactors C.third φ q
  let X := -C.third * (2 + φ)
  let x : Fin 3 → R := ![X, X + 1, X + 1 + φ]
  let reciprocals : Fin 3 → R := ![1, 1 - φ, φ - 2]
  let dx := 1 + φ
  let dxInv := 2 - φ
  let invS := d 1 * d 2 * d 3 * d 4 * di
  let invD := d 0 * d 2 * d 3 * d 4 * di
  let invU := d 0 * d 1 * d 3 * d 4 * di
  let invV := d 0 * d 1 * d 2 * d 4 * di
  let invW := d 0 * d 1 * d 2 * d 3 * di
  let a := -dx * d 4 * C.quarter * invS
  let b := -4 * d 0 * dxInv * invD ^ 2
  let aInv := -4 * d 0 * dxInv * invW
  let bInv := -dx * d 1 ^ 2 * C.quarter * invS
  let pairingInv := ν (1 / 10) + ν (1 / 20) * φ
  TriangleJetSeed.ofExteriorWithPrefixReplay C x x reciprocals
    ![d 1 * invU * hi, -(d 1 * invV) * hi, hi]
    a (h ^ 2 * b) ℓ aInv (hi ^ 2 * bInv) pairingInv

theorem golden_pairingDeterminant {K : Type*} [Field K] [CharZero K] (φ : K)
    (hφ : φ ^ 2 - φ - 1 = 0) :
    TriangleJetSeed.secondPlusDeterminant (triangleColumnFromDifferences 1 φ)
      (![1, 1 - φ, φ - 2] : Fin 3 → K) = 12 - 4 * φ := by
  unfold TriangleJetSeed.secondPlusDeterminant
  simp only [triangleWeightedForce, triangleColumnFromDifferences, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, one_pow]
  linear_combination (2 * φ ^ 3 - 5 * φ ^ 2 + 5 * φ + 3) * hφ

/-- The field values of the four conic parameters in the golden chart. -/
theorem goldenConic_parameters {K : Type*} [Field K] [CharZero K] (φ q : K)
    (hφ : φ ^ 2 - φ - 1 = 0) :
    let x := triangleColumnFromDifferences (1 : K) φ
    let r : Fin 3 → K := ![1, 1 - φ, φ - 2]
    let d := goldenConicSlopeFactors (1 / 3 : K) φ q
    let P := TriangleCoefficient.conicFieldData x x r q
    TriangleCoefficient.ConicDenominatorsNonzero x x r q →
      P.exteriorFactor = ![d 1 / d 2, -(d 1 / d 3), 1] ∧
      P.a = -(1 + φ) * d 4 / (4 * d 0) ∧
      P.bScale = -4 * d 0 / ((1 + φ) * d 1 ^ 2) ∧
      P.pairingInv = 1 / 10 + φ / 20 ∧ goldenConicDenominator (1 / 3 : K) φ q ≠ 0 := by
  intro x r d P hGeom
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let b := (u ^ 2 - 1) / (x 2 - x 0)
  obtain ⟨hx, hy, hDen, hu, hv, hb, ha, hPair⟩ := hGeom
  change u ≠ 0 at hu
  change v ≠ 0 at hv
  change b ≠ 0 at hb
  change x 2 + b⁻¹ ≠ 0 at ha
  have hx' : x 2 - x 0 = 1 + φ := by
    change (-(2 * 1 + φ) / 3 + 1 + φ) - (-(2 * 1 + φ) / 3) = 1 + φ
    ring
  have hy' : x 2 - x 1 = φ := by
    change (-(2 * 1 + φ) / 3 + 1 + φ) - (-(2 * 1 + φ) / 3 + 1) = φ
    ring
  have hc : c = φ := by
    change (x 2 - x 0) / (x 2 - x 1) = _
    rw [hx', hy', div_eq_iff (hy' ▸ hy)]
    linear_combination -hφ
  have hφInv : φ⁻¹ = φ - 1 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hφ
  have hz : x 2 / (x 2 - x 0) = (1 / 3 : K) * φ := by
    apply (div_eq_iff hx).2
    rw [hx']
    change -(2 * 1 + φ) / 3 + 1 + φ = 1 / 3 * φ * (1 + φ)
    linear_combination -(1 / 3 : K) * hφ
  have hD : d 1 ≠ 0 := by
    have he : 1 - c * q ^ 2 = -c * d 1 := by
      rw [hc]
      change 1 - φ * q ^ 2 = -φ * (q ^ 2 - (φ - 1))
      linear_combination -hφ
    exact right_ne_zero_of_mul (he ▸ hDen)
  have hFact := finiteTriangleConic_factored_parameters (x 2 - x 0) (x 2) c q hx
    (hc.symm ▸ (hy' ▸ hy)) hDen hb
  rw [show c⁻¹ = φ - 1 by rw [hc, hφInv], hz] at hFact
  obtain ⟨hU, hV, hB', hA'⟩ := hFact
  change u = d 2 / d 1 at hU
  change v = -d 3 / d 1 at hV
  have hB : b = -4 * d 0 / ((1 + φ) * d 1 ^ 2) := hB'.trans (by rw [hx']; rfl)
  have hA : x 2 + b⁻¹ = -(1 + φ) * d 4 / (4 * d 0) := hA'.trans (by rw [hx']; rfl)
  have hS : d 0 ≠ 0 := by intro he; exact hb (by rw [hB, he, mul_zero, zero_div])
  have hUn : d 2 ≠ 0 := by intro he; exact hu (by rw [hU, he, zero_div])
  have hVn : d 3 ≠ 0 := by intro he; exact hv (by rw [hV, he, neg_zero, zero_div])
  have hW : d 4 ≠ 0 := by intro he; exact ha (by rw [hA, he, mul_zero, zero_div])
  refine ⟨?_, hA, hB, ?_, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hS hD) hUn) hVn) hW⟩
  · change (![u⁻¹, v⁻¹, 1] : Fin 3 → K) = _
    rw [hU, hV, inv_div, neg_div, inv_neg, inv_div]
  · change (TriangleJetSeed.secondPlusDeterminant x r)⁻¹ = _
    rw [golden_pairingDeterminant φ hφ]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -(1 / 5 : K) * hφ

private theorem goldenConic_inverse_factor {K : Type*} [Field K] (a b d : K)
    (hd : d ≠ 0) (he : a * b = d) : b * d⁻¹ = a⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, he, mul_inv_cancel₀ hd]

private theorem goldenConic_map_scalars {K : Type*} [Field K] [CharZero K] :
    (TriangleJetScalars.ofField ℚ).map (Rat.castHom K) = TriangleJetScalars.ofField K := by
  simp only [TriangleJetScalars.map, TriangleJetScalars.ofField, Function.comp_def, map_div₀, map_one,
    map_ofNat, map_mul, map_add, map_sub, map_natCast]

set_option maxHeartbeats 3000000 in
/-- The division-free prescription specializes to the original golden
conic seed when its formal inverses take their admissible values. -/
theorem goldenConicSeedReplay_specialize {K : Type*} [Field K] [CharZero K] (φ q h ℓ : K)
    (hφ : φ ^ 2 - φ - 1 = 0) :
    let x := triangleColumnFromDifferences (1 : K) φ
    let r : Fin 3 → K := ![1, 1 - φ, φ - 2]
    TriangleCoefficient.ConicDenominatorsNonzero x x r q →
      goldenConicSeedReplay (Rat.castHom K) φ q h h⁻¹ (goldenConicDenominator (1 / 3 : K) φ q)⁻¹ ℓ =
        TriangleJetSeed.ofConic x x r q h ℓ := by
  intro x r hGeom
  let d := goldenConicSlopeFactors (1 / 3 : K) φ q
  let den := goldenConicDenominator (1 / 3 : K) φ q
  let ea := -(1 + φ) * d 4 / (4 * d 0)
  let eb := -4 * d 0 / ((1 + φ) * d 1 ^ 2)
  let P := TriangleCoefficient.conicFieldData x x r q
  obtain ⟨hEx, hA, hB, hP, hDen⟩ := goldenConic_parameters φ q hφ hGeom
  change den ≠ 0 at hDen
  change d 0 * d 1 * d 2 * d 3 * d 4 ≠ 0 at hDen
  have hS := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hDen)))
  have hD := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hDen)))
  have hW := right_ne_zero_of_mul hDen
  have hdx : (1 + φ) * (2 - φ) = 1 := by linear_combination -hφ
  have hdx₀ : (1 + φ) ≠ 0 := by intro he; rw [he, zero_mul] at hdx; exact zero_ne_one hdx
  have hdxInv : 2 - φ = (1 + φ)⁻¹ := (inv_eq_of_mul_eq_one_right hdx).symm
  have hInv (a b : K) (he : a * b = d 0 * d 1 * d 2 * d 3 * d 4) :
      b * den⁻¹ = a⁻¹ := goldenConic_inverse_factor a b den hDen he
  have hSInv := hInv (d 0) (d 1 * d 2 * d 3 * d 4) (by ring)
  have hDInv := hInv (d 1) (d 0 * d 2 * d 3 * d 4) (by ring)
  have hUInv := hInv (d 2) (d 0 * d 1 * d 3 * d 4) (by ring)
  have hVInv := hInv (d 3) (d 0 * d 1 * d 2 * d 4) (by ring)
  have hWInv := hInv (d 4) (d 0 * d 1 * d 2 * d 3) (by ring)
  have hPair : 1 / 10 + (1 / 20 : K) * φ = P.pairingInv := by
    rw [hP]
    ring
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let a := x 2 + bs⁻¹
  change a = ea at hA
  change bs = eb at hB
  have hE : (![d 1 * (d 2)⁻¹ * h⁻¹, -(d 1 * (d 3)⁻¹) * h⁻¹, h⁻¹] : Fin 3 → K) =
      ![(h * u)⁻¹, (h * v)⁻¹, h⁻¹] := by
    change (![u⁻¹, v⁻¹, 1] : Fin 3 → K) = _ at hEx
    have hu : u⁻¹ = d 1 / d 2 := congrFun hEx 0
    have hv : v⁻¹ = -(d 1 / d 3) := congrFun hEx 1
    rw [mul_inv_rev, mul_inv_rev, hu, hv, div_eq_mul_inv, div_eq_mul_inv]
  have hAi : -4 * d 0 * (1 + φ)⁻¹ * (d 4)⁻¹ = ea⁻¹ := by
    simp only [ea, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_neg]
    ring
  have hBi : -(1 + φ) * d 1 ^ 2 * (1 / 4 : K) * (d 0)⁻¹ = eb⁻¹ := by
    unfold eb
    field_simp [hdx₀, hS, hD]
    ring
  have hAf : -(1 + φ) * d 4 * (1 / 4 : K) * (d 0)⁻¹ = ea := by
    simp only [ea, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hBf : -4 * d 0 * (1 + φ)⁻¹ * ((d 1)⁻¹) ^ 2 = eb := by
    unfold eb
    rw [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  let xx : Fin 3 → K := ![-(1 / 3 : K) * (2 + φ), -(1 / 3 : K) * (2 + φ) + 1,
      -(1 / 3 : K) * (2 + φ) + 1 + φ]
  have hX : xx = x := by
    have h : -(1 / 3 : K) * (2 + φ) = -(2 * 1 + φ) / 3 := by ring
    unfold xx
    rw [h]
    rfl
  unfold goldenConicSeedReplay
  rw [goldenConic_map_scalars, TriangleJetSeed.ofExteriorWithPrefixReplay_eq]
  simp only [map_div₀, map_one, map_ofNat]
  change TriangleJetSeed.ofExteriorWith (TriangleJetScalars.ofField K) xx xx r
    ![d 1 * (d 0 * d 1 * d 3 * d 4 * den⁻¹) * h⁻¹,
      -(d 1 * (d 0 * d 1 * d 2 * d 4 * den⁻¹)) * h⁻¹, h⁻¹]
    (-(1 + φ) * d 4 * (1 / 4 : K) * (d 1 * d 2 * d 3 * d 4 * den⁻¹))
    (h ^ 2 * (-4 * d 0 * (2 - φ) * (d 0 * d 2 * d 3 * d 4 * den⁻¹) ^ 2)) ℓ
    (-4 * d 0 * (2 - φ) * (d 0 * d 1 * d 2 * d 3 * den⁻¹))
    (h⁻¹ ^ 2 * (-(1 + φ) * d 1 ^ 2 * (1 / 4 : K) * (d 1 * d 2 * d 3 * d 4 * den⁻¹)))
    (1 / 10 + (1 / 20 : K) * φ) = _
  rw [hX, hSInv, hDInv, hUInv, hVInv, hWInv, hdxInv, hE, hAf, hAi, hBf, hBi, hPair, ← hA, ← hB]
  have hBinv : h⁻¹ ^ 2 * bs⁻¹ = (h ^ 2 * bs)⁻¹ := by rw [mul_inv_rev, inv_pow, mul_comm]
  rw [hBinv, show P.pairingInv = (TriangleJetSeed.secondPlusDeterminant x r)⁻¹ from rfl,
    TriangleJetSeed.ofExteriorWith_ofField]
  rfl

theorem map_goldenConicSlopeFactors {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (third φ q : R) (i : Fin 5) :
    f (goldenConicSlopeFactors third φ q i) = goldenConicSlopeFactors (f third) (f φ) (f q) i := by
  fin_cases i <;>
    simp [goldenConicSlopeFactors, map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat]

set_option maxHeartbeats 4500000 in
/-- Specialization commutes with the division-free golden seed. -/
theorem map_goldenConicSeedReplay {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ν : ℚ →+* R) (φ q h hi di ℓ : R) :
    (goldenConicSeedReplay ν φ q h hi di ℓ).map f =
      goldenConicSeedReplay (f.comp ν) (f φ) (f q) (f h) (f hi) (f di) (f ℓ) := by
  unfold goldenConicSeedReplay
  rw [TriangleJetSeed.ofExteriorWithPrefixReplay_eq, TriangleJetSeed.ofExteriorWithPrefixReplay_eq,
    TriangleJetSeed.map_ofExteriorWith]
  congr 1
  all_goals first
    | rfl
    | funext i
      fin_cases i <;> simp [TriangleJetScalars.map, Function.comp_def, map_goldenConicSlopeFactors, map_ofNat]
    | simp [TriangleJetScalars.map, map_goldenConicSlopeFactors, map_ofNat]

/-- The potential jet computed from the golden seed in a coefficient ring. -/
def goldenConicPotentialReplay {R : Type*} [CommRing R] (ν : ℚ →+* R)
    (φ q h hi di ℓ : R) (j : ℕ) : R :=
  let C := (TriangleJetScalars.ofField ℚ).map ν
  let S := goldenConicSeedReplay ν φ q h hi di ℓ
  (TriangleJetCoefficients.ofReplayTable (TriangleJetCoefficients.calculateWithReplayTable C S (j + 1))).potentialCoeff j

/-- The executable symbolic value specializes to the conic potential equation. -/
theorem map_goldenConicPotentialReplay {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (f : R →+* K) (ν : ℚ →+* R) (φ q h hi di ℓ : R) (j : ℕ)
    (hφ : f φ ^ 2 - f φ - 1 = 0) (hhi : f hi = (f h)⁻¹)
    (hdi : f di = (goldenConicDenominator (1 / 3 : K) (f φ) (f q))⁻¹)
    (hGeom : let x := triangleColumnFromDifferences (1 : K) (f φ)
      TriangleCoefficient.ConicDenominatorsNonzero x x ![1, 1 - f φ, f φ - 2] (f q)) :
    let x := triangleColumnFromDifferences (1 : K) (f φ)
    f (goldenConicPotentialReplay ν φ q h hi di ℓ j) =
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x x ![1, 1 - f φ, f φ - 2]
        (f q) (f h) (f ℓ)) (j + 1)).potentialCoeff j := by
  intro x
  have hν : f.comp ν = Rat.castHom K := Subsingleton.elim _ _
  have hC : ((TriangleJetScalars.ofField ℚ).map ν).map f = TriangleJetScalars.ofField K := by
    change (TriangleJetScalars.ofField ℚ).map (f.comp ν) = _
    rw [hν, goldenConic_map_scalars]
  unfold goldenConicPotentialReplay
  rw [TriangleJetCoefficients.potentialCoeff_replayWith_ring_eq,
    TriangleJetCoefficients.map_potentialCoeff, TriangleJetCoefficients.map_calculateWith,
    map_goldenConicSeedReplay f ν, hhi, hdi, hν,
    goldenConicSeedReplay_specialize _ _ _ _ hφ hGeom, hC, TriangleJetCoefficients.calculateWith_ofField]

end SaariVerification
