import SaariVerification.FiniteTriangleProfileRing
import SaariVerification.FiniteTriangleFixedSlopeData
import SaariVerification.FiniteTriangleProportionalGolden

namespace SaariVerification.TriangleCoefficient

open Polynomial LocalizedRatio

/-- The conic input with the shape adjoined and the slope still a
polynomial variable. -/
noncomputable def terminalConicRatios (independent : Bool) :
    TriangleCoefficient → LocalizedRatio (AdjoinRoot (triangleTerminalProfilePolynomial independent))[X] :=
  let α := ofRing (C (AdjoinRoot.root (triangleTerminalProfilePolynomial independent)))
  let r := if independent then α else 1 - α
  let p := profileRatios independent r
  conicRatios p.1 p.2.1 p.2.2 (ofRing X)

private theorem terminalProfile_normalized_root {K : Type*} [Field K] [CharZero K]
    (independent : Bool) (α : K)
    (hα : (triangleTerminalProfilePolynomial independent).eval₂ (Int.castRingHom K) α = 0) :
    let r := if independent then α else 1 - α
    (triangleProfilePolynomial independent).eval₂ (Int.castRingHom K) r = 0 := by
  cases independent
  · have hφ : α ^ 2 - α - 1 = 0 := by
      change (polynomialOfCoefficients ([-1, -1, 1] : List ℤ)).eval₂ (Int.castRingHom K) α = 0 at hα
      rw [← eval_map, map_polynomialOfCoefficients, eval_polynomialOfCoefficients] at hα
      simp only [List.map_cons, List.map_nil, map_neg, map_one, hornerCoefficients, mul_zero, add_zero] at hα
      linear_combination hα
    intro r
    rw [eval₂_triangleProfilePolynomial, if_neg (by decide : false ≠ true),
      triangle_proportional_profile_factorization]
    have h : r ^ 2 - r - 1 = 0 := by
      change (1 - α) ^ 2 - (1 - α) - 1 = 0
      linear_combination hφ
    rw [h, zero_mul, zero_mul]
  · exact hα

set_option maxHeartbeats 9800000 in
/-- The denominators and seed values specialize throughout the
admissible conic chart. -/
theorem terminalConicRatios_specialize {K : Type*} [Field K] [CharZero K]
    (independent : Bool) (α q : K)
    (hα : (triangleTerminalProfilePolynomial independent).eval₂ (Int.castRingHom K) α = 0) :
    let r := if independent then α else 1 - α
    let p := normalizedProfileColumns independent r
    let V := terminalConicRatios independent
    let f := Polynomial.eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      (∀ i, Good f (V i)) ∧
        exteriorData (fun i => evaluate f (V i)) = conicFieldData p.1 p.2.1 p.2.2 q ∧
        TriangleJetScalars.AgreeThrough 7 (scalars (fun i => evaluate f (V i))) (TriangleJetScalars.ofField K) := by
  intro r p V f hD
  let H := triangleTerminalProfilePolynomial independent
  let z := ofRing (C (AdjoinRoot.root H))
  let t := if independent then z else 1 - z
  have hz : Represents f z α := by
    have h := Represents.ofRing (f := f) (C (AdjoinRoot.root H))
    have he : f (C (AdjoinRoot.root H)) = α := by
      change (C (AdjoinRoot.root H)).eval₂ (AdjoinRoot.lift (Int.castRingHom K) α hα) q = α
      rw [eval₂_C, AdjoinRoot.lift_root]
    exact he ▸ h
  have hOne : Represents f (1 : LocalizedRatio _) (1 : K) := by
    simpa only [Nat.cast_one] using Represents.numeral (f := f) 1
  have ht : Represents f t r := by
    cases independent
    · exact hOne.sub hz
    · exact hz
  obtain ⟨h₀, h₁, hW⟩ := profile_numerators_ne_zero_of_root independent r (terminalProfile_normalized_root independent α hα)
  obtain ⟨hx, hy, hz'⟩ := profileRatios_represents f independent t r ht (by norm_num) (by norm_num) h₀ h₁ hW
  have hq : Represents f (ofRing X) q := by
    have h := Represents.ofRing (f := f) X
    have he : f X = q := eval₂_X _ _
    exact he ▸ h
  exact conicRatios_specialize f _ _ _ _ _ _ _ _ hx hy hz' hq hD
    (fun a b _ _ h => fun he => h (Nat.cast_injective he))

/-- The conic jet polynomial in the localized shape-and-slope ring. -/
noncomputable def terminalClearedPotential (independent : Bool) (j : ℕ) :
    (Localization.Away (denominatorProduct (terminalConicRatios independent)))[X][X] :=
  let values := localizedValues (terminalConicRatios independent)
  (exteriorData values).clearedPotential (scalars values) j

set_option maxHeartbeats 8500000 in
/-- Recover the physical coefficient, including its exact scale multiplier,
for every angular value at a given admissible slope and scale. -/
theorem terminalClearedPotential_eval_of_conic {K : Type*} [Field K] [CharZero K]
    (independent : Bool) (α q : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial independent).eval₂ (Int.castRingHom K) α = 0) :
    let r := if independent then α else 1 - α
    let p := normalizedProfileColumns independent r
    let V := terminalConicRatios independent
    let f := Polynomial.eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      ∃ hf : f (denominatorProduct V) ≠ 0,
        let g : Localization.Away (denominatorProduct V) →+* K :=
          IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
        ∀ (ℓ : K) (j : ℕ), 2 ≤ j → j ≤ 5 →
          (terminalClearedPotential independent j).eval₂ (Polynomial.eval₂RingHom g (h : K)) ℓ =
            (h : K) ^ (j+1) * (TriangleJetCoefficients.calculate
              (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q (h : K) ℓ) (j+1)).potentialCoeff j := by
  intro r p V f hD
  obtain ⟨hGood, hData, hScalars⟩ := terminalConicRatios_specialize independent α q hα hD
  have hf := denominatorProduct_map_ne_zero V f hGood
  refine ⟨hf, ?_⟩
  intro g ℓ j _ hj
  obtain ⟨hC, hP⟩ := localization_maps_conic_ratios V f hf
  change ((exteriorData (localizedValues V)).clearedPotential (scalars (localizedValues V)) j).eval₂
    (Polynomial.eval₂RingHom g (h : K)) ℓ = _
  rw [clearedPotential_eval₂_of_conic g h ℓ q _ _ p.1 p.2.1 p.2.2
    (hP.trans hData) (hC.symm ▸ hScalars) j (by omega)]

set_option maxHeartbeats 8500000 in
/-- Vanishing of the physical jet gives vanishing of the corresponding
cleared conic polynomial after evaluation at the chart point. -/
theorem terminalClearedPotential_eq_zero_of_conic {K : Type*} [Field K] [CharZero K]
    (independent : Bool) (α q ℓ : K) (h : Kˣ)
    (hα : (triangleTerminalProfilePolynomial independent).eval₂ (Int.castRingHom K) α = 0) :
    let r := if independent then α else 1 - α
    let p := normalizedProfileColumns independent r
    let V := terminalConicRatios independent
    let f := Polynomial.eval₂RingHom (AdjoinRoot.lift (Int.castRingHom K) α hα) q
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q →
      ∃ hf : f (denominatorProduct V) ≠ 0,
        let g : Localization.Away (denominatorProduct V) →+* K :=
          IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
        ∀ j : ℕ, 2 ≤ j → j ≤ 5 →
          (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q (h : K) ℓ) (j + 1)).potentialCoeff j = 0 →
          (terminalClearedPotential independent j).eval₂ (Polynomial.eval₂RingHom g (h : K)) ℓ = 0 := by
  intro r p V f hD
  obtain ⟨hf, he⟩ := terminalClearedPotential_eval_of_conic independent α q h hα hD
  refine ⟨hf, ?_⟩
  intro g j h2 h5 hj
  rw [he ℓ j h2 h5, hj, mul_zero]

end SaariVerification.TriangleCoefficient
