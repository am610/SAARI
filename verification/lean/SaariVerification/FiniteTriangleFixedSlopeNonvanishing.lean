import SaariVerification.FiniteTriangleFixedSlopeData

namespace SaariVerification.TriangleCoefficient

open LocalizedRatio Polynomial
open scoped BigOperators

set_option maxRecDepth 6200 in
set_option maxHeartbeats 15600000 in
/-- The residue resultants imply admissibility and nonvanishing at slope
two for every characteristic-zero realization of the profile. -/
theorem fixedSlopeFieldNonvanishing_of_split {F K ι : Type*}
    [Field F] [Field K] [CharZero K] [Fintype ι]
    (mode : Bool) (red : ℤ →+* F) (rs : ι → F)
    (hSplit : (triangleProfilePolynomial mode).map red = ∏ i, (X - C (rs i)))
    (hDen : ∀ i, (denominatorProduct (fixedSlopeRatios mode)).eval₂ red (rs i) ≠ 0)
    (hObs : ∀ i, (IsLocalization.Away.lift (denominatorProduct (fixedSlopeRatios mode))
      (g := eval₂RingHom red (rs i)) (isUnit_iff_ne_zero.mpr (hDen i)) :
      Localization.Away (denominatorProduct (fixedSlopeRatios mode)) →+* F)
        (localizedObstruction (fixedSlopeRatios mode)) ≠ 0)
    (r : K) (hr : (triangleProfilePolynomial mode).eval₂ (Int.castRingHom K) r = 0) :
    let p := normalizedProfileColumns mode r
    ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) ∧
      (fixedSlopeFieldData mode r).resultantObstruction (fieldScalarsThroughSeven K) ≠ 0 := by
  intro p
  let f := eval₂RingHom (Int.castRingHom K) r
  let V := fixedSlopeRatios mode
  obtain ⟨hd, hN⟩ := fixedSlopeObstruction_ne_zero_of_split mode red (Int.castRingHom K)
    Int.cast_injective rs hSplit hDen hObs r hr
  let g : Localization.Away (denominatorProduct V) →+* K :=
    IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hd)
  have hG (i : TriangleCoefficient) : Good f (V i) := by
    change f (V i).denominator ≠ 0
    intro he
    obtain ⟨b, hb⟩ := denominator_dvd_product V i
    have hb₀ := congrArg f hb
    rw [map_mul, he, zero_mul] at hb₀
    exact hd hb₀
  have hp := profileBasicFactors_ne_zero_of_root mode r hr
  obtain ⟨hx, hy, hz⟩ := fixedSlopeProfile_represents (Int.castRingHom K) mode r hp (by norm_num) (by norm_num)
  let P := profileRatios mode (ofRing (Polynomial.X : ℤ[X]))
  have hq : Represents f (2 : LocalizedRatio ℤ[X]) (2 : K) := by
    simpa only [Nat.cast_ofNat] using (Represents.numeral (f := f) 2)
  have hConic : ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K) :=
    conicDenominatorsNonzero_of_good f P.1 P.2.1 P.2.2 2 p.1 p.2.1 p.2.2 2 hx hy hz hq hG
  have hSmall (a b : ℕ) (_ : a ≤ 9) (_ : b ≤ 9) (he : a ≠ b) : (a : K) ≠ (b : K) :=
    fun h => he (Nat.cast_injective h)
  obtain ⟨_, hData, hC⟩ := fixedSlopeRatios_specialize_of_conic (Int.castRingHom K) mode r hp hSmall hConic
  have hMap := localization_maps_conic_ratios V f hd
  have hN' : g (localizedObstruction V) ≠ 0 := hN
  unfold localizedObstruction at hN'
  rw [TriangleExteriorPolynomialData.map_resultantObstruction, hMap.1, hMap.2, hData, hC] at hN'
  exact ⟨hConic, hN'⟩

end SaariVerification.TriangleCoefficient
