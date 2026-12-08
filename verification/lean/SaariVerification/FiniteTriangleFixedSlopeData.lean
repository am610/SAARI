import SaariVerification.FiniteTriangleFixedSlope
import SaariVerification.FiniteTriangleConicScalarValues
import SaariVerification.FiniteTriangleObstructionMap

namespace SaariVerification.TriangleCoefficient

open LocalizedRatio Polynomial

deriving instance DecidableEq for TriangleExteriorPolynomialData

/-- The normalized circular columns and inner reciprocal vector over a field. -/
def normalizedProfileColumns {K : Type*} [Field K] (mode : Bool) (r : K) :
    (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) :=
  ((if mode then (triangleIndependentColumns r).1 else triangleProportionalColumn r),
    (if mode then (triangleIndependentColumns r).2 else triangleProportionalColumn r),
    triangleNormalizedReciprocals r)

def fixedSlopeFieldData {K : Type*} [Field K] (mode : Bool) (r : K) : TriangleExteriorPolynomialData K :=
  let p := normalizedProfileColumns mode r
  conicFieldData p.1 p.2.1 p.2.2 2

theorem fixedSlopeProfile_represents {K : Type*} [Field K] (f : ℤ →+* K) (mode : Bool) (r : K)
    (hp : (profileBasicFactors mode).eval₂ f r ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let g := eval₂RingHom f r
    let p := profileRatios mode (ofRing (Polynomial.X : ℤ[X]))
    let x := normalizedProfileColumns mode r
    (∀ i, Represents g (p.1 i) (x.1 i)) ∧ (∀ i, Represents g (p.2.1 i) (x.2.1 i)) ∧
      ∀ i, Represents g (p.2.2 i) (x.2.2 i) := by
  intro g p x
  obtain ⟨hr₀, hr₁, hW⟩ := profile_numerators_ne_zero_of_factor f mode r hp
  have hr : Represents g (ofRing (Polynomial.X : ℤ[X])) r := by
    have h := Represents.ofRing (f := g) (Polynomial.X : ℤ[X])
    rwa [show g Polynomial.X = r from eval₂_X _ _] at h
  exact profileRatios_represents g mode _ r hr h2 h3 hr₀ hr₁ hW

theorem small_numerals_injective_zmod (p : ℕ) (hp : 9 < p)
    (a b : ℕ) (ha : a ≤ 9) (hb : b ≤ 9) (h : a ≠ b) : (a : ZMod p) ≠ (b : ZMod p) := by
  intro he
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (ha.trans_lt hp), ZMod.val_natCast_of_lt (hb.trans_lt hp)] at hv
  exact h hv

theorem fixedSlopeRatios_specialize_of_conic {K : Type*} [Field K] (f : ℤ →+* K)
    (mode : Bool) (r : K) (hp : (profileBasicFactors mode).eval₂ f r ≠ 0)
    (hSmall : ∀ a b : ℕ, a ≤ 9 → b ≤ 9 → a ≠ b → (a : K) ≠ (b : K))
    (hConic : let p := normalizedProfileColumns mode r
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 (2 : K)) :
    let g := eval₂RingHom f r
    let V := fixedSlopeRatios mode
    (∀ i, Good g (V i)) ∧ exteriorData (fun i => evaluate g (V i)) = fixedSlopeFieldData mode r ∧
      scalars (fun i => evaluate g (V i)) = fieldScalarsThroughSeven K := by
  intro g V
  have h2 : (2 : K) ≠ 0 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using (hSmall 2 0 (by decide) (by decide) (by decide))
  have h3 : (3 : K) ≠ 0 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using (hSmall 3 0 (by decide) (by decide) (by decide))
  obtain ⟨hx, hy, hz⟩ := fixedSlopeProfile_represents f mode r hp h2 h3
  have hq : Represents g (2 : LocalizedRatio ℤ[X]) (2 : K) := by
    simpa only [Nat.cast_ofNat] using (Represents.numeral (f := g) 2)
  obtain ⟨hGood, hData, _⟩ := conicRatios_specialize g _ _ _ _ _ _ _ _ hx hy hz hq hConic hSmall
  exact ⟨hGood, hData, scalars_conicRatios_eq g _ _ _ _⟩

/-- A checked certificate supplies a nonzero value of the obstruction
at one admissible residue of the fixed-slope profile. -/
theorem fixedSlopeResidue_of_certificate (p : ℕ) [Fact p.Prime] (hp : 20 < p)
    (mode : Bool) (r : ZMod p) (W : TriangleModularCertificate p) (hW : W.Verified)
    (hProfile : (profileBasicFactors mode).eval₂ (Int.castRingHom (ZMod p)) r ≠ 0)
    (hConic : let u := normalizedProfileColumns mode r
      ConicDenominatorsNonzero u.1 u.2.1 u.2.2 (2 : ZMod p))
    (hData : fixedSlopeFieldData mode r = W.data) :
    let V := fixedSlopeRatios mode
    let f := eval₂RingHom (Int.castRingHom (ZMod p)) r
    ∃ hD : f (denominatorProduct V) ≠ 0,
      (IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hD) :
        Localization.Away (denominatorProduct V) →+* ZMod p) (localizedObstruction V) ≠ 0 := by
  intro V f
  obtain ⟨hG, hD, hC⟩ := fixedSlopeRatios_specialize_of_conic (Int.castRingHom (ZMod p)) mode r hProfile
    (small_numerals_injective_zmod p (by omega)) hConic
  have hd : f (denominatorProduct V) ≠ 0 := denominatorProduct_map_ne_zero V f hG
  exact ⟨hd, localizedObstruction_ne_zero_of_certificate p hp V f hd W hW (hD.trans hData)
    (hC.symm ▸ fieldScalarsThroughSeven_agrees (ZMod p))⟩

/-- An admissible residue where the fixed-slope obstruction is nonzero. -/
def FixedSlopeResidueNonzero (p : ℕ) [Fact p.Prime] (mode : Bool) (r : ZMod p) : Prop :=
  let V := fixedSlopeRatios mode
  let f := eval₂RingHom (Int.castRingHom (ZMod p)) r
  ∃ hD : f (denominatorProduct V) ≠ 0,
    (IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hD) :
      Localization.Away (denominatorProduct V) →+* ZMod p) (localizedObstruction V) ≠ 0

end SaariVerification.TriangleCoefficient
