import SaariVerification.FiniteTriangleFixedSlopeData
import SaariVerification.AlgebraicallyClosedPolynomialValues

namespace SaariVerification.TriangleCoefficient

open Polynomial LocalizedRatio

private theorem map_centeredColumn {k K : Type*} [Field k] [Field K] (f : k →+* K) (a b : k) :
    f ∘ triangleColumnFromDifferences a b = triangleColumnFromDifferences (f a) (f b) := by
  have h : f (-(2 * a + b) / 3) = -(2 * f a + f b) / 3 := by
    rw [map_div₀, map_neg, map_add, map_mul, map_ofNat, map_ofNat]
  funext i
  fin_cases i
  · exact h
  · change f (-(2 * a + b) / 3 + a) = _
    rw [map_add, h]
    rfl
  · change f (-(2 * a + b) / 3 + a + b) = _
    rw [map_add, map_add, h]
    rfl

theorem map_normalizedProfileColumns {k K : Type*} [Field k] [Field K] (f : k →+* K) (mode : Bool) (r : k) :
    let p := normalizedProfileColumns mode r
    let P := normalizedProfileColumns mode (f r)
    (f ∘ p.1 = P.1) ∧ (f ∘ p.2.1 = P.2.1) ∧ (f ∘ p.2.2 = P.2.2) := by
  intro p P
  let z := triangleNormalizedReciprocals r
  let Z := triangleNormalizedReciprocals (f r)
  have hz (i : Fin 3) : f (z i) = Z i := by
    fin_cases i
    · exact map_one f
    · rfl
    · change f (-1 - r) = -1 - f r
      rw [map_sub, map_neg, map_one]
  have hZ : f ∘ z = Z := funext hz
  cases mode
  · let a := ((z 2)⁻¹ ^ 2 - (z 1)⁻¹ ^ 2 - 1) / 2
    let A := ((Z 2)⁻¹ ^ 2 - (Z 1)⁻¹ ^ 2 - 1) / 2
    have h : f a = A := by
      dsimp only [a, A]
      rw [map_div₀, map_sub, map_sub, map_pow, map_pow, map_inv₀, map_inv₀, hz, hz, map_one, map_ofNat]
    have he := map_centeredColumn f 1 a
    rw [map_one, h] at he
    exact ⟨he, he, hZ⟩
  · let w (i : Fin 3) := z i ^ 3
    let W (i : Fin 3) := Z i ^ 3
    let d (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
    let D (i : Fin 3) := W i * (W (i + 1) - W (i + 2))
    have hd (i : Fin 3) : f (d i) = D i := by
      dsimp only [d, D, w, W]
      simp only [map_mul, map_sub, map_pow, hz]
    let b := d 1 / d 0
    let B := D 1 / D 0
    have hB : f b = B := by dsimp only [b, B]; rw [map_div₀, hd, hd]
    let a := (z 1)⁻¹ ^ 2 / b
    let A := (Z 1)⁻¹ ^ 2 / B
    have hA : f a = A := by dsimp only [a, A]; rw [map_div₀, map_pow, map_inv₀, hz, hB]
    have hx := map_centeredColumn f 1 a
    have hy := map_centeredColumn f 1 b
    rw [map_one, hA] at hx
    rw [map_one, hB] at hy
    exact ⟨hx, hy, hZ⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 22400000 in
/-- A conic of transcendental slope cannot satisfy the required jet equations
when the obstruction is nonzero on the fixed test slope over the ground field. -/
theorem transcendental_conic_slope_false {k K : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [Algebra k K]
    (mode : Bool) (r q ℓ : K) (h : Kˣ)
    (hr : (triangleProfilePolynomial mode).eval₂ (Int.castRingHom K) r = 0)
    (hq : q ∉ (algebraMap k K).range)
    (hGeom : let p := normalizedProfileColumns mode r
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 q)
    (hJets : let p := normalizedProfileColumns mode r
      ∀ j : ℕ, j = 2 ∨ j = 4 ∨ j = 6 →
        (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic p.1 p.2.1 p.2.2 q (h : K) ℓ) (j + 1)).potentialCoeff j = 0)
    (hFixed : ∀ r₀ : k, (triangleProfilePolynomial mode).eval₂ (Int.castRingHom k) r₀ = 0 →
      let p := normalizedProfileColumns mode r₀
      ConicDenominatorsNonzero p.1 p.2.1 p.2.2 2 ∧
        (conicFieldData p.1 p.2.1 p.2.2 2).resultantObstruction (fieldScalarsThroughSeven k) ≠ 0) : False := by
  let a := algebraMap k K
  let pZ := triangleProfilePolynomial mode
  let pk := pZ.map (Int.castRingHom k)
  have hc : a.comp (Int.castRingHom k) = Int.castRingHom K := by
    apply RingHom.ext
    intro n
    exact map_intCast a n
  have hpk : pk.Monic := (triangleProfilePolynomial_monic mode).map _
  have hRoot : aeval r pk = 0 := by
    change (pZ.map (Int.castRingHom k)).eval₂ a r = 0
    rw [eval₂_map, hc]
    exact hr
  obtain ⟨r₀, hr₀⟩ := isAlgebraic_in_algebraMap_range (show IsAlgebraic k r from ⟨pk, hpk.ne_zero, hRoot⟩)
  have hZ₀ : pZ.eval₂ (Int.castRingHom k) r₀ = 0 := by
    apply (RingHom.injective a)
    rw [hom_eval₂ pZ (Int.castRingHom k) a, hc, hr₀, map_zero]
    exact hr
  let p := normalizedProfileColumns mode r₀
  let P := normalizedProfileColumns mode r
  obtain ⟨hpX, hpY, hpZ⟩ := map_normalizedProfileColumns a mode r₀
  rw [hr₀] at hpX hpY hpZ
  let x (i : Fin 3) := ofRing (Polynomial.C (p.1 i))
  let y (i : Fin 3) := ofRing (Polynomial.C (p.2.1 i))
  let z (i : Fin 3) := ofRing (Polynomial.C (p.2.2 i))
  let slope := ofRing (Polynomial.X : k[X])
  let V := conicRatios x y z slope
  let D := denominatorProduct V
  let f := eval₂RingHom a q
  let g := eval₂RingHom (RingHom.id k) (2 : k)
  have hCq (t : k) : f (Polynomial.C t) = a t := eval₂_C _ _
  have hC2 (t : k) : g (Polynomial.C t) = t := eval₂_C _ _
  have hx (i : Fin 3) : Represents f (x i) (P.1 i) := by
    have he := Represents.ofRing (f := f) (Polynomial.C (p.1 i))
    rw [hCq, show a (p.1 i) = P.1 i from congrFun hpX i] at he
    exact he
  have hy (i : Fin 3) : Represents f (y i) (P.2.1 i) := by
    have he := Represents.ofRing (f := f) (Polynomial.C (p.2.1 i))
    rw [hCq, show a (p.2.1 i) = P.2.1 i from congrFun hpY i] at he
    exact he
  have hz (i : Fin 3) : Represents f (z i) (P.2.2 i) := by
    have he := Represents.ofRing (f := f) (Polynomial.C (p.2.2 i))
    rw [hCq, show a (p.2.2 i) = P.2.2 i from congrFun hpZ i] at he
    exact he
  have hq' : Represents f slope q := by
    have he := Represents.ofRing (f := f) (Polynomial.X : k[X])
    rwa [show f Polynomial.X = q from eval₂_X _ _] at he
  obtain ⟨hGood, hData, hScalars⟩ := conicRatios_specialize f x y z slope P.1 P.2.1 P.2.2 q
    hx hy hz hq' hGeom (fun _ _ _ _ hn he => hn (Nat.cast_injective he))
  have hf : f D ≠ 0 := denominatorProduct_map_ne_zero V f hGood
  have hZero := localizedObstruction_eq_zero_of_conic V f hf h ℓ q P.1 P.2.1 P.2.2 hData hScalars hJets
  obtain ⟨hG₀, hN₀⟩ := hFixed r₀ hZ₀
  have hx₀ (i : Fin 3) : Represents g (x i) (p.1 i) := by
    have h := Represents.ofRing (f := g) (Polynomial.C (p.1 i))
    rwa [hC2] at h
  have hy₀ (i : Fin 3) : Represents g (y i) (p.2.1 i) := by
    have h := Represents.ofRing (f := g) (Polynomial.C (p.2.1 i))
    rwa [hC2] at h
  have hz₀ (i : Fin 3) : Represents g (z i) (p.2.2 i) := by
    have h := Represents.ofRing (f := g) (Polynomial.C (p.2.2 i))
    rwa [hC2] at h
  have hg' : Represents g slope (2 : k) := by
    have he := Represents.ofRing (f := g) (Polynomial.X : k[X])
    rwa [show g Polynomial.X = (2 : k) from eval₂_X _ _] at he
  obtain ⟨hGood₀, hD₀, _⟩ := conicRatios_specialize g x y z slope p.1 p.2.1 p.2.2 2
    hx₀ hy₀ hz₀ hg' hG₀ (fun _ _ _ _ hn he => hn (Nat.cast_injective he))
  have hg : g D ≠ 0 := denominatorProduct_map_ne_zero V g hGood₀
  let m : Localization.Away D →+* k := IsLocalization.Away.lift D (g := g) (isUnit_iff_ne_zero.mpr hg)
  have hSpecial : m (localizedObstruction V) = 0 :=
    localized_specialization_eq_zero_of_injective_eval D a (RingHom.id k) q 2 hf hg
      (eval₂RingHom_injective_of_not_ground q hq) (localizedObstruction V) hZero
  have hMaps := localization_maps_conic_ratios V g hg
  unfold localizedObstruction at hSpecial
  rw [TriangleExteriorPolynomialData.map_resultantObstruction, hMaps.1, hMaps.2, hD₀,
    scalars_conicRatios_eq] at hSpecial
  exact hN₀ hSpecial

end SaariVerification.TriangleCoefficient
