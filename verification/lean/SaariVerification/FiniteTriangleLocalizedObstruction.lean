import SaariVerification.FiniteTriangleConicRatios
import SaariVerification.FiniteTriangleAllPotentialPolynomials
import SaariVerification.FiniteTriangleModularCertificate
import SaariVerification.FiniteTriangleConicSeed

namespace SaariVerification.TriangleCoefficient

open LocalizedRatio

variable {R : Type*} [CommRing R]

/-- The common two-stage obstruction for conic coefficients with their
denominators inverted. -/
noncomputable def localizedObstruction (V : TriangleCoefficient → LocalizedRatio R) :
    Localization.Away (denominatorProduct V) :=
  let v := localizedValues V
  (exteriorData v).resultantObstruction (scalars v)

theorem localization_maps_conic_ratios {K : Type*} [Field K]
    (V : TriangleCoefficient → LocalizedRatio R) (f : R →+* K) (hf : f (denominatorProduct V) ≠ 0) :
    let g : Localization.Away (denominatorProduct V) →+* K :=
      IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
    let v (i : TriangleCoefficient) := evaluate f (V i)
    (scalars (localizedValues V)).map g = scalars v ∧
      (exteriorData (localizedValues V)).mapValues g = exteriorData v := by
  intro g v
  have h : (g ∘ localizedValues V) = v :=
    funext fun i => map_localizedValues V f hf i
  constructor
  · rw [map_scalars, h]
  · have he : (exteriorData (localizedValues V)).mapValues g = exteriorData (g ∘ localizedValues V) := rfl
    rw [he, h]

theorem localizedObstruction_ne_zero_of_certificate (p : ℕ) [Fact p.Prime]
    (hp : 20 < p) (V : TriangleCoefficient → LocalizedRatio R) (f : R →+* ZMod p)
    (hf : f (denominatorProduct V) ≠ 0)
    (W : TriangleModularCertificate p) (hW : W.Verified)
    (hData : exteriorData (fun i => evaluate f (V i)) = W.data)
    (hScalars : TriangleJetScalars.AgreeThrough 7 (scalars (fun i => evaluate f (V i))) (TriangleJetScalars.ofField (ZMod p))) :
    (IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf) :
      Localization.Away (denominatorProduct V) →+* ZMod p) (localizedObstruction V) ≠ 0 := by
  intro h
  have hMaps := localization_maps_conic_ratios V f hf
  exact (TriangleModularCertificate.Verified.resultantObstruction_ne_zero hp W hW _
    (scalars (localizedValues V)) (exteriorData (localizedValues V))
    (hMaps.2.trans hData) (hMaps.1.symm ▸ hScalars)) h

private theorem evaluatedSeed_eq_ofConic {K : Type*}
    [Field K] (f : R →+* K) (h : Kˣ) (ℓ q : K)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (x y z : Fin 3 → K)
    (hData : P.mapValues f = conicFieldData x y z q)
    (hScalars : TriangleJetScalars.AgreeThrough 7 (C.map f) (TriangleJetScalars.ofField K)) :
    TriangleExteriorPolynomialData.evaluatedSeed f h ℓ C P = TriangleJetSeed.ofConic x y z q (h : K) ℓ := by
  let T := P.mapValues f
  have hT : T = conicFieldData x y z q := hData
  change TriangleJetSeed.ofExteriorWith (C.map f) T.x T.y T.innerReciprocal
    (fun i => T.exteriorFactor i * (h : K)⁻¹) T.a ((h : K) ^ 2 * T.bScale) ℓ
    T.aInv (((h : K) ^ 2)⁻¹ * T.bScaleInv) T.pairingInv = _
  rw [hScalars.ofExteriorWith_eq (by decide), hT]
  let c := (x 2 - x 0) / (x 2 - x 1)
  let u := (2 * c * q - c * q ^ 2 - 1) / (1 - c * q ^ 2)
  let v := (1 + c * q ^ 2 - 2 * q) / (1 - c * q ^ 2)
  let bs := (u ^ 2 - 1) / (x 2 - x 0)
  let a := x 2 + bs⁻¹
  have hInv : ((h : K) ^ 2)⁻¹ * bs⁻¹ = ((h : K) ^ 2 * bs)⁻¹ := by rw [mul_inv_rev, mul_comm]
  have he : (fun i : Fin 3 => (![u⁻¹, v⁻¹, 1] : Fin 3 → K) i * (h : K)⁻¹) =
      ![((h : K) * u)⁻¹, ((h : K) * v)⁻¹, (h : K)⁻¹] := by
    funext i
    fin_cases i
    · exact (mul_inv_rev _ _).symm
    · exact (mul_inv_rev _ _).symm
    · exact one_mul _
  change TriangleJetSeed.ofExteriorWith (TriangleJetScalars.ofField K) x y z
    (fun i : Fin 3 => (![u⁻¹, v⁻¹, 1] : Fin 3 → K) i * (h : K)⁻¹)
    a ((h : K) ^ 2 * bs) ℓ a⁻¹ (((h : K) ^ 2)⁻¹ * bs⁻¹)
    (TriangleJetSeed.secondPlusDeterminant y z)⁻¹ = _
  rw [he, hInv, TriangleJetSeed.ofExteriorWith_ofField]
  rfl

/-- The cleared conic polynomials specialize to the actual physical
potential jets, including potential orders three and five. -/
theorem clearedPotential_eval₂_of_conic {K : Type*} [Field K]
    (f : R →+* K) (h : Kˣ) (ℓ q : K)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (x y z : Fin 3 → K)
    (hData : P.mapValues f = conicFieldData x y z q)
    (hScalars : TriangleJetScalars.AgreeThrough 7 (C.map f) (TriangleJetScalars.ofField K))
    (j : ℕ) (hj : j + 1 ≤ 7) :
    (P.clearedPotential C j).eval₂ (Polynomial.eval₂RingHom f (h : K)) ℓ =
      (h : K) ^ (j + 1) *
        (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y z q (h : K) ℓ) (j + 1)).potentialCoeff j := by
  rw [P.clearedPotential_eval₂ f h ℓ C j, evaluatedSeed_eq_ofConic f h ℓ q C P x y z hData hScalars,
    hScalars.calculateWith_eq hj, TriangleJetCoefficients.calculateWith_ofField]

/-- Exact conic jet equations force zero in the localized coefficient
ring under any admissible specialization to a field. -/
theorem localizedObstruction_eq_zero_of_conic {K : Type*} [Field K]
    (V : TriangleCoefficient → LocalizedRatio R) (f : R →+* K) (hf : f (denominatorProduct V) ≠ 0)
    (h : Kˣ) (ℓ q : K) (x y z : Fin 3 → K)
    (hData : exteriorData (fun i => evaluate f (V i)) = conicFieldData x y z q)
    (hScalars : TriangleJetScalars.AgreeThrough 7 (scalars (fun i => evaluate f (V i))) (TriangleJetScalars.ofField K))
    (hJets : ∀ j : ℕ, j = 2 ∨ j = 4 ∨ j = 6 →
      (TriangleJetCoefficients.calculate (TriangleJetSeed.ofConic x y z q (h : K) ℓ) (j + 1)).potentialCoeff j = 0) :
    (IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf) :
      Localization.Away (denominatorProduct V) →+* K) (localizedObstruction V) = 0 := by
  let g : Localization.Away (denominatorProduct V) →+* K :=
    IsLocalization.Away.lift (denominatorProduct V) (g := f) (isUnit_iff_ne_zero.mpr hf)
  let C := scalars (localizedValues V)
  let P := exteriorData (localizedValues V)
  have hMaps := localization_maps_conic_ratios V f hf
  have hC : TriangleJetScalars.AgreeThrough 7 (C.map g) (TriangleJetScalars.ofField K) :=
    hMaps.1.symm ▸ hScalars
  have hSeed := evaluatedSeed_eq_ofConic g h ℓ q C P x y z (hMaps.2.trans hData) hC
  apply P.resultantObstruction_eq_zero_of_jet_equations g C h ℓ
  intro j hj
  have he : j + 1 ≤ 7 := by rcases hj with hd | hd | hd <;> omega
  rw [hSeed, hC.calculateWith_eq he, TriangleJetCoefficients.calculateWith_ofField]
  exact hJets j hj

end SaariVerification.TriangleCoefficient
