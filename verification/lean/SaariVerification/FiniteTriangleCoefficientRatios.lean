import SaariVerification.FiniteTrianglePotentialPolynomials
import SaariVerification.LocalizedRatio

namespace SaariVerification

open scoped BigOperators

/-- A finite index for the polynomialized conic data and the scalar
fractions used through the seventh jet order. -/
inductive TriangleCoefficient where
  | half | third | quarter | threeEighths
  | plus (d : Fin 8) | minus (d : Fin 8)
  | x (i : Fin 3) | y (i : Fin 3) | inner (i : Fin 3) | exterior (i : Fin 3)
  | a | bScale | aInv | bScaleInv | pairingInv
  deriving DecidableEq, Fintype

namespace TriangleCoefficient

def scalars {R : Type*} [Zero R] (v : TriangleCoefficient → R) : TriangleJetScalars R where
  half := v .half
  third := v .third
  quarter := v .quarter
  threeEighths := v .threeEighths
  plus d := if h : d < 8 then v (.plus ⟨d, h⟩) else 0
  minus d := if h : d < 8 then v (.minus ⟨d, h⟩) else 0

def exteriorData {R : Type*} (v : TriangleCoefficient → R) : TriangleExteriorPolynomialData R where
  x i := v (.x i)
  y i := v (.y i)
  innerReciprocal i := v (.inner i)
  exteriorFactor i := v (.exterior i)
  a := v .a
  bScale := v .bScale
  aInv := v .aInv
  bScaleInv := v .bScaleInv
  pairingInv := v .pairingInv

theorem map_scalars {R F : Type*} [CommRing R] [CommRing F] (f : R →+* F)
    (v : TriangleCoefficient → R) : (scalars v).map f = scalars (f ∘ v) := by
  have hp : (f ∘ (scalars v).plus) = (scalars (f ∘ v)).plus := by
    funext d
    by_cases hd : d < 8 <;> simp [scalars, hd]
  have hm : (f ∘ (scalars v).minus) = (scalars (f ∘ v)).minus := by
    funext d
    by_cases hd : d < 8 <;> simp [scalars, hd]
  change TriangleJetScalars.mk (f (v .half)) (f (v .third)) (f (v .quarter)) (f (v .threeEighths))
    (f ∘ (scalars v).plus) (f ∘ (scalars v).minus) = _
  rw [hp, hm]
  rfl

/-- The single denominator that makes all data entries available in one localization. -/
def denominatorProduct {R : Type*} [CommRing R] (v : TriangleCoefficient → LocalizedRatio R) : R :=
  ∏ k, (v k).denominator

theorem denominator_dvd_product {R : Type*} [CommRing R] (v : TriangleCoefficient → LocalizedRatio R)
    (i : TriangleCoefficient) : (v i).denominator ∣ denominatorProduct v :=
  Finset.dvd_prod_of_mem (fun k => (v k).denominator) (Finset.mem_univ i)

noncomputable def localizedValues {R : Type*} [CommRing R] (v : TriangleCoefficient → LocalizedRatio R) :
    TriangleCoefficient → Localization.Away (denominatorProduct v) :=
  fun i => LocalizedRatio.lift _ _ (v i) (denominator_dvd_product v i)

theorem map_localizedValues {R F : Type*} [CommRing R] [Field F] (v : TriangleCoefficient → LocalizedRatio R)
    (f : R →+* F) (hf : f (denominatorProduct v) ≠ 0) (i : TriangleCoefficient) :
    (IsLocalization.Away.lift (denominatorProduct v) (g := f) (isUnit_iff_ne_zero.mpr hf) :
      Localization.Away (denominatorProduct v) →+* F) (localizedValues v i) =
      LocalizedRatio.evaluate f (v i) :=
  LocalizedRatio.map_lift _ _ f _ (IsLocalization.Away.lift_comp _ _) _ _

theorem denominatorProduct_map_ne_zero {R F : Type*} [CommRing R] [Field F]
    (v : TriangleCoefficient → LocalizedRatio R) (f : R →+* F)
    (h : ∀ i, f (v i).denominator ≠ 0) : f (denominatorProduct v) ≠ 0 := by
  rw [denominatorProduct, map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

end TriangleCoefficient

end SaariVerification
