import SaariVerification.RectangleThreeSquareMap

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

theorem threeSquareRecurrence_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p q r τ D a b : R) (c : RectangleCoefficientScalars R) (n : ℕ)
    (p' q' r' : S) (hp : f p = p') (hq : f q = q') (hr : f r = r') :
    threeSquareMap f hp hq hr (threeSquareRecurrence p q r τ D a b c n) =
      threeSquareRecurrence p' q' r' (f τ) (f D) (f a) (f b) (c.map f) n := by
  let E := threeSquareMap f hp hq hr
  have hC : (c.map (threeSquareEmbed p q r)).map E = (c.map f).map (threeSquareEmbed p' q' r') := by
    cases c
    simp only [RectangleCoefficientScalars.map, E, threeSquareMap_embed]
  change E (threeSquareRecurrence p q r τ D a b c n) = _
  simp only [threeSquareRecurrence, mixedClearedRecurrence_map, E, threeSquareMap_embed, scalarsWithForce_map,
    map_pow, hC]
  simp only [threeSquareMap, firstSquareRoot, secondSquareRoot, thirdSquareRoot, SquareExtension.map_C, SquareExtension.map_root]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
