import SaariVerification.RectangleThreeSquareRecurrence

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

def threeSquareMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {p q r : R} {p' q' r' : S}
    (hp : f p = p') (hq : f q = q') (hr : f r = r') : ThreeSquareRing p q r →+* ThreeSquareRing p' q' r' :=
  let e₁ := SquareExtension.map f hp
  let e₂ := SquareExtension.map e₁ (show e₁ (SquareExtension.C q) = SquareExtension.C q' by rw [SquareExtension.map_C, hq])
  SquareExtension.map e₂ (show e₂ (twoSquareEmbed p q r) = twoSquareEmbed p' q' r' by
    simp only [twoSquareEmbed, RingHom.comp_apply, e₂, e₁, SquareExtension.map_C, hr])

theorem threeSquareMap_embed {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {p q r : R} {p' q' r' : S}
    (hp : f p = p') (hq : f q = q') (hr : f r = r') (z : R) :
    threeSquareMap f hp hq hr (threeSquareEmbed p q r z) = threeSquareEmbed p' q' r' (f z) := by
  change threeSquareMap f hp hq hr (SquareExtension.C (SquareExtension.C (SquareExtension.C z))) =
    SquareExtension.C (SquareExtension.C (SquareExtension.C (f z)))
  dsimp only [threeSquareMap]
  rw [SquareExtension.map_C, SquareExtension.map_C, SquareExtension.map_C]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
