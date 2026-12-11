import SaariVerification.FiniteTriangleSecondPlusInitialization

namespace SaariVerification.TriangleJetScalars

/-- Only a finite prefix of the scalar table enters a finite jet. -/
structure AgreeThrough {R : Type*} [CommRing R] (m : ℕ) (C B : TriangleJetScalars R) : Prop where
  half : C.half = B.half
  third : C.third = B.third
  quarter : C.quarter = B.quarter
  threeEighths : C.threeEighths = B.threeEighths
  plus : ∀ d, 0 < d → d ≤ m → C.plus d = B.plus d
  minus : ∀ d, 0 < d → d ≤ m → C.minus d = B.minus d

theorem AgreeThrough.calculateWith_eq {R : Type*} [CommRing R] {m n : ℕ}
    {C B : TriangleJetScalars R} (h : AgreeThrough m C B) (hn : n ≤ m) (S : TriangleJetSeed R) :
    TriangleJetCoefficients.calculateWith C S n = TriangleJetCoefficients.calculateWith B S n :=
  TriangleJetCoefficients.calculateWith_eq_of_scalar_values C B S n h.half h.third
    (fun d hd hdn => h.plus d hd (hdn.trans hn)) (fun d hd hdn => h.minus d hd (hdn.trans hn))

theorem AgreeThrough.ofExteriorWith_eq {R : Type*} [CommRing R] {m : ℕ}
    {C B : TriangleJetScalars R} (h : AgreeThrough m C B) (hn : 4 ≤ m)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) :
    TriangleJetSeed.ofExteriorWith C x y r e a b ℓ aInv bInv dInv =
      TriangleJetSeed.ofExteriorWith B x y r e a b ℓ aInv bInv dInv :=
  TriangleJetSeed.ofExteriorWith_eq_of_scalar_values C B x y r e a b ℓ aInv bInv dInv
    h.half h.third h.quarter h.threeEighths
    (fun d hd hdn => h.plus d hd (hdn.trans hn)) (fun d hd hdn => h.minus d hd (hdn.trans hn))

end SaariVerification.TriangleJetScalars
