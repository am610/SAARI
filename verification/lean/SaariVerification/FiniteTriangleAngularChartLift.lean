import SaariVerification.FiniteTriangleProfileRing

namespace SaariVerification

open Polynomial

/-- Integral numerators for the second cyclic difference A/B of the first
centered column. Thus the monic boundary uses t = A/(A+B) and
z = (B+2A)/(3(A+B)). -/
def triangleChartPair {R : Type*} [CommRing R] (mode : Bool) (r : R) : R × R :=
  if mode then
    let w := (-1-r)^3
    (r^3-w, r^5*(w-1))
  else (r, 1)

private theorem pair_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (mode : Bool) (a : R) :
    (f (triangleChartPair mode a).1, f (triangleChartPair mode a).2) = triangleChartPair mode (f a) := by
  cases mode <;> simp [triangleChartPair]

def triangleChartDen {R : Type*} [CommRing R] (mode : Bool) (r : R) : R :=
  let P := triangleChartPair mode r
  3 * (P.1 + P.2)

def triangleChartTNum {R : Type*} [CommRing R] (mode : Bool) (r : R) : R :=
  3 * (triangleChartPair mode r).1

def triangleChartZNum {R : Type*} [CommRing R] (mode : Bool) (r : R) : R :=
  let P := triangleChartPair mode r
  P.2 + 2 * P.1

theorem triangleChart_maps {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : Bool) (a : R) :
    f (triangleChartDen m a) = triangleChartDen m (f a) ∧
      f (triangleChartTNum m a) = triangleChartTNum m (f a) ∧
      f (triangleChartZNum m a) = triangleChartZNum m (f a) := by
  have hx := congrArg Prod.fst (pair_map f m a)
  have hy := congrArg Prod.snd (pair_map f m a)
  dsimp only at hx hy
  simp only [triangleChartDen, triangleChartTNum, triangleChartZNum, map_mul, map_add, map_ofNat, hx, hy,
    and_self]

/-- A single integral ring realizes the physical parameters and their
selected residues. Injectivity is needed only on the characteristic-zero side. -/
structure TriangleAngularChartLift (K F : Type*) [Field K] [Field F] (a t z : K) (a₀ t₀ z₀ : F) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  f : R →+* K
  red : R →+* F
  injective : Function.Injective f
  root : R
  ratio : R
  ordinate : R
  chart : f root = a ∧ f ratio = t ∧ f ordinate = z
  residue : red root = a₀ ∧ red ratio = t₀ ∧ red ordinate = z₀

private theorem map_fraction {A K : Type*} [CommRing A] [Field K] (d n : A) (f : A →+* K)
    (hd : f d ≠ 0) :
    (IsLocalization.Away.lift d (g := f) (isUnit_iff_ne_zero.mpr hd) : Localization.Away d →+* K)
      (algebraMap A _ n * IsLocalization.Away.invSelf d) = f n / f d := by
  let g : Localization.Away d →+* K := IsLocalization.Away.lift d (g := f) (isUnit_iff_ne_zero.mpr hd)
  have hv := congrArg g (IsLocalization.Away.mul_invSelf (S := Localization.Away d) d)
  change g (_ * _) = g 1 at hv
  rw [map_mul, map_one, IsLocalization.Away.lift_eq] at hv
  rw [map_mul, IsLocalization.Away.lift_eq, div_eq_mul_inv]
  congr 1
  exact (inv_eq_of_mul_eq_one_right hv).symm

noncomputable def triangleAngularChartLift {K F : Type*} [Field K] [CharZero K] [Field F]
    (m : Bool) (a : K) (b : F)
    (ha : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleTerminalProfilePolynomial m).eval₂ (Int.castRingHom F) b = 0)
    (hbD : triangleChartDen m b ≠ 0) :
    TriangleAngularChartLift K F a
      (triangleChartTNum m a / triangleChartDen m a) (triangleChartZNum m a / triangleChartDen m a)
      b (triangleChartTNum m b / triangleChartDen m b) (triangleChartZNum m b / triangleChartDen m b) := by
  let H := triangleTerminalProfilePolynomial m
  let A := AdjoinRoot H
  let r := AdjoinRoot.root H
  let d := triangleChartDen m r
  let f : A →+* K := AdjoinRoot.lift (Int.castRingHom K) a ha
  let red : A →+* F := AdjoinRoot.lift (Int.castRingHom F) b hb
  have hfa : f r = a := AdjoinRoot.lift_root ha
  have hrb : red r = b := AdjoinRoot.lift_root hb
  obtain ⟨hd₁, ht₁, hz₁⟩ := triangleChart_maps f m r
  obtain ⟨hd₂, ht₂, hz₂⟩ := triangleChart_maps red m r
  rw [hfa] at hd₁ ht₁ hz₁
  rw [hrb] at hd₂ ht₂ hz₂
  have hdF : red d ≠ 0 := hd₂.trans_ne hbD
  have hd : d ≠ 0 := fun he => hdF (he ▸ map_zero red)
  have hi := adjoinRoot_int_lift_injective H (triangleTerminalProfilePolynomial_monic m)
    (triangleTerminalProfilePolynomial_rational_irreducible m) a ha
  have hdK : f d ≠ 0 := fun he => hd (hi (he.trans (map_zero f).symm))
  let L := Localization.Away d
  let g : L →+* K := IsLocalization.Away.lift d (g := f) (isUnit_iff_ne_zero.mpr hdK)
  have hg : Function.Injective g := triangleTerminalProfile_localization_injective m a ha d hdK
  letI : IsDomain L := hg.isDomain g
  refine { R := L, f := g, red := IsLocalization.Away.lift d (g := red) (isUnit_iff_ne_zero.mpr hdF),
           injective := hg, root := algebraMap A L r,
           ratio := algebraMap A L (triangleChartTNum m r) * IsLocalization.Away.invSelf d,
           ordinate := algebraMap A L (triangleChartZNum m r) * IsLocalization.Away.invSelf d,
           chart := ⟨(IsLocalization.Away.lift_eq _ _ _).trans hfa, ?_, ?_⟩,
           residue := ⟨(IsLocalization.Away.lift_eq _ _ _).trans hrb, ?_, ?_⟩ }
  · exact (map_fraction d _ f hdK).trans (congrArg₂ (· / ·) ht₁ hd₁)
  · exact (map_fraction d _ f hdK).trans (congrArg₂ (· / ·) hz₁ hd₁)
  · exact (map_fraction d _ red hdF).trans (congrArg₂ (· / ·) ht₂ hd₂)
  · exact (map_fraction d _ red hdF).trans (congrArg₂ (· / ·) hz₂ hd₂)

end SaariVerification
