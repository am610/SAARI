import SaariVerification.FiniteTrianglePotentialPolynomials
import SaariVerification.FiniteTriangleAllPotentialPolynomials
import SaariVerification.TriangleModularReplayScalars
import SaariVerification.TriangleJetScalarPrefix

namespace SaariVerification

open Polynomial

namespace TriangleJetSeed

/-- Recover the second plus column using the materialized four-row recurrence. -/
def ofExteriorWithReplay {R : Type*} [CommRing R] (C : TriangleJetScalars R)
    (x y r e : Fin 3 → R) (a b ℓ aInv bInv dInv : R) : TriangleJetSeed R :=
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  let T := TriangleJetCoefficients.ofReplayTable
    (TriangleJetCoefficients.calculateWithReplayTable C S 4)
  { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv T }

theorem ofExteriorWithReplay_eq_of_ring {K : Type*} [CommRing K] (C : TriangleJetScalars K)
    (x y r e : Fin 3 → K) (a b ℓ aInv bInv dInv : K) :
    ofExteriorWithReplay C x y r e a b ℓ aInv bInv dInv =
      ofExteriorWith C x y r e a b ℓ aInv bInv dInv := by
  let S := exteriorInitialWith C x y r e a b ℓ aInv bInv
  let W : TriangleJetSeed K := { S with x₂ := fun _ => 0 }
  have hW : W = S := rfl
  have h := TriangleJetCoefficients.calculateWithReplayTable_agrees C S 4
  have hRec := recoverSecondPlusFromCoefficients_eq_of_agree S C dInv h
  change { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv (TriangleJetCoefficients.ofReplayTable
      (TriangleJetCoefficients.calculateWithReplayTable C S 4)) } =
    { S with x₂ := S.recoverSecondPlusFromCoefficients C dInv (TriangleJetCoefficients.calculateWith C W 4) }
  rw [hW, hRec]

theorem ofExteriorWithReplay_eq {K : Type*} [Field K] (C : TriangleJetScalars K)
    (_hC : C = TriangleJetScalars.ofField K) (x y r e : Fin 3 → K) (a b ℓ aInv bInv dInv : K) :
    ofExteriorWithReplay C x y r e a b ℓ aInv bInv dInv =
      ofExteriorWith C x y r e a b ℓ aInv bInv dInv :=
  ofExteriorWithReplay_eq_of_ring C x y r e a b ℓ aInv bInv dInv

end TriangleJetSeed

namespace TriangleExteriorPolynomialData

def mapValues {R K : Type*} (f : R → K) (P : TriangleExteriorPolynomialData R) :
    TriangleExteriorPolynomialData K where
  x := f ∘ P.x
  y := f ∘ P.y
  innerReciprocal := f ∘ P.innerReciprocal
  exteriorFactor := f ∘ P.exteriorFactor
  a := f P.a
  bScale := f P.bScale
  aInv := f P.aInv
  bScaleInv := f P.bScaleInv
  pairingInv := f P.pairingInv

/-- A residue evaluation of the cleared potential jet using ordinary
modular operations and materialized coefficient rows. -/
def modularPotentialValue (p : ℕ) (P : TriangleExteriorPolynomialData (ZMod p))
    (h ℓ : ZMod p) (j : ℕ) : ZMod p :=
  let C := TriangleJetScalars.ofModularReplay p
  let hInv := zmodFermatInverse p h
  let S := TriangleJetSeed.ofExteriorWithReplay C P.x P.y P.innerReciprocal
    (fun i => P.exteriorFactor i * hInv) P.a (h ^ 2 * P.bScale) ℓ
    P.aInv (hInv ^ 2 * P.bScaleInv) P.pairingInv
  h ^ (j + 1) * (TriangleJetCoefficients.ofReplayTable
    (TriangleJetCoefficients.calculateWithReplayTable C S (j + 1))).potentialCoeff j

set_option maxHeartbeats 9500000 in
/-- Field replay verifies the value of the generic cleared polynomial
at the residue point. -/
theorem potentialPolynomial_eval₂_eq_modularPotentialValue {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f : R →+* ZMod p) (h : (ZMod p)ˣ) (ℓ : ZMod p)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0)
    (hC : TriangleJetScalars.AgreeThrough (max 4 (j + 1)) (C.map f) (TriangleJetScalars.ofField (ZMod p))) :
    (P.potentialPolynomial C j).eval₂ (Polynomial.eval₂RingHom f (h : ZMod p)) ℓ =
      (P.mapValues f).modularPotentialValue p (h : ZMod p) ℓ j := by
  let B := TriangleJetScalars.ofModularReplay p
  have hB : B = TriangleJetScalars.ofField (ZMod p) := TriangleJetScalars.ofModularReplay_eq p hp
  rw [potentialPolynomial_eval₂ f h ℓ C P j hj,
    hC.calculateWith_eq (le_max_right _ _) (evaluatedSeed f h ℓ C P), evaluatedSeed,
    hC.ofExteriorWith_eq (le_max_left _ _) _ _ _ _ _ _ _ _ _ _]
  unfold modularPotentialValue
  dsimp only [mapValues]
  rw [zmodFermatInverse_eq p hp, inv_pow,
    TriangleJetSeed.ofExteriorWithReplay_eq _ hB, TriangleJetCoefficients.potentialCoeff_replayWith_eq _ hB,
    hB, TriangleJetCoefficients.calculateWith_ofField]
  rfl

/-- The executable modular replay also checks the odd potential
orders after clearing the scale. -/
theorem clearedPotential_eval₂_eq_modularPotentialValue {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f : R →+* ZMod p) (h : (ZMod p)ˣ) (ℓ : ZMod p)
    (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ)
    (hC : TriangleJetScalars.AgreeThrough (max 4 (j + 1)) (C.map f) (TriangleJetScalars.ofField (ZMod p))) :
    (P.clearedPotential C j).eval₂ (Polynomial.eval₂RingHom f (h : ZMod p)) ℓ =
      (P.mapValues f).modularPotentialValue p (h : ZMod p) ℓ j := by
  let B := TriangleJetScalars.ofModularReplay p
  have hB : B = TriangleJetScalars.ofField (ZMod p) := TriangleJetScalars.ofModularReplay_eq p hp
  rw [clearedPotential_eval₂ f h ℓ C P j,
    hC.calculateWith_eq (le_max_right _ _) (evaluatedSeed f h ℓ C P), evaluatedSeed,
    hC.ofExteriorWith_eq (le_max_left _ _) _ _ _ _ _ _ _ _ _ _]
  unfold modularPotentialValue
  dsimp only [mapValues]
  dsimp only [B] at hB
  rw [zmodFermatInverse_eq p hp, inv_pow, TriangleJetSeed.ofExteriorWithReplay_eq_of_ring,
    TriangleJetCoefficients.potentialCoeff_replayWith_ring_eq, hB]
  rfl

end TriangleExteriorPolynomialData

end SaariVerification
