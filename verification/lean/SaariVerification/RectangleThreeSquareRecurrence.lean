import SaariVerification.RectangleMixedSampleRecurrence
import SaariVerification.RectangleTwoSquareRecurrence
import SaariVerification.RectangleClearedTruncation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

abbrev ThreeSquareRing {R : Type*} [CommRing R] (p q r : R) :=
  SquareExtension (TwoSquareRing p q) (twoSquareEmbed p q r)

def threeSquareEmbed {R : Type*} [CommRing R] (p q r : R) : R →+* ThreeSquareRing p q r :=
  SquareExtension.C.comp (twoSquareEmbed p q)

def firstSquareRoot {R : Type*} [CommRing R] {p q r : R} : ThreeSquareRing p q r :=
  SquareExtension.C (SquareExtension.C SquareExtension.root)

def secondSquareRoot {R : Type*} [CommRing R] {p q r : R} : ThreeSquareRing p q r :=
  SquareExtension.C SquareExtension.root

def thirdSquareRoot {R : Type*} [CommRing R] {p q r : R} : ThreeSquareRing p q r := SquareExtension.root

def threeSquareRecurrence {R : Type*} [CommRing R] (p q r τ D a b : R) (c : RectangleCoefficientScalars R)
    (n : ℕ) : ThreeSquareRing p q r :=
  let E := threeSquareEmbed p q r
  mixedClearedRecurrence (E D) (E a) (E b) firstSquareRoot secondSquareRoot thirdSquareRoot
    (scalarsWithForce (c.map E) (E τ ^ 2)) n

noncomputable def integerThreeSquareRemainder (p q r τ : ℤ[X]) (n : ℕ) : ThreeSquareRing p q r :=
  threeSquareRecurrence p q r τ denominator (1 - X ^ 2) (2 * X) integerClearedScalars n

structure ThreeSquareInputs (p q r : ℤ) where
  denominator : ThreeSquareRing p q r
  position : RectanglePositionLayer (ThreeSquareRing p q r)
  velocity : RectanglePositionLayer (ThreeSquareRing p q r)
  scalars : RectangleCoefficientScalars (ThreeSquareRing p q r)

/-- Initial data shared by the integer evaluator and its staged replays. -/
def threeSquareInputsAtInteger (p q r τ t : ℤ) : ThreeSquareInputs p q r :=
  let E := threeSquareEmbed p q r
  let D := E ((Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)))
  let a := E (1 - t ^ 2)
  let b := E (2 * t)
  let β := b ^ 3
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b (β * firstSquareRoot) (-a ^ 3 * firstSquareRoot)
    (β * secondSquareRoot) (β * thirdSquareRoot)
  let c := scalarsWithForce (scalarsWithForce ((integerClearedScalarsAt t).map E) (E τ ^ 2)) (β ^ 2)
  ⟨D, x, v, c⟩

def threeSquareRemainderAtInteger (p q r τ t : ℤ) (n : ℕ) : ThreeSquareRing p q r :=
  let data := threeSquareInputsAtInteger p q r τ t
  computeClearedInertia data.denominator data.position data.velocity data.scalars n

theorem threeSquareRemainderAtInteger_eq (p q r τ t : ℤ) (n : ℕ) :
    threeSquareRemainderAtInteger p q r τ t n =
      threeSquareRecurrence p q r τ ((Nat.factorial 11 : ℤ) * (2 * (1 - t ^ 2)) * (2 * (2 * t)) * (2 * (1 + t ^ 2)))
      (1 - t ^ 2) (2 * t) (integerClearedScalarsAt t) n := by
  simp only [threeSquareRemainderAtInteger, threeSquareInputsAtInteger, threeSquareRecurrence,
    mixedClearedRecurrence, computeClearedInertia_eq]

end SaariVerification.NewtonianTrajectory.RectangleCertificate
