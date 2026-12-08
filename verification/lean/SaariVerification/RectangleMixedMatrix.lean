import Mathlib.LinearAlgebra.Matrix.Adjugate
import SaariVerification.RectangleMixedPhysicalSeventh

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial Matrix
open scoped Matrix

noncomputable section

namespace MixedMatrix

def a : ℤ[X] := 1 - X ^ 2
def b : ℤ[X] := 2 * X
def β : ℤ[X] := b ^ 3
def d : ℤ[X] := X ^ 2 + 1
def L : ℤ[X] := 4 * X * (X - 1) * (X + 1) * d
def H : ℤ[X] := -2 * X * d
def K : ℤ[X] := (X - 1) * (X + 1) * d
def G : ℤ[X] := 2 * X * (X - 1) * (X + 1)

def secondRowB : ℤ[X] := 2 * L * (β ^ 2 * b ^ 2 + a ^ 2 * (a ^ 3) ^ 2)
def secondRowMode : ℤ[X] := 2 * L * β ^ 2
def secondRight : ℤ[X] := β ^ 2 * (H + K + G)

def fourthRowB : ℤ[X] :=
  L * β ^ 2 * b ^ 2 * (12 * G ^ 5 * a ^ 2 - (G ^ 3 + K ^ 3) * L ^ 2) -
    L * β * a ^ 3 * (24 * G ^ 5 * a ^ 2 * b ^ 2) +
    L * a ^ 2 * (a ^ 3) ^ 2 * (12 * G ^ 5 * b ^ 2 - (G ^ 3 + H ^ 3) * L ^ 2)

def fourthRowP : ℤ[X] := L ^ 3 * β ^ 2 * (2 * H ^ 3 - K ^ 3)
def fourthRowQ : ℤ[X] := L ^ 3 * β ^ 2 * (2 * K ^ 3 - H ^ 3)
def fourthRight : ℤ[X] := -2 * β ^ 2 * (a ^ 2 * (H ^ 3 + G ^ 3) ^ 2 + b ^ 2 * (K ^ 3 + G ^ 3) ^ 2)

end MixedMatrix

open MixedMatrix

/-- The denominator-cleared rows of the mixed linear system, with columns
for the squares of `B`, `P` and `Q`. -/
def rectangleMixedMatrix : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  ![![secondRowB, secondRowMode, secondRowMode], ![fourthRowB, fourthRowP, fourthRowQ],
    ![mixedSeventhRowB, mixedSeventhRowP, mixedSeventhRowQ]]

def rectangleMixedRight : Fin 3 → ℤ[X] := ![secondRight, fourthRight, -mixedSeventhRowConstant]

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
