import SaariVerification.RectangleZeroPGenericCoefficientReplay
import SaariVerification.RectangleClearedTableReplay
import SaariVerification.RectangleClearedSymmetry

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

def base : ℤ := 2 ^ 1930
def u : ℤ := base ^ 11
abbrev A := SparseTwoSquare (genericNumeratorAtInteger u) (genericQSquareAtInteger u base)
def E : ℤ →+* A := sparseTwoSquareEmbed _ _
def D : A := E (zeroPRatioDenominatorAt u)
def x : RectanglePositionLayer A := rectangleInitialPosition (E (1 - u ^ 2)) (E (2 * u))
def v : RectanglePositionLayer A :=
  rectangleInitialVelocity (E (1 - u ^ 2)) (E (2 * u))
    (SparseSquareExtension.C SparseSquareExtension.root) (E base * SparseSquareExtension.C SparseSquareExtension.root)
    0 SparseSquareExtension.root
def c : RectangleCoefficientScalars A :=
  (scalarsWithForce (clearedScalarsAt u) (zeroPRatioDenominatorAt u ^ 2 *
    genericDenominatorAtInteger u base)).map E

abbrev Pos := Vector (Vector A 4) 2
abbrev Cub := Vector (Vector A 4) 4

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
