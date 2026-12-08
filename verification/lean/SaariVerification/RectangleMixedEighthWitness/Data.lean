/- Integer witnesses for the mixed rectangle recurrence at base 2^1477. -/
import SaariVerification.RectangleMixedIntegerInputs

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

def t : ℤ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
abbrev A := MixedIntegerRing t
abbrev D : A := (mixedIntegerInputs t).denominator
abbrev x : RectanglePositionLayer A := (mixedIntegerInputs t).position
abbrev v : RectanglePositionLayer A := (mixedIntegerInputs t).velocity
abbrev c : RectangleCoefficientScalars A := (mixedIntegerInputs t).scalars
abbrev Pos := Vector (Vector A 4) 2
abbrev Cub := Vector (Vector A 4) 4

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000


end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
