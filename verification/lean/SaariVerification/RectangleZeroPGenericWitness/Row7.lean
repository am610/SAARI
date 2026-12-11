import SaariVerification.RectangleZeroPGenericWitness.Row6
import SaariVerification.RectangleZeroPGenericWitness.Position7
import SaariVerification.RectangleZeroPGenericWitness.Cube7

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table7 : computeClearedTable D x v c 7 = T7 := by
  rw [computeClearedTable, table6]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T6.toState.clearedNextPosition D c 6) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T6.toState.clearedNextInverseCube D c 6) i))) =
        (P8, W7) := Prod.ext nextPosition7 nextCube7
  exact congrArg (fun rs : Pos × Cub => Table.mk (T6.positions.push rs.1) (T6.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
