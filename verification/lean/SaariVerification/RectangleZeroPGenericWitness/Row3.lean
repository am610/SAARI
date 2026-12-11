import SaariVerification.RectangleZeroPGenericWitness.Row2
import SaariVerification.RectangleZeroPGenericWitness.Position3
import SaariVerification.RectangleZeroPGenericWitness.Cube3

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table3 : computeClearedTable D x v c 3 = T3 := by
  rw [computeClearedTable, table2]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D c 2) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D c 2) i))) =
        (P4, W3) := Prod.ext nextPosition3 nextCube3
  exact congrArg (fun rs : Pos × Cub => Table.mk (T2.positions.push rs.1) (T2.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
