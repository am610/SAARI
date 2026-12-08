import SaariVerification.RectangleZeroPGenericWitness.Row1
import SaariVerification.RectangleZeroPGenericWitness.Position2
import SaariVerification.RectangleZeroPGenericWitness.Cube2

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table2 : computeClearedTable D x v c 2 = T2 := by
  rw [computeClearedTable, table1]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D c 1) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D c 1) i))) =
        (P3, W2) := Prod.ext nextPosition2 nextCube2
  exact congrArg (fun rs : Pos × Cub => Table.mk (T1.positions.push rs.1) (T1.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
