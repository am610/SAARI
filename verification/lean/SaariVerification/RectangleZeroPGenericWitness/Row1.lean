import SaariVerification.RectangleZeroPGenericWitness.Row0
import SaariVerification.RectangleZeroPGenericWitness.Position1
import SaariVerification.RectangleZeroPGenericWitness.Cube1

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table1 : computeClearedTable D x v c 1 = T1 := by
  rw [computeClearedTable, table0]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D c 0) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D c 0) i))) =
        (P2, W1) := Prod.ext nextPosition1 nextCube1
  exact congrArg (fun rs : Pos × Cub => Table.mk (T0.positions.push rs.1) (T0.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
