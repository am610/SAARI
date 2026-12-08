import SaariVerification.RectangleZeroPGenericWitness.Row3
import SaariVerification.RectangleZeroPGenericWitness.Position4
import SaariVerification.RectangleZeroPGenericWitness.Cube4

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table4 : computeClearedTable D x v c 4 = T4 := by
  rw [computeClearedTable, table3]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D c 3) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D c 3) i))) =
        (P5, W4) := Prod.ext nextPosition4 nextCube4
  exact congrArg (fun rs : Pos × Cub => Table.mk (T3.positions.push rs.1) (T3.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
