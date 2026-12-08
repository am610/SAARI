import SaariVerification.RectangleZeroPGenericWitness.Row4
import SaariVerification.RectangleZeroPGenericWitness.Position5
import SaariVerification.RectangleZeroPGenericWitness.Cube5

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table5 : computeClearedTable D x v c 5 = T5 := by
  rw [computeClearedTable, table4]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D c 4) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D c 4) i))) =
        (P6, W5) := Prod.ext nextPosition5 nextCube5
  exact congrArg (fun rs : Pos × Cub => Table.mk (T4.positions.push rs.1) (T4.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
