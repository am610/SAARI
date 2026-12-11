import SaariVerification.RectangleZeroPGenericWitness.Row5
import SaariVerification.RectangleZeroPGenericWitness.Position6
import SaariVerification.RectangleZeroPGenericWitness.Cube6

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table6 : computeClearedTable D x v c 6 = T6 := by
  rw [computeClearedTable, table5]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D c 5) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D c 5) i))) =
        (P7, W6) := Prod.ext nextPosition6 nextCube6
  exact congrArg (fun rs : Pos × Cub => Table.mk (T5.positions.push rs.1) (T5.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
