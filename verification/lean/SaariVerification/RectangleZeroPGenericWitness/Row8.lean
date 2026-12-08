import SaariVerification.RectangleZeroPGenericWitness.Row7
import SaariVerification.RectangleZeroPGenericWitness.Position8
import SaariVerification.RectangleZeroPGenericWitness.Cube8

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table8 : computeClearedTable D x v c 8 = T8 := by
  rw [computeClearedTable, table7]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T7.toState.clearedNextPosition D c 7) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T7.toState.clearedNextInverseCube D c 7) i))) =
        (P9, W8) := Prod.ext nextPosition8 nextCube8
  exact congrArg (fun rs : Pos × Cub => Table.mk (T7.positions.push rs.1) (T7.inverseCubes.push rs.2)) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
