import SaariVerification.RectangleMixedEighthWitness.Data2
import SaariVerification.RectangleMixedEighthWitness.Row1

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition2 :
    Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D c 1) a)) = P3 := by
  decide +kernel

theorem nextCube2 :
    Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D c 1) i)) = W2 := by
  decide +kernel

theorem table2 : computeClearedTable D x v c 2 = T2 := by
  rw [computeClearedTable, table1]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D c 1) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D c 1) i))) =
      (P3, W2) := Prod.ext nextPosition2 nextCube2
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T1.positions.push rows.1) (T1.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
