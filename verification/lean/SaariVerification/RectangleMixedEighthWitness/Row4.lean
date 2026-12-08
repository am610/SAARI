import SaariVerification.RectangleMixedEighthWitness.Data4
import SaariVerification.RectangleMixedEighthWitness.Row3

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness

open RectangleCoefficientState

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem nextPosition4 :
    Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D c 3) a)) = P5 := by
  decide +kernel

theorem nextCube4 :
    Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D c 3) i)) = W4 := by
  decide +kernel

theorem table4 : computeClearedTable D x v c 4 = T4 := by
  rw [computeClearedTable, table3]
  have hRows : (Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D c 3) a)),
      Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D c 3) i))) =
      (P5, W4) := Prod.ext nextPosition4 nextCube4
  exact congrArg (fun (rows : Pos × Cub) =>
    Table.mk (T3.positions.push rows.1) (T3.inverseCubes.push rows.2))
    hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.RectangleMixedEighthWitness
