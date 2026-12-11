import SaariVerification.RectangleZeroPGenericWitness.Data0

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

theorem table0 : computeClearedTable D x v c 0 = T0 := by
  have hx : Vector.ofFn (fun a => Vector.ofFn (x a)) = P0 := by decide +kernel
  have hv : Vector.ofFn (fun a => Vector.ofFn (v a)) = P1 := by decide +kernel
  have hw : Vector.ofFn (fun i => Vector.ofFn (c.initialInverseCube i)) = W0 := by decide +kernel
  have hRows : (Vector.ofFn (fun a => Vector.ofFn (x a)), Vector.ofFn (fun a => Vector.ofFn (v a)),
      Vector.ofFn (fun i => Vector.ofFn (c.initialInverseCube i))) = (P0, P1, W0) :=
    Prod.ext hx (Prod.ext hv hw)
  exact congrArg (fun rs : Pos × Pos × Cub => Table.mk #[rs.1, rs.2.1] #[rs.2.2]) hRows

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
