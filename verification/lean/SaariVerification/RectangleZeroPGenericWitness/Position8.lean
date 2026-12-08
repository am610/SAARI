import SaariVerification.RectangleZeroPGenericWitness.Data8

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position8_00 :
    T7.toState.clearedNextPosition D c 7 0 0 = (P9.get 0).get 0 := by
  decide +kernel

private theorem position8_01 :
    T7.toState.clearedNextPosition D c 7 0 1 = (P9.get 0).get 1 := by
  decide +kernel

private theorem position8_02 :
    T7.toState.clearedNextPosition D c 7 0 2 = (P9.get 0).get 2 := by
  decide +kernel

private theorem position8_03 :
    T7.toState.clearedNextPosition D c 7 0 3 = (P9.get 0).get 3 := by
  decide +kernel

private theorem position8_10 :
    T7.toState.clearedNextPosition D c 7 1 0 = (P9.get 1).get 0 := by
  decide +kernel

private theorem position8_11 :
    T7.toState.clearedNextPosition D c 7 1 1 = (P9.get 1).get 1 := by
  decide +kernel

private theorem position8_12 :
    T7.toState.clearedNextPosition D c 7 1 2 = (P9.get 1).get 2 := by
  decide +kernel

private theorem position8_13 :
    T7.toState.clearedNextPosition D c 7 1 3 = (P9.get 1).get 3 := by
  decide +kernel

private theorem positionEntries8 (a : Fin 2) (i : Fin 4) :
    T7.toState.clearedNextPosition D c 7 a i = (P9.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position8_00
  · exact position8_01
  · exact position8_02
  · exact position8_03
  · exact position8_10
  · exact position8_11
  · exact position8_12
  · exact position8_13

theorem nextPosition8 :
    Vector.ofFn (fun a => Vector.ofFn ((T7.toState.clearedNextPosition D c 7) a)) = P9 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries8 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
