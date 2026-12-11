import SaariVerification.RectangleZeroPGenericWitness.Data5

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position5_00 :
    T4.toState.clearedNextPosition D c 4 0 0 = (P6.get 0).get 0 := by
  decide +kernel

private theorem position5_01 :
    T4.toState.clearedNextPosition D c 4 0 1 = (P6.get 0).get 1 := by
  decide +kernel

private theorem position5_02 :
    T4.toState.clearedNextPosition D c 4 0 2 = (P6.get 0).get 2 := by
  decide +kernel

private theorem position5_03 :
    T4.toState.clearedNextPosition D c 4 0 3 = (P6.get 0).get 3 := by
  decide +kernel

private theorem position5_10 :
    T4.toState.clearedNextPosition D c 4 1 0 = (P6.get 1).get 0 := by
  decide +kernel

private theorem position5_11 :
    T4.toState.clearedNextPosition D c 4 1 1 = (P6.get 1).get 1 := by
  decide +kernel

private theorem position5_12 :
    T4.toState.clearedNextPosition D c 4 1 2 = (P6.get 1).get 2 := by
  decide +kernel

private theorem position5_13 :
    T4.toState.clearedNextPosition D c 4 1 3 = (P6.get 1).get 3 := by
  decide +kernel

private theorem positionEntries5 (a : Fin 2) (i : Fin 4) :
    T4.toState.clearedNextPosition D c 4 a i = (P6.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position5_00
  · exact position5_01
  · exact position5_02
  · exact position5_03
  · exact position5_10
  · exact position5_11
  · exact position5_12
  · exact position5_13

theorem nextPosition5 :
    Vector.ofFn (fun a => Vector.ofFn ((T4.toState.clearedNextPosition D c 4) a)) = P6 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries5 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
