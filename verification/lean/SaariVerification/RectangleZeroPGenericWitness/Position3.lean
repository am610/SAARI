import SaariVerification.RectangleZeroPGenericWitness.Data3

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position3_00 :
    T2.toState.clearedNextPosition D c 2 0 0 = (P4.get 0).get 0 := by
  decide +kernel

private theorem position3_01 :
    T2.toState.clearedNextPosition D c 2 0 1 = (P4.get 0).get 1 := by
  decide +kernel

private theorem position3_02 :
    T2.toState.clearedNextPosition D c 2 0 2 = (P4.get 0).get 2 := by
  decide +kernel

private theorem position3_03 :
    T2.toState.clearedNextPosition D c 2 0 3 = (P4.get 0).get 3 := by
  decide +kernel

private theorem position3_10 :
    T2.toState.clearedNextPosition D c 2 1 0 = (P4.get 1).get 0 := by
  decide +kernel

private theorem position3_11 :
    T2.toState.clearedNextPosition D c 2 1 1 = (P4.get 1).get 1 := by
  decide +kernel

private theorem position3_12 :
    T2.toState.clearedNextPosition D c 2 1 2 = (P4.get 1).get 2 := by
  decide +kernel

private theorem position3_13 :
    T2.toState.clearedNextPosition D c 2 1 3 = (P4.get 1).get 3 := by
  decide +kernel

private theorem positionEntries3 (a : Fin 2) (i : Fin 4) :
    T2.toState.clearedNextPosition D c 2 a i = (P4.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position3_00
  · exact position3_01
  · exact position3_02
  · exact position3_03
  · exact position3_10
  · exact position3_11
  · exact position3_12
  · exact position3_13

theorem nextPosition3 :
    Vector.ofFn (fun a => Vector.ofFn ((T2.toState.clearedNextPosition D c 2) a)) = P4 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries3 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
