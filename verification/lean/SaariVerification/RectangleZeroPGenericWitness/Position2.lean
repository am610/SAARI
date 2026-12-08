import SaariVerification.RectangleZeroPGenericWitness.Data2

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position2_00 :
    T1.toState.clearedNextPosition D c 1 0 0 = (P3.get 0).get 0 := by
  decide +kernel

private theorem position2_01 :
    T1.toState.clearedNextPosition D c 1 0 1 = (P3.get 0).get 1 := by
  decide +kernel

private theorem position2_02 :
    T1.toState.clearedNextPosition D c 1 0 2 = (P3.get 0).get 2 := by
  decide +kernel

private theorem position2_03 :
    T1.toState.clearedNextPosition D c 1 0 3 = (P3.get 0).get 3 := by
  decide +kernel

private theorem position2_10 :
    T1.toState.clearedNextPosition D c 1 1 0 = (P3.get 1).get 0 := by
  decide +kernel

private theorem position2_11 :
    T1.toState.clearedNextPosition D c 1 1 1 = (P3.get 1).get 1 := by
  decide +kernel

private theorem position2_12 :
    T1.toState.clearedNextPosition D c 1 1 2 = (P3.get 1).get 2 := by
  decide +kernel

private theorem position2_13 :
    T1.toState.clearedNextPosition D c 1 1 3 = (P3.get 1).get 3 := by
  decide +kernel

private theorem positionEntries2 (a : Fin 2) (i : Fin 4) :
    T1.toState.clearedNextPosition D c 1 a i = (P3.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position2_00
  · exact position2_01
  · exact position2_02
  · exact position2_03
  · exact position2_10
  · exact position2_11
  · exact position2_12
  · exact position2_13

theorem nextPosition2 :
    Vector.ofFn (fun a => Vector.ofFn ((T1.toState.clearedNextPosition D c 1) a)) = P3 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries2 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
