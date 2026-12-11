import SaariVerification.RectangleZeroPGenericWitness.Data4

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position4_00 :
    T3.toState.clearedNextPosition D c 3 0 0 = (P5.get 0).get 0 := by
  decide +kernel

private theorem position4_01 :
    T3.toState.clearedNextPosition D c 3 0 1 = (P5.get 0).get 1 := by
  decide +kernel

private theorem position4_02 :
    T3.toState.clearedNextPosition D c 3 0 2 = (P5.get 0).get 2 := by
  decide +kernel

private theorem position4_03 :
    T3.toState.clearedNextPosition D c 3 0 3 = (P5.get 0).get 3 := by
  decide +kernel

private theorem position4_10 :
    T3.toState.clearedNextPosition D c 3 1 0 = (P5.get 1).get 0 := by
  decide +kernel

private theorem position4_11 :
    T3.toState.clearedNextPosition D c 3 1 1 = (P5.get 1).get 1 := by
  decide +kernel

private theorem position4_12 :
    T3.toState.clearedNextPosition D c 3 1 2 = (P5.get 1).get 2 := by
  decide +kernel

private theorem position4_13 :
    T3.toState.clearedNextPosition D c 3 1 3 = (P5.get 1).get 3 := by
  decide +kernel

private theorem positionEntries4 (a : Fin 2) (i : Fin 4) :
    T3.toState.clearedNextPosition D c 3 a i = (P5.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position4_00
  · exact position4_01
  · exact position4_02
  · exact position4_03
  · exact position4_10
  · exact position4_11
  · exact position4_12
  · exact position4_13

theorem nextPosition4 :
    Vector.ofFn (fun a => Vector.ofFn ((T3.toState.clearedNextPosition D c 3) a)) = P5 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries4 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
