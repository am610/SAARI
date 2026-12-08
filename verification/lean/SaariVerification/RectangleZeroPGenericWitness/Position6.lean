import SaariVerification.RectangleZeroPGenericWitness.Data6

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position6_00 :
    T5.toState.clearedNextPosition D c 5 0 0 = (P7.get 0).get 0 := by
  decide +kernel

private theorem position6_01 :
    T5.toState.clearedNextPosition D c 5 0 1 = (P7.get 0).get 1 := by
  decide +kernel

private theorem position6_02 :
    T5.toState.clearedNextPosition D c 5 0 2 = (P7.get 0).get 2 := by
  decide +kernel

private theorem position6_03 :
    T5.toState.clearedNextPosition D c 5 0 3 = (P7.get 0).get 3 := by
  decide +kernel

private theorem position6_10 :
    T5.toState.clearedNextPosition D c 5 1 0 = (P7.get 1).get 0 := by
  decide +kernel

private theorem position6_11 :
    T5.toState.clearedNextPosition D c 5 1 1 = (P7.get 1).get 1 := by
  decide +kernel

private theorem position6_12 :
    T5.toState.clearedNextPosition D c 5 1 2 = (P7.get 1).get 2 := by
  decide +kernel

private theorem position6_13 :
    T5.toState.clearedNextPosition D c 5 1 3 = (P7.get 1).get 3 := by
  decide +kernel

private theorem positionEntries6 (a : Fin 2) (i : Fin 4) :
    T5.toState.clearedNextPosition D c 5 a i = (P7.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position6_00
  · exact position6_01
  · exact position6_02
  · exact position6_03
  · exact position6_10
  · exact position6_11
  · exact position6_12
  · exact position6_13

theorem nextPosition6 :
    Vector.ofFn (fun a => Vector.ofFn ((T5.toState.clearedNextPosition D c 5) a)) = P7 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries6 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
