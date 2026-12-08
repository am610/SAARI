import SaariVerification.RectangleZeroPGenericWitness.Data9

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position9_00 :
    T8.toState.clearedNextPosition D c 8 0 0 = (P10.get 0).get 0 := by
  decide +kernel

private theorem position9_01 :
    T8.toState.clearedNextPosition D c 8 0 1 = (P10.get 0).get 1 := by
  decide +kernel

private theorem position9_02 :
    T8.toState.clearedNextPosition D c 8 0 2 = (P10.get 0).get 2 := by
  decide +kernel

private theorem position9_03 :
    T8.toState.clearedNextPosition D c 8 0 3 = (P10.get 0).get 3 := by
  decide +kernel

private theorem position9_10 :
    T8.toState.clearedNextPosition D c 8 1 0 = (P10.get 1).get 0 := by
  decide +kernel

private theorem position9_11 :
    T8.toState.clearedNextPosition D c 8 1 1 = (P10.get 1).get 1 := by
  decide +kernel

private theorem position9_12 :
    T8.toState.clearedNextPosition D c 8 1 2 = (P10.get 1).get 2 := by
  decide +kernel

private theorem position9_13 :
    T8.toState.clearedNextPosition D c 8 1 3 = (P10.get 1).get 3 := by
  decide +kernel

private theorem positionEntries9 (a : Fin 2) (i : Fin 4) :
    T8.toState.clearedNextPosition D c 8 a i = (P10.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position9_00
  · exact position9_01
  · exact position9_02
  · exact position9_03
  · exact position9_10
  · exact position9_11
  · exact position9_12
  · exact position9_13

theorem nextPosition9 :
    Vector.ofFn (fun a => Vector.ofFn ((T8.toState.clearedNextPosition D c 8) a)) = P10 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries9 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
