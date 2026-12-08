import SaariVerification.RectangleZeroPGenericWitness.Data1

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position1_00 :
    T0.toState.clearedNextPosition D c 0 0 0 = (P2.get 0).get 0 := by
  decide +kernel

private theorem position1_01 :
    T0.toState.clearedNextPosition D c 0 0 1 = (P2.get 0).get 1 := by
  decide +kernel

private theorem position1_02 :
    T0.toState.clearedNextPosition D c 0 0 2 = (P2.get 0).get 2 := by
  decide +kernel

private theorem position1_03 :
    T0.toState.clearedNextPosition D c 0 0 3 = (P2.get 0).get 3 := by
  decide +kernel

private theorem position1_10 :
    T0.toState.clearedNextPosition D c 0 1 0 = (P2.get 1).get 0 := by
  decide +kernel

private theorem position1_11 :
    T0.toState.clearedNextPosition D c 0 1 1 = (P2.get 1).get 1 := by
  decide +kernel

private theorem position1_12 :
    T0.toState.clearedNextPosition D c 0 1 2 = (P2.get 1).get 2 := by
  decide +kernel

private theorem position1_13 :
    T0.toState.clearedNextPosition D c 0 1 3 = (P2.get 1).get 3 := by
  decide +kernel

private theorem positionEntries1 (a : Fin 2) (i : Fin 4) :
    T0.toState.clearedNextPosition D c 0 a i = (P2.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position1_00
  · exact position1_01
  · exact position1_02
  · exact position1_03
  · exact position1_10
  · exact position1_11
  · exact position1_12
  · exact position1_13

theorem nextPosition1 :
    Vector.ofFn (fun a => Vector.ofFn ((T0.toState.clearedNextPosition D c 0) a)) = P2 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries1 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
