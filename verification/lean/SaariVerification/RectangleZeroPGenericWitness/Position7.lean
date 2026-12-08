import SaariVerification.RectangleZeroPGenericWitness.Data7

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem position7_00 :
    T6.toState.clearedNextPosition D c 6 0 0 = (P8.get 0).get 0 := by
  decide +kernel

private theorem position7_01 :
    T6.toState.clearedNextPosition D c 6 0 1 = (P8.get 0).get 1 := by
  decide +kernel

private theorem position7_02 :
    T6.toState.clearedNextPosition D c 6 0 2 = (P8.get 0).get 2 := by
  decide +kernel

private theorem position7_03 :
    T6.toState.clearedNextPosition D c 6 0 3 = (P8.get 0).get 3 := by
  decide +kernel

private theorem position7_10 :
    T6.toState.clearedNextPosition D c 6 1 0 = (P8.get 1).get 0 := by
  decide +kernel

private theorem position7_11 :
    T6.toState.clearedNextPosition D c 6 1 1 = (P8.get 1).get 1 := by
  decide +kernel

private theorem position7_12 :
    T6.toState.clearedNextPosition D c 6 1 2 = (P8.get 1).get 2 := by
  decide +kernel

private theorem position7_13 :
    T6.toState.clearedNextPosition D c 6 1 3 = (P8.get 1).get 3 := by
  decide +kernel

private theorem positionEntries7 (a : Fin 2) (i : Fin 4) :
    T6.toState.clearedNextPosition D c 6 a i = (P8.get a).get i := by
  fin_cases a <;> fin_cases i
  · exact position7_00
  · exact position7_01
  · exact position7_02
  · exact position7_03
  · exact position7_10
  · exact position7_11
  · exact position7_12
  · exact position7_13

theorem nextPosition7 :
    Vector.ofFn (fun a => Vector.ofFn ((T6.toState.clearedNextPosition D c 6) a)) = P8 := by
  apply Vector.ext
  intro a ha
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  exact positionEntries7 ⟨a, ha⟩ ⟨i, hi⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
