import SaariVerification.RectangleZeroPGenericWitness.Data8

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube8_01 :
    T7.toState.clearedNextInverseCube D c 7 0 1 = (W8.get 0).get 1 := by
  decide +kernel

private theorem cube8_02 :
    T7.toState.clearedNextInverseCube D c 7 0 2 = (W8.get 0).get 2 := by
  decide +kernel

private theorem cube8_03 :
    T7.toState.clearedNextInverseCube D c 7 0 3 = (W8.get 0).get 3 := by
  decide +kernel

private theorem cube8_12 :
    T7.toState.clearedNextInverseCube D c 7 1 2 = (W8.get 1).get 2 := by
  decide +kernel

private theorem cube8_13 :
    T7.toState.clearedNextInverseCube D c 7 1 3 = (W8.get 1).get 3 := by
  decide +kernel

private theorem cube8_23 :
    T7.toState.clearedNextInverseCube D c 7 2 3 = (W8.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry8 (m : ℕ) (hm : m ≤ 7) (i j : Fin 4) :
    T7.toState.inverseCube m i j = T7.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry8 (i j : Fin 4) : c.inverseCubeStep 7 i j = c.inverseCubeStep 7 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry8 (i j : Fin 4) :
    T7.toState.clearedNextInverseCube D c 7 i j = T7.toState.clearedNextInverseCube D c 7 j i :=
  clearedNextInverseCube_comm D c T7.toState 7 i j
    (scalarSymmetry8 i j) (fun m hm => pastCubeSymmetry8 m hm i j)

private theorem literalCubeSymmetry8 (i j : Fin 4) : (W8.get i).get j = (W8.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries8 (i j : Fin 4) : T7.toState.clearedNextInverseCube D c 7 i j = (W8.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T7.toState 7 0
  · exact cube8_01
  · exact cube8_02
  · exact cube8_03
  · exact (cubeSymmetry8 1 0).trans (cube8_01.trans (literalCubeSymmetry8 0 1))
  · exact clearedNextInverseCube_diag D c T7.toState 7 1
  · exact cube8_12
  · exact cube8_13
  · exact (cubeSymmetry8 2 0).trans (cube8_02.trans (literalCubeSymmetry8 0 2))
  · exact (cubeSymmetry8 2 1).trans (cube8_12.trans (literalCubeSymmetry8 1 2))
  · exact clearedNextInverseCube_diag D c T7.toState 7 2
  · exact cube8_23
  · exact (cubeSymmetry8 3 0).trans (cube8_03.trans (literalCubeSymmetry8 0 3))
  · exact (cubeSymmetry8 3 1).trans (cube8_13.trans (literalCubeSymmetry8 1 3))
  · exact (cubeSymmetry8 3 2).trans (cube8_23.trans (literalCubeSymmetry8 2 3))
  · exact clearedNextInverseCube_diag D c T7.toState 7 3

theorem nextCube8 :
    Vector.ofFn (fun i => Vector.ofFn ((T7.toState.clearedNextInverseCube D c 7) i)) = W8 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries8 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
