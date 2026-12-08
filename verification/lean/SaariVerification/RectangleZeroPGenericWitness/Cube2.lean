import SaariVerification.RectangleZeroPGenericWitness.Data2

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube2_01 :
    T1.toState.clearedNextInverseCube D c 1 0 1 = (W2.get 0).get 1 := by
  decide +kernel

private theorem cube2_02 :
    T1.toState.clearedNextInverseCube D c 1 0 2 = (W2.get 0).get 2 := by
  decide +kernel

private theorem cube2_03 :
    T1.toState.clearedNextInverseCube D c 1 0 3 = (W2.get 0).get 3 := by
  decide +kernel

private theorem cube2_12 :
    T1.toState.clearedNextInverseCube D c 1 1 2 = (W2.get 1).get 2 := by
  decide +kernel

private theorem cube2_13 :
    T1.toState.clearedNextInverseCube D c 1 1 3 = (W2.get 1).get 3 := by
  decide +kernel

private theorem cube2_23 :
    T1.toState.clearedNextInverseCube D c 1 2 3 = (W2.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry2 (m : ℕ) (hm : m ≤ 1) (i j : Fin 4) :
    T1.toState.inverseCube m i j = T1.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry2 (i j : Fin 4) : c.inverseCubeStep 1 i j = c.inverseCubeStep 1 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry2 (i j : Fin 4) :
    T1.toState.clearedNextInverseCube D c 1 i j = T1.toState.clearedNextInverseCube D c 1 j i :=
  clearedNextInverseCube_comm D c T1.toState 1 i j
    (scalarSymmetry2 i j) (fun m hm => pastCubeSymmetry2 m hm i j)

private theorem literalCubeSymmetry2 (i j : Fin 4) : (W2.get i).get j = (W2.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries2 (i j : Fin 4) : T1.toState.clearedNextInverseCube D c 1 i j = (W2.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T1.toState 1 0
  · exact cube2_01
  · exact cube2_02
  · exact cube2_03
  · exact (cubeSymmetry2 1 0).trans (cube2_01.trans (literalCubeSymmetry2 0 1))
  · exact clearedNextInverseCube_diag D c T1.toState 1 1
  · exact cube2_12
  · exact cube2_13
  · exact (cubeSymmetry2 2 0).trans (cube2_02.trans (literalCubeSymmetry2 0 2))
  · exact (cubeSymmetry2 2 1).trans (cube2_12.trans (literalCubeSymmetry2 1 2))
  · exact clearedNextInverseCube_diag D c T1.toState 1 2
  · exact cube2_23
  · exact (cubeSymmetry2 3 0).trans (cube2_03.trans (literalCubeSymmetry2 0 3))
  · exact (cubeSymmetry2 3 1).trans (cube2_13.trans (literalCubeSymmetry2 1 3))
  · exact (cubeSymmetry2 3 2).trans (cube2_23.trans (literalCubeSymmetry2 2 3))
  · exact clearedNextInverseCube_diag D c T1.toState 1 3

theorem nextCube2 :
    Vector.ofFn (fun i => Vector.ofFn ((T1.toState.clearedNextInverseCube D c 1) i)) = W2 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries2 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
