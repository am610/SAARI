import SaariVerification.RectangleZeroPGenericWitness.Data5

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube5_01 :
    T4.toState.clearedNextInverseCube D c 4 0 1 = (W5.get 0).get 1 := by
  decide +kernel

private theorem cube5_02 :
    T4.toState.clearedNextInverseCube D c 4 0 2 = (W5.get 0).get 2 := by
  decide +kernel

private theorem cube5_03 :
    T4.toState.clearedNextInverseCube D c 4 0 3 = (W5.get 0).get 3 := by
  decide +kernel

private theorem cube5_12 :
    T4.toState.clearedNextInverseCube D c 4 1 2 = (W5.get 1).get 2 := by
  decide +kernel

private theorem cube5_13 :
    T4.toState.clearedNextInverseCube D c 4 1 3 = (W5.get 1).get 3 := by
  decide +kernel

private theorem cube5_23 :
    T4.toState.clearedNextInverseCube D c 4 2 3 = (W5.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry5 (m : ℕ) (hm : m ≤ 4) (i j : Fin 4) :
    T4.toState.inverseCube m i j = T4.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry5 (i j : Fin 4) : c.inverseCubeStep 4 i j = c.inverseCubeStep 4 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry5 (i j : Fin 4) :
    T4.toState.clearedNextInverseCube D c 4 i j = T4.toState.clearedNextInverseCube D c 4 j i :=
  clearedNextInverseCube_comm D c T4.toState 4 i j
    (scalarSymmetry5 i j) (fun m hm => pastCubeSymmetry5 m hm i j)

private theorem literalCubeSymmetry5 (i j : Fin 4) : (W5.get i).get j = (W5.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries5 (i j : Fin 4) : T4.toState.clearedNextInverseCube D c 4 i j = (W5.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T4.toState 4 0
  · exact cube5_01
  · exact cube5_02
  · exact cube5_03
  · exact (cubeSymmetry5 1 0).trans (cube5_01.trans (literalCubeSymmetry5 0 1))
  · exact clearedNextInverseCube_diag D c T4.toState 4 1
  · exact cube5_12
  · exact cube5_13
  · exact (cubeSymmetry5 2 0).trans (cube5_02.trans (literalCubeSymmetry5 0 2))
  · exact (cubeSymmetry5 2 1).trans (cube5_12.trans (literalCubeSymmetry5 1 2))
  · exact clearedNextInverseCube_diag D c T4.toState 4 2
  · exact cube5_23
  · exact (cubeSymmetry5 3 0).trans (cube5_03.trans (literalCubeSymmetry5 0 3))
  · exact (cubeSymmetry5 3 1).trans (cube5_13.trans (literalCubeSymmetry5 1 3))
  · exact (cubeSymmetry5 3 2).trans (cube5_23.trans (literalCubeSymmetry5 2 3))
  · exact clearedNextInverseCube_diag D c T4.toState 4 3

theorem nextCube5 :
    Vector.ofFn (fun i => Vector.ofFn ((T4.toState.clearedNextInverseCube D c 4) i)) = W5 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries5 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
