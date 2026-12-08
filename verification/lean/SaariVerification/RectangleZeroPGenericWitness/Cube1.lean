import SaariVerification.RectangleZeroPGenericWitness.Data1

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube1_01 :
    T0.toState.clearedNextInverseCube D c 0 0 1 = (W1.get 0).get 1 := by
  decide +kernel

private theorem cube1_02 :
    T0.toState.clearedNextInverseCube D c 0 0 2 = (W1.get 0).get 2 := by
  decide +kernel

private theorem cube1_03 :
    T0.toState.clearedNextInverseCube D c 0 0 3 = (W1.get 0).get 3 := by
  decide +kernel

private theorem cube1_12 :
    T0.toState.clearedNextInverseCube D c 0 1 2 = (W1.get 1).get 2 := by
  decide +kernel

private theorem cube1_13 :
    T0.toState.clearedNextInverseCube D c 0 1 3 = (W1.get 1).get 3 := by
  decide +kernel

private theorem cube1_23 :
    T0.toState.clearedNextInverseCube D c 0 2 3 = (W1.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry1 (m : ℕ) (hm : m ≤ 0) (i j : Fin 4) :
    T0.toState.inverseCube m i j = T0.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry1 (i j : Fin 4) : c.inverseCubeStep 0 i j = c.inverseCubeStep 0 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry1 (i j : Fin 4) :
    T0.toState.clearedNextInverseCube D c 0 i j = T0.toState.clearedNextInverseCube D c 0 j i :=
  clearedNextInverseCube_comm D c T0.toState 0 i j
    (scalarSymmetry1 i j) (fun m hm => pastCubeSymmetry1 m hm i j)

private theorem literalCubeSymmetry1 (i j : Fin 4) : (W1.get i).get j = (W1.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries1 (i j : Fin 4) : T0.toState.clearedNextInverseCube D c 0 i j = (W1.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T0.toState 0 0
  · exact cube1_01
  · exact cube1_02
  · exact cube1_03
  · exact (cubeSymmetry1 1 0).trans (cube1_01.trans (literalCubeSymmetry1 0 1))
  · exact clearedNextInverseCube_diag D c T0.toState 0 1
  · exact cube1_12
  · exact cube1_13
  · exact (cubeSymmetry1 2 0).trans (cube1_02.trans (literalCubeSymmetry1 0 2))
  · exact (cubeSymmetry1 2 1).trans (cube1_12.trans (literalCubeSymmetry1 1 2))
  · exact clearedNextInverseCube_diag D c T0.toState 0 2
  · exact cube1_23
  · exact (cubeSymmetry1 3 0).trans (cube1_03.trans (literalCubeSymmetry1 0 3))
  · exact (cubeSymmetry1 3 1).trans (cube1_13.trans (literalCubeSymmetry1 1 3))
  · exact (cubeSymmetry1 3 2).trans (cube1_23.trans (literalCubeSymmetry1 2 3))
  · exact clearedNextInverseCube_diag D c T0.toState 0 3

theorem nextCube1 :
    Vector.ofFn (fun i => Vector.ofFn ((T0.toState.clearedNextInverseCube D c 0) i)) = W1 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries1 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
