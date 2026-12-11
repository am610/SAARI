import SaariVerification.RectangleZeroPGenericWitness.Data4

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube4_01 :
    T3.toState.clearedNextInverseCube D c 3 0 1 = (W4.get 0).get 1 := by
  decide +kernel

private theorem cube4_02 :
    T3.toState.clearedNextInverseCube D c 3 0 2 = (W4.get 0).get 2 := by
  decide +kernel

private theorem cube4_03 :
    T3.toState.clearedNextInverseCube D c 3 0 3 = (W4.get 0).get 3 := by
  decide +kernel

private theorem cube4_12 :
    T3.toState.clearedNextInverseCube D c 3 1 2 = (W4.get 1).get 2 := by
  decide +kernel

private theorem cube4_13 :
    T3.toState.clearedNextInverseCube D c 3 1 3 = (W4.get 1).get 3 := by
  decide +kernel

private theorem cube4_23 :
    T3.toState.clearedNextInverseCube D c 3 2 3 = (W4.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry4 (m : ℕ) (hm : m ≤ 3) (i j : Fin 4) :
    T3.toState.inverseCube m i j = T3.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry4 (i j : Fin 4) : c.inverseCubeStep 3 i j = c.inverseCubeStep 3 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry4 (i j : Fin 4) :
    T3.toState.clearedNextInverseCube D c 3 i j = T3.toState.clearedNextInverseCube D c 3 j i :=
  clearedNextInverseCube_comm D c T3.toState 3 i j
    (scalarSymmetry4 i j) (fun m hm => pastCubeSymmetry4 m hm i j)

private theorem literalCubeSymmetry4 (i j : Fin 4) : (W4.get i).get j = (W4.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries4 (i j : Fin 4) : T3.toState.clearedNextInverseCube D c 3 i j = (W4.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T3.toState 3 0
  · exact cube4_01
  · exact cube4_02
  · exact cube4_03
  · exact (cubeSymmetry4 1 0).trans (cube4_01.trans (literalCubeSymmetry4 0 1))
  · exact clearedNextInverseCube_diag D c T3.toState 3 1
  · exact cube4_12
  · exact cube4_13
  · exact (cubeSymmetry4 2 0).trans (cube4_02.trans (literalCubeSymmetry4 0 2))
  · exact (cubeSymmetry4 2 1).trans (cube4_12.trans (literalCubeSymmetry4 1 2))
  · exact clearedNextInverseCube_diag D c T3.toState 3 2
  · exact cube4_23
  · exact (cubeSymmetry4 3 0).trans (cube4_03.trans (literalCubeSymmetry4 0 3))
  · exact (cubeSymmetry4 3 1).trans (cube4_13.trans (literalCubeSymmetry4 1 3))
  · exact (cubeSymmetry4 3 2).trans (cube4_23.trans (literalCubeSymmetry4 2 3))
  · exact clearedNextInverseCube_diag D c T3.toState 3 3

theorem nextCube4 :
    Vector.ofFn (fun i => Vector.ofFn ((T3.toState.clearedNextInverseCube D c 3) i)) = W4 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries4 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
