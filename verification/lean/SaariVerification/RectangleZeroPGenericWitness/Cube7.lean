import SaariVerification.RectangleZeroPGenericWitness.Data7

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube7_01 :
    T6.toState.clearedNextInverseCube D c 6 0 1 = (W7.get 0).get 1 := by
  decide +kernel

private theorem cube7_02 :
    T6.toState.clearedNextInverseCube D c 6 0 2 = (W7.get 0).get 2 := by
  decide +kernel

private theorem cube7_03 :
    T6.toState.clearedNextInverseCube D c 6 0 3 = (W7.get 0).get 3 := by
  decide +kernel

private theorem cube7_12 :
    T6.toState.clearedNextInverseCube D c 6 1 2 = (W7.get 1).get 2 := by
  decide +kernel

private theorem cube7_13 :
    T6.toState.clearedNextInverseCube D c 6 1 3 = (W7.get 1).get 3 := by
  decide +kernel

private theorem cube7_23 :
    T6.toState.clearedNextInverseCube D c 6 2 3 = (W7.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry7 (m : ℕ) (hm : m ≤ 6) (i j : Fin 4) :
    T6.toState.inverseCube m i j = T6.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry7 (i j : Fin 4) : c.inverseCubeStep 6 i j = c.inverseCubeStep 6 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry7 (i j : Fin 4) :
    T6.toState.clearedNextInverseCube D c 6 i j = T6.toState.clearedNextInverseCube D c 6 j i :=
  clearedNextInverseCube_comm D c T6.toState 6 i j
    (scalarSymmetry7 i j) (fun m hm => pastCubeSymmetry7 m hm i j)

private theorem literalCubeSymmetry7 (i j : Fin 4) : (W7.get i).get j = (W7.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries7 (i j : Fin 4) : T6.toState.clearedNextInverseCube D c 6 i j = (W7.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T6.toState 6 0
  · exact cube7_01
  · exact cube7_02
  · exact cube7_03
  · exact (cubeSymmetry7 1 0).trans (cube7_01.trans (literalCubeSymmetry7 0 1))
  · exact clearedNextInverseCube_diag D c T6.toState 6 1
  · exact cube7_12
  · exact cube7_13
  · exact (cubeSymmetry7 2 0).trans (cube7_02.trans (literalCubeSymmetry7 0 2))
  · exact (cubeSymmetry7 2 1).trans (cube7_12.trans (literalCubeSymmetry7 1 2))
  · exact clearedNextInverseCube_diag D c T6.toState 6 2
  · exact cube7_23
  · exact (cubeSymmetry7 3 0).trans (cube7_03.trans (literalCubeSymmetry7 0 3))
  · exact (cubeSymmetry7 3 1).trans (cube7_13.trans (literalCubeSymmetry7 1 3))
  · exact (cubeSymmetry7 3 2).trans (cube7_23.trans (literalCubeSymmetry7 2 3))
  · exact clearedNextInverseCube_diag D c T6.toState 6 3

theorem nextCube7 :
    Vector.ofFn (fun i => Vector.ofFn ((T6.toState.clearedNextInverseCube D c 6) i)) = W7 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries7 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
