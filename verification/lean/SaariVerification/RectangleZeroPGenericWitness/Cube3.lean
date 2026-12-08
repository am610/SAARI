import SaariVerification.RectangleZeroPGenericWitness.Data3

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube3_01 :
    T2.toState.clearedNextInverseCube D c 2 0 1 = (W3.get 0).get 1 := by
  decide +kernel

private theorem cube3_02 :
    T2.toState.clearedNextInverseCube D c 2 0 2 = (W3.get 0).get 2 := by
  decide +kernel

private theorem cube3_03 :
    T2.toState.clearedNextInverseCube D c 2 0 3 = (W3.get 0).get 3 := by
  decide +kernel

private theorem cube3_12 :
    T2.toState.clearedNextInverseCube D c 2 1 2 = (W3.get 1).get 2 := by
  decide +kernel

private theorem cube3_13 :
    T2.toState.clearedNextInverseCube D c 2 1 3 = (W3.get 1).get 3 := by
  decide +kernel

private theorem cube3_23 :
    T2.toState.clearedNextInverseCube D c 2 2 3 = (W3.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry3 (m : ℕ) (hm : m ≤ 2) (i j : Fin 4) :
    T2.toState.inverseCube m i j = T2.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry3 (i j : Fin 4) : c.inverseCubeStep 2 i j = c.inverseCubeStep 2 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry3 (i j : Fin 4) :
    T2.toState.clearedNextInverseCube D c 2 i j = T2.toState.clearedNextInverseCube D c 2 j i :=
  clearedNextInverseCube_comm D c T2.toState 2 i j
    (scalarSymmetry3 i j) (fun m hm => pastCubeSymmetry3 m hm i j)

private theorem literalCubeSymmetry3 (i j : Fin 4) : (W3.get i).get j = (W3.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries3 (i j : Fin 4) : T2.toState.clearedNextInverseCube D c 2 i j = (W3.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T2.toState 2 0
  · exact cube3_01
  · exact cube3_02
  · exact cube3_03
  · exact (cubeSymmetry3 1 0).trans (cube3_01.trans (literalCubeSymmetry3 0 1))
  · exact clearedNextInverseCube_diag D c T2.toState 2 1
  · exact cube3_12
  · exact cube3_13
  · exact (cubeSymmetry3 2 0).trans (cube3_02.trans (literalCubeSymmetry3 0 2))
  · exact (cubeSymmetry3 2 1).trans (cube3_12.trans (literalCubeSymmetry3 1 2))
  · exact clearedNextInverseCube_diag D c T2.toState 2 2
  · exact cube3_23
  · exact (cubeSymmetry3 3 0).trans (cube3_03.trans (literalCubeSymmetry3 0 3))
  · exact (cubeSymmetry3 3 1).trans (cube3_13.trans (literalCubeSymmetry3 1 3))
  · exact (cubeSymmetry3 3 2).trans (cube3_23.trans (literalCubeSymmetry3 2 3))
  · exact clearedNextInverseCube_diag D c T2.toState 2 3

theorem nextCube3 :
    Vector.ofFn (fun i => Vector.ofFn ((T2.toState.clearedNextInverseCube D c 2) i)) = W3 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries3 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
