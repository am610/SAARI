import SaariVerification.RectangleZeroPGenericWitness.Data6

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness

open RectangleCoefficientState RectangleCoefficientScalars

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

private theorem cube6_01 :
    T5.toState.clearedNextInverseCube D c 5 0 1 = (W6.get 0).get 1 := by
  decide +kernel

private theorem cube6_02 :
    T5.toState.clearedNextInverseCube D c 5 0 2 = (W6.get 0).get 2 := by
  decide +kernel

private theorem cube6_03 :
    T5.toState.clearedNextInverseCube D c 5 0 3 = (W6.get 0).get 3 := by
  decide +kernel

private theorem cube6_12 :
    T5.toState.clearedNextInverseCube D c 5 1 2 = (W6.get 1).get 2 := by
  decide +kernel

private theorem cube6_13 :
    T5.toState.clearedNextInverseCube D c 5 1 3 = (W6.get 1).get 3 := by
  decide +kernel

private theorem cube6_23 :
    T5.toState.clearedNextInverseCube D c 5 2 3 = (W6.get 2).get 3 := by
  decide +kernel

private theorem pastCubeSymmetry6 (m : ℕ) (hm : m ≤ 5) (i j : Fin 4) :
    T5.toState.inverseCube m i j = T5.toState.inverseCube m j i := by
  interval_cases m
  all_goals fin_cases i <;> fin_cases j <;> rfl

private theorem scalarSymmetry6 (i j : Fin 4) : c.inverseCubeStep 5 i j = c.inverseCubeStep 5 j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cubeSymmetry6 (i j : Fin 4) :
    T5.toState.clearedNextInverseCube D c 5 i j = T5.toState.clearedNextInverseCube D c 5 j i :=
  clearedNextInverseCube_comm D c T5.toState 5 i j
    (scalarSymmetry6 i j) (fun m hm => pastCubeSymmetry6 m hm i j)

private theorem literalCubeSymmetry6 (i j : Fin 4) : (W6.get i).get j = (W6.get j).get i := by
  fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] clearedNextInverseCube clearedNextPosition

private theorem cubeEntries6 (i j : Fin 4) : T5.toState.clearedNextInverseCube D c 5 i j = (W6.get i).get j := by
  fin_cases i <;> fin_cases j
  · exact clearedNextInverseCube_diag D c T5.toState 5 0
  · exact cube6_01
  · exact cube6_02
  · exact cube6_03
  · exact (cubeSymmetry6 1 0).trans (cube6_01.trans (literalCubeSymmetry6 0 1))
  · exact clearedNextInverseCube_diag D c T5.toState 5 1
  · exact cube6_12
  · exact cube6_13
  · exact (cubeSymmetry6 2 0).trans (cube6_02.trans (literalCubeSymmetry6 0 2))
  · exact (cubeSymmetry6 2 1).trans (cube6_12.trans (literalCubeSymmetry6 1 2))
  · exact clearedNextInverseCube_diag D c T5.toState 5 2
  · exact cube6_23
  · exact (cubeSymmetry6 3 0).trans (cube6_03.trans (literalCubeSymmetry6 0 3))
  · exact (cubeSymmetry6 3 1).trans (cube6_13.trans (literalCubeSymmetry6 1 3))
  · exact (cubeSymmetry6 3 2).trans (cube6_23.trans (literalCubeSymmetry6 2 3))
  · exact clearedNextInverseCube_diag D c T5.toState 5 3

theorem nextCube6 :
    Vector.ofFn (fun i => Vector.ofFn ((T5.toState.clearedNextInverseCube D c 5) i)) = W6 := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  exact cubeEntries6 ⟨i, hi⟩ ⟨j, hj⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate.GenericIntegerWitness
