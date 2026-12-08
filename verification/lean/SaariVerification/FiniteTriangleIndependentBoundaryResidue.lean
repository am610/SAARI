import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification.FiniteTriangleIndependentBoundaryResidue

open Polynomial

abbrev Residue := ZMod 113
local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

private def raw : Fin 7 → List ℤ := ![[0, 1], [112, 1], [34, 1], [34, 0, 1], [79, 111, 1], [79, 68, 1], [26, 86, 51, 44, 1]]

private noncomputable def reduced (i : Fin 7) : Residue[X] :=
  (polynomialOfCoefficients (raw i)).map (Int.castRingHom Residue)

private theorem reduced_eq (i : Fin 7) :
    reduced i = finiteTriangleScaleBoundaryFactor (79 : Residue) 102 i := by
  rw [reduced, ← polynomialOfCoefficients_boundaryFactor, map_polynomialOfCoefficients]
  congr 1
  fin_cases i <;> decide +kernel

private theorem coprime_of_lt (i j : Fin 7) (hij : i < j) : IsCoprime (reduced i) (reduced j) := by
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬ (0 : Fin 7) < 0) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 1)
      [1] [112] [111, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 2)
      [103] [10] [3, 1] 1000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 3)
      [0, 103] [10] [3, 0, 1] 1000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 4)
      [93, 10] [103] [72, 102, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 5)
      [2, 10] [103] [72, 62, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 0) (raw 6)
      [101, 98, 7, 13] [100] [23, 77, 46, 39, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (1 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (1 : Fin 7) < 1) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 1) (raw 2)
      [71] [42] [83, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 1) (raw 3)
      [71, 71] [42] [83, 71, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 1) (raw 4)
      [71, 42] [71] [120, 112, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 1) (raw 5)
      [40, 71] [42] [69, 96, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 1) (raw 6)
      [98, 43, 59, 44] [69] [113, 96, 90, 71, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 2) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 2) (raw 3)
      [42, 32] [81] [37, 10, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 2) (raw 4)
      [91, 32] [81] [84, 90, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 2) (raw 5)
      [42, 81] [32] [35, 44, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 2) (raw 6)
      [111, 102, 43, 106] [7] [35, 37, 17, 35, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 3) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 3) (raw 4)
      [102, 16] [92, 97] [95, 163, 97, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 3) (raw 5)
      [26, 97] [16, 16] [19, 50, 10, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 3) (raw 6)
      [90, 58, 98, 20] [104, 93] [51, 118, 148, 89, 38, 1] 1000000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 4) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 4) (raw 5)
      [71, 16] [32, 97] [72, 168, 75, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 113 (raw 4) (raw 6)
      [40, 65, 92, 62] [48, 51] [39, 133, 189, 176, 82, 1] 1000000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 4) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 5) hij)
  · exact modular_coprime_of_packed_bezout 113 (raw 5) (raw 6)
      [55, 95, 85, 40] [85, 73] [58, 181, 211, 146, 54, 1] 1000000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 4) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 5) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 6) hij)

theorem pairwise_coprime : Pairwise fun i j : Fin 7 =>
    IsCoprime (finiteTriangleScaleBoundaryFactor (79 : Residue) 102 i)
      (finiteTriangleScaleBoundaryFactor (79 : Residue) 102 j) := by
  intro i j hij
  rw [← reduced_eq i, ← reduced_eq j]
  rcases lt_or_gt_of_ne hij with h | h
  · exact coprime_of_lt i j h
  · exact (coprime_of_lt j i h).symm

end SaariVerification.FiniteTriangleIndependentBoundaryResidue
