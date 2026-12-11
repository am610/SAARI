import SaariVerification.FiniteTriangleBoundaryResidues

namespace SaariVerification.FiniteTriangleGoldenBoundaryResidue

open Polynomial

abbrev Residue := ZMod 89
local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

private def raw : Fin 7 → List ℤ := ![[0, 1], [88, 1], [80, 1], [80, 0, 1], [9, 87, 1], [9, 71, 1], [81, 58, 56, 46, 1]]

private noncomputable def reduced (i : Fin 7) : Residue[X] :=
  (polynomialOfCoefficients (raw i)).map (Int.castRingHom Residue)

private theorem reduced_eq (i : Fin 7) :
    reduced i = finiteTriangleScaleBoundaryFactor (9 : Residue) 33 i := by
  rw [reduced, ← polynomialOfCoefficients_boundaryFactor, map_polynomialOfCoefficients]
  congr 1
  fin_cases i <;> decide +kernel

private theorem coprime_of_lt (i j : Fin 7) (hij : i < j) : IsCoprime (reduced i) (reduced j) := by
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬ (0 : Fin 7) < 0) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 1)
      [1] [88] [87, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 2)
      [10] [79] [71, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 3)
      [0, 10] [79] [71, 0, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 4)
      [20, 79] [10] [1, 10, 1] 10000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 5)
      [2, 79] [10] [1, 8, 1] 10000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 0) (raw 6)
      [74, 7, 28, 78] [11] [10, 8, 7, 6, 1] 10000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (1 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (1 : Fin 7) < 1) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 1) (raw 2)
      [78] [11] [87, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 1) (raw 3)
      [78, 78] [11] [87, 78, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 1) (raw 4)
      [78, 11] [78] [85, 88, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 1) (raw 5)
      [9, 78] [11] [10, 86, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 1) (raw 6)
      [10, 86, 9, 57] [32] [39, 106, 30, 73, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (2 : Fin 7) < 2) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 2) (raw 3)
      [11, 21] [68] [71, 19, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 2) (raw 4)
      [58, 21] [68] [59, 86, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 2) (raw 5)
      [11, 68] [21] [12, 78, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 2) (raw 6)
      [43, 68, 42, 4] [85] [116, 117, 92, 48, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (3 : Fin 7) < 3) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 3) (raw 4)
      [29, 55] [39, 34] [30, 91, 34, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 3) (raw 5)
      [45, 34] [55, 55] [46, 80, 45, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 3) (raw 6)
      [14, 80, 44, 41] [62, 48] [69, 156, 110, 100, 26, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (4 : Fin 7) < 4) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 4) (raw 5)
      [78, 55] [21, 34] [10, 102, 82, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact modular_coprime_of_packed_bezout 89 (raw 4) (raw 6)
      [21, 2, 86, 44] [68, 45] [64, 106, 83, 152, 68, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 4) hij)
  · exact False.elim ((by decide : ¬ (5 : Fin 7) < 5) hij)
  · exact modular_coprime_of_packed_bezout 89 (raw 5) (raw 6)
      [44, 29, 12, 6] [16, 83] [19, 124, 89, 71, 48, 1] 100000 (by decide) (by decide +kernel) (by decide +kernel)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 0) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 1) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 2) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 3) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 4) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 5) hij)
  · exact False.elim ((by decide : ¬ (6 : Fin 7) < 6) hij)

theorem pairwise_coprime : Pairwise fun i j : Fin 7 =>
    IsCoprime (finiteTriangleScaleBoundaryFactor (9 : Residue) 33 i)
      (finiteTriangleScaleBoundaryFactor (9 : Residue) 33 j) := by
  intro i j hij
  rw [← reduced_eq i, ← reduced_eq j]
  rcases lt_or_gt_of_ne hij with h | h
  · exact coprime_of_lt i j h
  · exact (coprime_of_lt j i h).symm

end SaariVerification.FiniteTriangleGoldenBoundaryResidue
