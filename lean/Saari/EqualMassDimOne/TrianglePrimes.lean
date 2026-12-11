import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open Polynomial
open scoped Polynomial

namespace Saari.EqualMass

noncomputable def goldenTrianglePolynomial : ℤ[X] := X ^ 2 - X - 1

def goldenTriangleRoots : Fin 2 → ZMod 89 := ![10, 80]

theorem goldenTriangle_split :
    goldenTrianglePolynomial.map (Int.castRingHom (ZMod 89)) =
      ∏ i, (X - C (goldenTriangleRoots i)) := by
  simp only [goldenTrianglePolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, goldenTriangleRoots,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Polynomial.C_ofNat]
  ring_nf
  reduce_mod_char

noncomputable def independentTrianglePolynomial : ℤ[X] := ((1 + X + X ^ 2) ^ 3 - 4 * X ^ 2 * (1 + X) ^ 2) ^ 2 - 7 * X ^ 4 * (1 + X) ^ 4

def independentTriangleRoots : Fin 12 → ZMod 389 := ![50, 55, 61, 69, 98, 131, 257, 290, 319, 327, 333, 338]

theorem independentTriangle_split :
    independentTrianglePolynomial.map (Int.castRingHom (ZMod 389)) =
      ∏ i, (X - C (independentTriangleRoots i)) := by
  simp only [independentTrianglePolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, independentTriangleRoots,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Polynomial.C_ofNat]
  ring_nf
  reduce_mod_char
  ring_nf
  reduce_mod_char

theorem goldenTriangle_monic_degree :
    goldenTrianglePolynomial.Monic ∧ goldenTrianglePolynomial.natDegree = 2 := by
  unfold goldenTrianglePolynomial
  exact ⟨by monicity!, by compute_degree!⟩

theorem independentTriangle_monic_degree :
    independentTrianglePolynomial.Monic ∧ independentTrianglePolynomial.natDegree = 12 := by
  unfold independentTrianglePolynomial
  exact ⟨by monicity!, by compute_degree!⟩

end Saari.EqualMass
