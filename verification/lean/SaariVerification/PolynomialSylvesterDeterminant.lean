import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

/-- The Sylvester matrix with fixed degree bounds has the shifted
coefficient rows of both polynomials. -/
noncomputable def polynomialSylvesterMatrix {R : Type*} [CommRing R]
    (p q : R[X]) (m n : ℕ) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) < n then (X ^ (i : ℕ) * p).coeff j
    else (X ^ ((i : ℕ) - n) * q).coeff j

/-- The fixed-degree Sylvester determinant commutes with specialization,
including at points where polynomial degrees drop. -/
theorem polynomialSylvesterMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p q : R[X]) (m n : ℕ) :
    f.mapMatrix (polynomialSylvesterMatrix p q m n) =
      polynomialSylvesterMatrix (p.map f) (q.map f) m n := by
  ext i j
  change f (if (i : ℕ) < n then (X ^ (i : ℕ) * p).coeff j
      else (X ^ ((i : ℕ) - n) * q).coeff j) =
    if (i : ℕ) < n then (X ^ (i : ℕ) * p.map f).coeff j
      else (X ^ ((i : ℕ) - n) * q.map f).coeff j
  split_ifs <;> rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

set_option maxHeartbeats 4800000 in
/-- A common root gives a nonzero evaluation vector in the kernel
even when the nominal degree bounds exceed the specialized degrees. -/
theorem polynomialSylvester_det_eq_zero_of_common_root {F : Type*} [Field F]
    (p q : F[X]) (m n : ℕ) (hSize : 0 < m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (x : F) (hP : p.eval x = 0) (hQ : q.eval x = 0) :
    (polynomialSylvesterMatrix p q m n).det = 0 := by
  classical
  let M := polynomialSylvesterMatrix p q m n
  let v (i : Fin (m + n)) := x ^ (i : ℕ)
  have hEval (a : F[X]) (d : ℕ) (ha : a.natDegree + d < m + n) (ha₀ : a.eval x = 0) :
      (∑ j : Fin (m + n), (X ^ d * a).coeff j * v j) = 0 := by
    have hDeg : (X ^ d * a).natDegree < m + n := by
      have h := (natDegree_mul_le (p := (X : F[X]) ^ d) (q := a)).trans
        (Nat.add_le_add_right (natDegree_X_pow_le (R := F) d) a.natDegree)
      omega
    have hAt := eval_eq_sum_range' hDeg x
    rw [eval_mul, eval_pow, eval_X, ha₀, mul_zero] at hAt
    change (∑ j : Fin (m + n), (X ^ d * a).coeff j * x ^ (j : ℕ)) = 0
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => ((X : F[X]) ^ d * a).coeff j * x ^ j) (m + n)).trans hAt.symm
  have hKernel : M.mulVec v = 0 := by
    funext i
    change (∑ j : Fin (m + n), (if (i : ℕ) < n then (X ^ (i : ℕ) * p).coeff j
      else (X ^ ((i : ℕ) - n) * q).coeff j) * v j) = 0
    by_cases h : (i : ℕ) < n
    · simp only [h, if_true]
      exact hEval p i (by omega) hP
    · simp only [h, if_false]
      exact hEval q ((i : ℕ) - n) (by have hi := i.isLt; omega) hQ
  change M.det = 0
  refine Classical.byContradiction ?_
  intro h
  have hInj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))
  have hv : v = 0 := hInj (by rw [hKernel, Matrix.mulVec_zero])
  have h₀ := congrFun hv (⟨0, hSize⟩ : Fin (m + n))
  change x ^ (0 : ℕ) = 0 at h₀
  exact one_ne_zero ((pow_zero x).symm.trans h₀)

/-- A common root after applying a ring homomorphism annihilates the
image of the original fixed-degree Sylvester determinant. -/
theorem polynomialSylvester_map_det_eq_zero_of_common_root {R F : Type*}
    [CommRing R] [Field F] (f : R →+* F) (p q : R[X])
    (m n : ℕ) (hSize : 0 < m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (x : F) (hP : p.eval₂ f x = 0) (hQ : q.eval₂ f x = 0) :
    f (polynomialSylvesterMatrix p q m n).det = 0 := by
  rw [f.map_det, polynomialSylvesterMatrix_map]
  exact polynomialSylvester_det_eq_zero_of_common_root (p.map f) (q.map f) m n hSize
    (natDegree_map_le.trans hp) (natDegree_map_le.trans hq) x
    ((eval_map f x).trans hP) ((eval_map f x).trans hQ)

end SaariVerification
