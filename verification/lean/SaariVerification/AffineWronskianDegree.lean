import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
The polynomial numerators of the derivatives of a reciprocal square
root of a quadratic have degree at most the derivative order. The
determinant obtained by clearing denominators in the affine-line
Wronskian therefore has degree at most 51 for six distances.
-/
namespace SaariVerification

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

/-- Polynomial numerators in (f^{(n)}=f P_n/p^n) for (f=p^{-1/2}). -/
noncomputable def reciprocalSqrtDerivativeNumerator (p : k[X]) : ℕ → k[X]
  | 0 => 1
  | n + 1 => p * (reciprocalSqrtDerivativeNumerator p n).derivative -
      C ((n : k) + 1 / 2) * p.derivative * reciprocalSqrtDerivativeNumerator p n

theorem reciprocalSqrtDerivativeNumerator_degree_le (p : k[X]) (hp : p.natDegree ≤ 2)
    (n : ℕ) : (reciprocalSqrtDerivativeNumerator p n).natDegree ≤ n := by
  induction n with
  | zero => simp [reciprocalSqrtDerivativeNumerator]
  | succ n ih =>
    let P := reciprocalSqrtDerivativeNumerator p n
    change P.natDegree ≤ n at ih
    change (p * P.derivative - C ((n : k) + 1 / 2) * p.derivative * P).natDegree ≤ n + 1
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · by_cases h : n = 0
      · subst n
        simp [P, reciprocalSqrtDerivativeNumerator]
      · have hd := natDegree_derivative_le P
        have hProd := natDegree_mul_le (p := p) (q := P.derivative)
        omega
    · have hd := natDegree_derivative_le p
      calc
        _ ≤ (C ((n : k) + 1 / 2) * p.derivative).natDegree + P.natDegree := natDegree_mul_le
        _ ≤ p.derivative.natDegree + n := by
          apply Nat.add_le_add _ ih
          simpa only [natDegree_C, zero_add] using
            (natDegree_mul_le (p := C ((n : k) + 1 / 2)) (q := p.derivative))
        _ ≤ n + 1 := by omega

private theorem matrix_natDegree_det_le_sum_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k[X]) (d : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ d i) :
    M.det.natDegree ≤ ∑ i, d i := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (↑(Equiv.Perm.sign σ : ℤ) : k[X]).natDegree = 0 := by
    rw [← map_intCast (C : k →+* k[X]), natDegree_C]
  calc
    _ ≤ (↑(Equiv.Perm.sign σ : ℤ) : k[X]).natDegree +
        (∏ i, M.transpose (σ i) i).natDegree := natDegree_mul_le
    _ ≤ ∑ i, d i := by
      rw [hs, zero_add]
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun i _ => h i (σ i)))

/-- The degree of the determinant of the cleared Wronskian for at most
    six affine-line distances is at most 51. -/
theorem affineLine_clearedWronskian_degree_le {n : ℕ} (hn : n ≤ 6)
    (p : Fin n → k[X]) (hp : ∀ i, (p i).natDegree ≤ 2) :
    (Matrix.of (fun (j i : Fin n) => reciprocalSqrtDerivativeNumerator (p i) (j.val + 1) *
      p i ^ (n - (j.val + 1)))).det.natDegree ≤ 51 := by
  let M := Matrix.of (fun (j i : Fin n) => reciprocalSqrtDerivativeNumerator (p i) (j.val + 1) *
    p i ^ (n - (j.val + 1)))
  let d (j : Fin n) := 2 * n - (j.val + 1)
  have hRow (j i : Fin n) : (M j i).natDegree ≤ d j := by
    have hP := reciprocalSqrtDerivativeNumerator_degree_le (p i) (hp i) (j.val + 1)
    have hpw := natDegree_pow_le_of_le (n - (j.val + 1)) (hp i)
    have h := j.isLt
    refine natDegree_mul_le.trans ((Nat.add_le_add hP hpw).trans ?_)
    dsimp [d]
    omega
  refine (matrix_natDegree_det_le_sum_rows M d hRow).trans ?_
  have hBound : ∀ m : Fin 7, (∑ j : Fin m.val, (2 * m.val - (j.val + 1))) ≤ 51 := by decide
  exact hBound ⟨n, by omega⟩

end SaariVerification
