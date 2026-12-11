import SaariVerification.PolynomialSylvesterDeterminant
import Mathlib.Algebra.Polynomial.BigOperators

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

/-- Row and column weights bound the degree of every nonzero determinant
term. The weights may come from a certificate for the assignment problem. -/
theorem polynomialMatrix_det_natDegree_le_of_weights {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : Matrix I I R[X]) (rowWeight columnWeight : I → ℕ) (b : ℕ)
    (hEntry : ∀ i j, M i j ≠ 0 → (M i j).natDegree + columnWeight j ≤ rowWeight i)
    (hTotal : (∑ i, rowWeight i) ≤ b + ∑ j, columnWeight j) : M.det.natDegree ≤ b := by
  classical
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let z : R[X] := ∏ i, M (σ i) i
  by_cases hz : z = 0
  · simp [z] at hz
    simp [hz]
  · have hFactor (i : I) : M (σ i) i ≠ 0 := fun h =>
      hz (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have hSum : (∑ i, (M (σ i) i).natDegree) + (∑ i, columnWeight i) ≤
        b + ∑ i, columnWeight i := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun i _ => hEntry (σ i) i (hFactor i)).trans
        ((Equiv.sum_comp σ rowWeight).le.trans hTotal)
    have hDeg : z.natDegree ≤ b :=
      (natDegree_prod_le Finset.univ (fun i => M (σ i) i)).trans (Nat.le_of_add_le_add_right hSum)
    exact natDegree_mul_le.trans (by simpa [z] using hDeg)

private theorem shifted_coeff_degree_add_le {R : Type*} [CommRing R]
    (p : R[X][X]) (d : ℕ) (h : ∀ i, p.coeff i ≠ 0 → (p.coeff i).natDegree + i ≤ d)
    (s j : ℕ) (hn : ((X ^ s * p).coeff j) ≠ 0) :
    ((X ^ s * p).coeff j).natDegree + j ≤ d + s := by
  rw [coeff_X_pow_mul'] at hn ⊢
  split_ifs at hn ⊢ with he
  · have hB := h (j - s) hn
    omega
  · exact (hn rfl).elim

set_option maxHeartbeats 5300000 in
/-- The degree in the coefficient variable is bounded by the row weights
minus the sum of the distinct column indices. -/
theorem polynomialSylvester_det_natDegree_le_of_total_degree {R : Type*} [CommRing R]
    (p q : R[X][X]) (m n dp dq b : ℕ)
    (hp : ∀ i, p.coeff i ≠ 0 → (p.coeff i).natDegree + i ≤ dp)
    (hq : ∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ dq)
    (hb : (∑ i : Fin (m + n), if (i : ℕ) < n then dp + (i : ℕ) else dq + ((i : ℕ) - n)) ≤
      b + (∑ i : Fin (m + n), (i : ℕ))) :
    (polynomialSylvesterMatrix p q m n).det.natDegree ≤ b := by
  classical
  let M := polynomialSylvesterMatrix p q m n
  let weight (i : Fin (m + n)) := if (i : ℕ) < n then dp + (i : ℕ) else dq + ((i : ℕ) - n)
  have hEntry (i j : Fin (m + n)) (hn : M i j ≠ 0) : (M i j).natDegree + (j : ℕ) ≤ weight i := by
    change (if (i : ℕ) < n then (X ^ (i : ℕ) * p).coeff j else (X ^ ((i : ℕ) - n) * q).coeff j) ≠ 0 at hn
    change _ ≤ if (i : ℕ) < n then dp + (i : ℕ) else dq + ((i : ℕ) - n)
    by_cases h : (i : ℕ) < n
    · rw [if_pos h] at hn ⊢
      have he : M i j = (X ^ (i : ℕ) * p).coeff j := if_pos h
      rw [he]
      exact shifted_coeff_degree_add_le p dp hp i j hn
    · rw [if_neg h] at hn ⊢
      have he : M i j = (X ^ ((i : ℕ) - n) * q).coeff j := if_neg h
      rw [he]
      exact shifted_coeff_degree_add_le q dq hq ((i : ℕ) - n) j hn
  exact polynomialMatrix_det_natDegree_le_of_weights M weight Fin.val b hEntry hb

end SaariVerification
