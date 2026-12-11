import SaariVerification.PolynomialSylvesterDeterminant

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

/-- Lower bounds on entry divisibility give a power dividing the
determinant, using row and column weights for the permutation terms. -/
theorem pow_dvd_det_of_entry_weights {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (A : Matrix I I R) (d : R) (power : I → I → ℕ)
    (rowWeight columnWeight : I → ℕ) (b : ℕ)
    (hDvd : ∀ i j, d ^ power i j ∣ A i j)
    (hWeight : ∀ i j, rowWeight i ≤ power i j + columnWeight j)
    (hTotal : b + (∑ j, columnWeight j) ≤ ∑ i, rowWeight i) : d ^ b ∣ A.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  have hProd := Finset.prod_dvd_prod_of_dvd
    (s := (Finset.univ : Finset I)) (fun i => d ^ power (σ i) i) (fun i => A (σ i) i)
    (fun i _ => hDvd (σ i) i)
  rw [Finset.prod_pow_eq_pow_sum] at hProd
  have hSum : b + (∑ j, columnWeight j) ≤ (∑ i, power (σ i) i) + ∑ j, columnWeight j := by
    rw [← Finset.sum_add_distrib]
    exact hTotal.trans ((Equiv.sum_comp σ rowWeight).symm.le.trans
      (Finset.sum_le_sum fun i _ => hWeight (σ i) i))
  exact dvd_mul_of_dvd_right ((pow_dvd_pow d (Nat.le_of_add_le_add_right hSum)).trans hProd) _

/-- Row shifts give the entrywise divisibilities in a Sylvester
matrix directly from the coefficient divisibilities. -/
theorem pow_dvd_sylvester_of_coefficient_weights {R : Type*} [CommRing R]
    (p q : R[X]) (m n : ℕ) (d : R) (pPower qPower : ℕ → ℕ)
    (rowWeight columnWeight : Fin (m + n) → ℕ) (b : ℕ)
    (hP : ∀ i, d ^ pPower i ∣ p.coeff i) (hQ : ∀ i, d ^ qPower i ∣ q.coeff i)
    (hWeight : ∀ i j : Fin (m + n),
      (i.val < n → i.val ≤ j.val → rowWeight i ≤ pPower (j.val - i.val) + columnWeight j) ∧
      (n ≤ i.val → i.val - n ≤ j.val → rowWeight i ≤ qPower (j.val - (i.val - n)) + columnWeight j))
    (hTotal : b + (∑ j, columnWeight j) ≤ ∑ i, rowWeight i) :
    d ^ b ∣ (polynomialSylvesterMatrix p q m n).det := by
  let power (i j : Fin (m + n)) :=
    if i.val < n then (if i.val ≤ j.val then pPower (j.val - i.val) else rowWeight i)
    else if i.val - n ≤ j.val then qPower (j.val - (i.val - n)) else rowWeight i
  apply pow_dvd_det_of_entry_weights _ _ power rowWeight columnWeight _ _ _ hTotal
  · intro i j
    simp only [polynomialSylvesterMatrix, Matrix.of_apply, coeff_X_pow_mul', power]
    split_ifs <;> first | exact hP _ | exact hQ _ | exact dvd_zero _
  · intro i j
    dsimp only [power]
    split_ifs with hi hj hj
    · exact (hWeight i j).1 hi hj
    · exact Nat.le_add_right _ _
    · exact (hWeight i j).2 (by omega) hj
    · exact Nat.le_add_right _ _

end SaariVerification
