import SaariVerification.PolynomialSylvesterDeterminant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Basic

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

private theorem sylvester_split_rows {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (f : Fin (m + n) → M) :
    (∑ i, f i) =
      (∑ i : Fin n, f ⟨i, by have h := i.isLt; omega⟩) +
      ∑ i : Fin m, f ⟨n + i, by have h := i.isLt; omega⟩ := by
  let e : Fin (n + m) ≃ Fin (m + n) :=
    { toFun := fun i => ⟨i, by have h := i.isLt; omega⟩
      invFun := fun i => ⟨i, by have h := i.isLt; omega⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  calc
    _ = ∑ i : Fin (n + m), f (e i) := (Equiv.sum_comp e f).symm
    _ = _ := Fin.sum_univ_add (f ∘ e)

private theorem sylvester_rowCombination_coeff {F : Type*} [Field F] {n : ℕ}
    (c : Fin n → F) (j : Fin n) :
    (∑ i : Fin n, monomial (i : ℕ) (c i)).coeff j = c j := by
  rw [finset_sum_coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact coeff_monomial_same _ _
  · intro i _ hij
    rw [coeff_monomial, if_neg (fun h => hij (Fin.ext h))]

private theorem sylvester_rowCombination_coeff_eq_zero {F : Type*} [Field F] {n : ℕ}
    (c : Fin n → F) (j : ℕ) (hj : n ≤ j) :
    (∑ i : Fin n, monomial (i : ℕ) (c i)).coeff j = 0 := by
  rw [finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial, if_neg (by have hi := i.isLt; omega)]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 13700000 in
/-- A coprime pair has nonzero Sylvester determinant when the first
degree is exact and the second is bounded by the chosen matrix size. -/
theorem polynomialSylvester_det_ne_zero_of_isCoprime_of_right_degree_le {F : Type*} [Field F]
    (p q : F[X]) (n : ℕ) (hp : p ≠ 0) (hq : q.natDegree ≤ n) (hPQ : IsCoprime p q) :
    (polynomialSylvesterMatrix p q p.natDegree n).det ≠ 0 := by
  classical
  intro hDet
  let m := p.natDegree
  let M := polynomialSylvesterMatrix p q m n
  obtain ⟨v, hNZ, hKer⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (show M.det = 0 from hDet)
  let first (i : Fin n) : Fin (m + n) := ⟨i, by have hi := i.isLt; omega⟩
  let last (i : Fin m) : Fin (m + n) := ⟨n + i, by have hi := i.isLt; omega⟩
  let A := ∑ i : Fin n, monomial (i : ℕ) (v (first i))
  let B := ∑ i : Fin m, monomial (i : ℕ) (v (last i))
  let row (i : Fin (m + n)) := if (i : ℕ) < n then X ^ (i : ℕ) * p else X ^ ((i : ℕ) - n) * q
  have hFirst (i : Fin n) : row (first i) = X ^ (i : ℕ) * p := by
    change (if (i : ℕ) < n then X ^ (i : ℕ) * p else X ^ ((i : ℕ) - n) * q) = _
    rw [if_pos i.isLt]
  have hLast (i : Fin m) : row (last i) = X ^ (i : ℕ) * q := by
    change (if n + (i : ℕ) < n then X ^ (n + (i : ℕ)) * p else X ^ (n + (i : ℕ) - n) * q) = _
    rw [if_neg (by omega : ¬ n + (i : ℕ) < n), Nat.add_sub_cancel_left]
  have hRow : (∑ i, C (v i) * row i) = A * p + B * q := by
    have h := sylvester_split_rows (fun i => C (v i) * row i)
    change (∑ i, C (v i) * row i) = (∑ i : Fin n, C (v (first i)) * row (first i)) +
      (∑ i : Fin m, C (v (last i)) * row (last i)) at h
    rw [h]
    simp only [hFirst, hLast, ← mul_assoc, C_mul_X_pow_eq_monomial, ← Finset.sum_mul, A, B]
  have hZero : (∑ i, C (v i) * row i) = 0 := by
    apply Polynomial.ext
    intro j
    rw [finset_sum_coeff, coeff_zero]
    simp only [coeff_C_mul]
    by_cases hj : j < m + n
    · have h := congrFun hKer (⟨j, hj⟩ : Fin (m + n))
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, polynomialSylvesterMatrix, Matrix.of_apply] at h
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      dsimp only [row]
      split_ifs <;> rfl
    · apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      have hDeg : (row i).natDegree < m + n := by
        dsimp only [row]
        split_ifs with h
        · calc
            (X ^ (i : ℕ) * p).natDegree ≤ (i : ℕ) + m := natDegree_mul_le.trans
              (Nat.add_le_add_right (natDegree_X_pow_le (R := F) _) m)
            _ < m + n := by omega
        · calc
            (X ^ ((i : ℕ) - n) * q).natDegree ≤ (i : ℕ) - n + n := natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_X_pow_le (R := F) _) hq)
            _ < m + n := by omega
      rw [coeff_eq_zero_of_natDegree_lt (hDeg.trans_le (le_of_not_gt hj)), mul_zero]
  have hAB : A * p + B * q = 0 := hRow.symm.trans hZero
  have hDvd : p ∣ B := hPQ.dvd_of_dvd_mul_right ⟨-A, by
    rw [eq_neg_of_add_eq_zero_right hAB, mul_neg, mul_comm A p]⟩
  have hB : B = 0 := by
    by_cases hnB : B = 0
    · exact hnB
    · have hD : m ≤ B.natDegree := natDegree_le_of_dvd hDvd hnB
      have hC : B.coeff B.natDegree = 0 := sylvester_rowCombination_coeff_eq_zero (v ∘ last) _ hD
      exact ((leadingCoeff_ne_zero.mpr hnB) hC).elim
  have hA : A = 0 := by
    rw [hB, zero_mul, add_zero] at hAB
    exact (mul_eq_zero.mp hAB).resolve_right hp
  have hV : v = 0 := by
    funext i
    by_cases hi : (i : ℕ) < n
    · let j : Fin n := ⟨i, hi⟩
      have he : first j = i := Fin.ext rfl
      have h : A.coeff j = v (first j) := sylvester_rowCombination_coeff (v ∘ first) j
      rw [hA, coeff_zero, he] at h
      exact h.symm
    · let j : Fin m := ⟨(i : ℕ) - n, by have h := i.isLt; omega⟩
      have he : last j = i := Fin.ext (by dsimp only [last, j]; omega)
      have h : B.coeff j = v (last j) := sylvester_rowCombination_coeff (v ∘ last) j
      rw [hB, coeff_zero, he] at h
      exact h.symm
  exact hNZ hV

/-- The usual Sylvester determinant of a coprime pair is nonzero. -/
theorem polynomialSylvester_det_ne_zero_of_isCoprime {F : Type*} [Field F]
    (p q : F[X]) (hp : p ≠ 0) (_hq : q ≠ 0) (hPQ : IsCoprime p q) :
    (polynomialSylvesterMatrix p q p.natDegree q.natDegree).det ≠ 0 :=
  polynomialSylvester_det_ne_zero_of_isCoprime_of_right_degree_le p q q.natDegree hp le_rfl hPQ

/-- Coprime reduction rules out a common root when the leading degree of
the first polynomial survives reduction. -/
theorem no_common_root_of_coprime_reduction_of_left_degree {R F K : Type*} [CommRing R] [Field F] [Field K]
    (red : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (p q : R[X]) (m n : ℕ) (hSize : 0 < m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hpm : (p.map red).natDegree = m) (hp₀ : p.map red ≠ 0) (hPQ : IsCoprime (p.map red) (q.map red))
    (x : K) (hP : p.eval₂ ι x = 0) (hQ : q.eval₂ ι x = 0) : False := by
  have hz := polynomialSylvester_map_det_eq_zero_of_common_root ι p q m n hSize hp hq x hP hQ
  have hDet : (polynomialSylvesterMatrix p q m n).det = 0 := hι (hz.trans (map_zero ι).symm)
  have hRed := congrArg red hDet
  rw [red.map_det, polynomialSylvesterMatrix_map, map_zero, ← hpm] at hRed
  exact polynomialSylvester_det_ne_zero_of_isCoprime_of_right_degree_le _ _ n hp₀
    (natDegree_map_le.trans hq) hPQ hRed

/-- A degree-preserving coprime reduction rules out a common root after
any injective coefficient extension. -/
theorem no_common_root_of_coprime_reduction {R F K : Type*} [CommRing R] [Field F] [Field K]
    (red : R →+* F) (ι : R →+* K) (hι : Function.Injective ι)
    (p q : R[X]) (m n : ℕ) (hSize : 0 < m + n) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (hpm : (p.map red).natDegree = m) (_hqn : (q.map red).natDegree = n)
    (hp₀ : p.map red ≠ 0) (_hq₀ : q.map red ≠ 0) (hPQ : IsCoprime (p.map red) (q.map red))
    (x : K) (hP : p.eval₂ ι x = 0) (hQ : q.eval₂ ι x = 0) : False :=
  no_common_root_of_coprime_reduction_of_left_degree red ι hι p q m n hSize hp hq hpm hp₀ hPQ x hP hQ

end SaariVerification
