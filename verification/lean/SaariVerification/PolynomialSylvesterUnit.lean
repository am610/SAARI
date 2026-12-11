import SaariVerification.PolynomialSylvesterCoprime
import Mathlib.RingTheory.AdjoinRoot

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

private theorem sylvester_rows_partition {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (f : Fin (m + n) → A) :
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

private theorem sylvester_bounded_combination {R : Type*} [CommRing R] [Nontrivial R]
    (p q : R[X]) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hp : p.natDegree = m) (hq : q.natDegree ≤ n) (hl : IsUnit p.leadingCoeff)
    (hPQ : IsCoprime p q) {k : ℕ} (hk : k < m + n) :
    ∃ a b : R[X], a.natDegree < n ∧ b.natDegree < m ∧ a * p + b * q = X ^ k := by
  obtain ⟨inv, hInv⟩ := isUnit_iff_exists_inv.mp hl
  let p₀ := C inv * p
  have hLeft : inv * p.leadingCoeff = 1 := by rw [mul_comm, hInv]
  have hMonic : p₀.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one hLeft
  have hDegP : p₀.natDegree = m := (natDegree_C_mul_eq_of_mul_eq_one (p := p) hInv).trans hp
  obtain ⟨A, B, hAB⟩ := hPQ
  let A' := A * C p.leadingCoeff
  have hAB' : A' * p₀ + B * q = 1 := by
    have hC : (C p.leadingCoeff : R[X]) * C inv = 1 := by rw [← C_mul, hInv, C_1]
    calc
      _ = A * (C p.leadingCoeff * C inv) * p + B * q := by unfold A' p₀; ring
      _ = _ := by rw [hC, mul_one, hAB]
  let b := (X ^ k * B) %ₘ p₀
  let a₀ := X ^ k * A' + ((X ^ k * B) /ₘ p₀) * q
  have hB : b.natDegree < m := by
    rw [← hDegP]
    exact natDegree_modByMonic_lt _ hMonic (by
      intro he
      rw [he, natDegree_one] at hDegP
      omega)
  have hSum : a₀ * p₀ + b * q = X ^ k := by
    have hr := modByMonic_add_div (X ^ k * B) hMonic
    change b + p₀ * ((X ^ k * B) /ₘ p₀) = X ^ k * B at hr
    calc
      _ = X ^ k * (A' * p₀) + (b + p₀ * ((X ^ k * B) /ₘ p₀)) * q := by unfold a₀; ring
      _ = _ := by rw [hr, mul_assoc (X ^ k) B q, ← mul_add, hAB', mul_one]
  have hA : a₀.natDegree < n := by
    by_cases ha : a₀ = 0
    · simpa [ha] using hn
    have hDiff : p₀ * a₀ = X ^ k - b * q := by
      rw [mul_comm p₀ a₀, eq_sub_iff_add_eq]
      exact hSum
    have hDeg : (X ^ k - b * q).natDegree < m + n := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨(natDegree_X_pow_le _).trans_lt hk, ?_⟩)
      exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le hB hq)
    rw [← hDiff, hMonic.natDegree_mul' ha, hDegP] at hDeg
    omega
  refine ⟨C inv * a₀, b, (natDegree_C_mul_le _ _).trans_lt hA, hB, ?_⟩
  calc
    _ = a₀ * p₀ + b * q := by unfold p₀; ring
    _ = _ := hSum

/-- A Bézout identity and a unit leading coefficient make the
Sylvester determinant a unit over a general commutative ring. -/
theorem polynomialSylvester_det_isUnit_of_isCoprime {R : Type*} [CommRing R] [Nontrivial R]
    (p q : R[X]) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hp : p.natDegree = m) (hq : q.natDegree ≤ n) (hl : IsUnit p.leadingCoeff)
    (hPQ : IsCoprime p q) :
    IsUnit (polynomialSylvesterMatrix p q m n).det := by
  classical
  let M := polynomialSylvesterMatrix p q m n
  let row (i : Fin (m + n)) := if (i : ℕ) < n then X ^ (i : ℕ) * p else X ^ ((i : ℕ) - n) * q
  let first (i : Fin n) : Fin (m + n) := ⟨i, by have h := i.isLt; omega⟩
  let last (i : Fin m) : Fin (m + n) := ⟨n + i, by have h := i.isLt; omega⟩
  have hFirst (i : Fin n) : row (first i) = X ^ (i : ℕ) * p := by
    change (if (i : ℕ) < n then _ else _) = _
    rw [if_pos i.isLt]
  have hLast (i : Fin m) : row (last i) = X ^ (i : ℕ) * q := by
    change (if n + (i : ℕ) < n then _ else X ^ (n + (i : ℕ) - n) * q) = _
    rw [if_neg (by omega : ¬n + (i : ℕ) < n), Nat.add_sub_cancel_left]
  have hImage (k : Fin (m + n)) : ∃ c : Fin (m + n) → R, ∀ j,
      (∑ i, c i * M i j) = if k = j then 1 else 0 := by
    obtain ⟨a, b, ha, hb, hab⟩ := sylvester_bounded_combination p q m n hm hn hp hq hl hPQ k.isLt
    let c (i : Fin (m + n)) := if (i : ℕ) < n then a.coeff i else b.coeff ((i : ℕ) - n)
    refine ⟨c, fun j => ?_⟩
    have hRow : (∑ i, C (c i) * row i) = X ^ (k : ℕ) := by
      rw [sylvester_rows_partition (fun i => C (c i) * row i)]
      change (∑ i : Fin n, C (c (first i)) * row (first i)) +
        (∑ i : Fin m, C (c (last i)) * row (last i)) = _
      have hA : (∑ i : Fin n, C (c (first i)) * X ^ (i : ℕ)) = a := by
        calc
          _ = ∑ i : Fin n, monomial (i : ℕ) (a.coeff i) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [c, first, if_pos i.isLt, C_mul_X_pow_eq_monomial]
          _ = _ := (Fin.sum_univ_eq_sum_range (fun i => monomial i (a.coeff i)) n).trans (a.as_sum_range' n ha).symm
      have hB : (∑ i : Fin m, C (c (last i)) * X ^ (i : ℕ)) = b := by
        calc
          _ = ∑ i : Fin m, monomial (i : ℕ) (b.coeff i) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [c, last, if_neg (by omega : ¬ n + (i : ℕ) < n), Nat.add_sub_cancel_left,
              C_mul_X_pow_eq_monomial]
          _ = _ := (Fin.sum_univ_eq_sum_range (fun i => monomial i (b.coeff i)) m).trans (b.as_sum_range' m hb).symm
      simp only [hFirst, hLast, ← mul_assoc, ← Finset.sum_mul, hA, hB, hab]
    have h := congrArg (fun z : R[X] => z.coeff j) hRow
    change (∑ i, C (c i) * row i).coeff j = (X ^ (k : ℕ)).coeff (j : ℕ) at h
    rw [finset_sum_coeff, coeff_X_pow] at h
    calc
      _ = ∑ i, c i * (row i).coeff j := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [M, polynomialSylvesterMatrix, Matrix.of_apply, row]
        split_ifs <;> rfl
      _ = _ := by simpa only [coeff_C_mul, Fin.ext_iff, eq_comm] using h
  choose M' hM' using hImage
  let N : Matrix (Fin (m + n)) (Fin (m + n)) R := M'
  have hUnit : N * M = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hM' i j
  have hDet := congrArg Matrix.det hUnit
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hDet
  exact isUnit_iff_exists_inv.mpr ⟨N.det, hDet⟩

/-- A polynomial represents a unit modulo the defining polynomial
exactly when it is coprime to that polynomial. -/
theorem isCoprime_of_adjoinRoot_isUnit {R : Type*} [CommRing R] (p q : R[X])
    (h : IsUnit (AdjoinRoot.mk p q)) : IsCoprime p q := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective v
  have h0 : AdjoinRoot.mk p (q * w - 1) = 0 := by rw [map_sub, map_mul, hv, map_one, sub_self]
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.mp h0
  refine ⟨-c, w, ?_⟩
  linear_combination hc

end SaariVerification
