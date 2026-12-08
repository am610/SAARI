import SaariVerification.PolynomialSylvesterDeterminant
import SaariVerification.MatrixDeterminantRowCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.GroupTheory.Perm.Fin

namespace SaariVerification

open Polynomial
open scoped BigOperators Matrix

private theorem sum_sylvester_right_rows {A : Type*} [AddCommMonoid A] (m n : ℕ) (f : ℕ → A) :
    (∑ i ∈ (Finset.univ : Finset (Fin (m + n))).filter (fun i => n ≤ i.val), f (i.val - n)) =
      ∑ i : Fin m, f i.val := by
  let e : Fin (n + m) ≃ Fin (m + n) := finCongr (Nat.add_comm n m)
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp e (fun i : Fin (m + n) => if n ≤ i.val then f (i.val - n) else 0),
    Fin.sum_univ_add]
  have hl (i : Fin n) : i.val < n := i.isLt
  have he (i : Fin m) : (e (Fin.natAdd n i)).val = n + i.val := rfl
  simp only [Function.comp_apply, he, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  have hz : (∑ i : Fin n, if n ≤ (e (Fin.castAdd m i)).val then f ((e (Fin.castAdd m i)).val - n) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (not_le_of_gt (hl i))
  rw [hz, zero_add]

private theorem polynomial_mul_as_sum_of_shifted_rows {R : Type*} [CommRing R] (p q : R[X])
    (m : ℕ) (hp : p.natDegree < m) :
    p * q = ∑ k : Fin m, C (p.coeff k.val) * (X ^ k.val * q) := by
  have hr : (∑ k : Fin m, C (p.coeff k.val) * X ^ k.val) = p :=
    (Fin.sum_univ_eq_sum_range (fun k => C (p.coeff k) * X ^ k) m).trans
      ((eval₂_eq_sum_range' (C : R →+* R[X]) hp X).symm.trans eval₂_C_X)
  simp only [← mul_assoc, ← Finset.sum_mul, hr]

set_option maxHeartbeats 9000000 in
/-- Replacing the left polynomial by a remainder leaves the
Sylvester determinant unchanged at the original nominal degrees. -/
theorem polynomialSylvester_det_sub_multiple {R : Type*} [CommRing R] (p q s : R[X]) (m n : ℕ)
    (hs : s.natDegree + n ≤ m) :
    (polynomialSylvesterMatrix (p - s * q) q m n).det =
      (polynomialSylvesterMatrix p q m n).det := by
  classical
  let A := polynomialSylvesterMatrix p q m n
  let pivots := (Finset.univ : Finset (Fin (m + n))).filter (fun i => n ≤ i.val)
  let c (i k : Fin (m + n)) : R :=
    if i.val < n then -((X ^ i.val * s).coeff (k.val - n)) else 0
  have hc : ∀ i ∈ pivots, ∀ k ∈ pivots, c i k = 0 := by
    intro i hi k _
    exact if_neg (Nat.not_lt.mpr ((Finset.mem_filter.mp hi).2))
  suffices hRows : polynomialSylvesterMatrix (p - s * q) q m n =
      Matrix.of fun i j => A i j + ∑ k ∈ pivots, c i k * A k j by
    rw [hRows, determinant_eq_of_add_pivot_rows A pivots c hc]
  ext i j
  change (if i.val < n then (X ^ i.val * (p - s * q)).coeff j
    else (X ^ (i.val - n) * q).coeff j) = A i j + ∑ k ∈ pivots, c i k * A k j
  by_cases hi : i.val < n
  · have hA : A i j = (X ^ i.val * p).coeff j := if_pos hi
    rw [if_pos hi, hA, mul_sub, coeff_sub, sub_eq_add_neg, ← mul_assoc]
    congr 1
    have hShift : (X ^ i.val * s).natDegree < m := by
      exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_X_pow_le _) _)) (by omega)
    have hCoeff := congrArg (fun p : R[X] => p.coeff j)
      (polynomial_mul_as_sum_of_shifted_rows (X ^ i.val * s) q m hShift)
    dsimp only at hCoeff
    rw [finset_sum_coeff] at hCoeff
    simp only [coeff_C_mul] at hCoeff
    rw [hCoeff, ← Finset.sum_neg_distrib]
    have he : (∑ k ∈ pivots, c i k * A k j) =
        ∑ k ∈ pivots, -((X ^ i.val * s).coeff (k.val - n) * (X ^ (k.val - n) * q).coeff j) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : ¬ k.val < n := Nat.not_lt.mpr ((Finset.mem_filter.mp hk).2)
      have hA' : A k j = (X ^ (k.val - n) * q).coeff j := if_neg hkn
      simp only [c, if_pos hi, hA', neg_mul]
    rw [he]
    exact (sum_sylvester_right_rows m n
      (fun k => -((X ^ i.val * s).coeff k * (X ^ k * q).coeff j))).symm
  · have hA : A i j = (X ^ (i.val - n) * q).coeff j := if_neg hi
    rw [if_neg hi, hA, Finset.sum_eq_zero, add_zero]
    intro k _
    simp only [c, if_neg hi, zero_mul]

/-- Shortening the nominal left degree factors off the leading
coefficient of the right polynomial once per unused degree. -/
theorem polynomialSylvester_det_shorten_left {R : Type*} [CommRing R] (p q : R[X]) (k l n : ℕ)
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ n) :
    (polynomialSylvesterMatrix p q (k + l) n).det =
      (polynomialSylvesterMatrix p q k n).det * q.coeff n ^ l := by
  let e : Fin (k + n) ⊕ Fin l ≃ Fin (k + l + n) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let M := polynomialSylvesterMatrix p q (k + l) n
  let C := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let D := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have h₁ (i : Fin (k + n)) : (e (Sum.inl i)).val = i.val := rfl
  have h₂ (i : Fin l) : (e (Sum.inr i)).val = k + n + i.val := rfl
  have hBlock : M.submatrix e e =
      Matrix.fromBlocks (polynomialSylvesterMatrix p q k n) 0 C D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M,
        polynomialSylvesterMatrix, Matrix.of_apply, h₁, h₂]
      split_ifs with hi
      · apply coeff_eq_zero_of_natDegree_lt
        have he := natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (R := R) i.val) hp)
        have hh := i.isLt
        exact he.trans_lt (by omega)
      · apply coeff_eq_zero_of_natDegree_lt
        have he := natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (R := R) (i.val - n)) hq)
        have hh := i.isLt
        exact he.trans_lt (by omega)
    · rfl
    · rfl
  have hD (i j : Fin l) :
      D i j = (X ^ (k + i.val) * q).coeff (k + n + j.val) := by
    change M (e (Sum.inr i)) (e (Sum.inr j)) = _
    simp only [M, polynomialSylvesterMatrix, Matrix.of_apply, h₂, if_neg (by omega : ¬k + n + i.val < n),
      show k + n + i.val - n = k + i.val by omega]
  have hTri : D.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    rw [hD]
    apply coeff_eq_zero_of_natDegree_lt
    have he := natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le (R := R) (k + i.val)) hq)
    exact he.trans_lt (by omega)
  have hDiag (i : Fin l) : D i i = q.coeff n := by
    rw [hD, coeff_X_pow_mul', if_pos (by omega)]
    congr 1
    omega
  have hDDet : D.det = q.coeff n ^ l := by
    rw [Matrix.det_of_lowerTriangular _ hTri]
    simp only [hDiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he := congrArg Matrix.det hBlock
  rwa [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, hDDet] at he

private theorem finRotate_pow_apply {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (finRotate n ^ k) i = i + (k : Fin n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_succ_apply, Nat.cast_succ, add_assoc]

/-- Exchanging the two inputs amounts to a rotation of the rows. -/
theorem polynomialSylvester_det_swap {R : Type*} [CommRing R] (p q : R[X]) (m n : ℕ)
    (h : 0 < m + n) :
    (polynomialSylvesterMatrix q p n m).det =
      (-1 : R) ^ ((m + n - 1) * n) * (polynomialSylvesterMatrix p q m n).det := by
  letI : NeZero (m + n) := ⟨Nat.ne_of_gt h⟩
  let e : Fin (m + n) ≃ Fin (n + m) := finCongr (Nat.add_comm m n)
  let π := finRotate (m + n) ^ n
  let M := polynomialSylvesterMatrix p q m n
  have hRot (i : Fin (m + n)) : (π i).val = (i.val + n) % (m + n) := by
    change ((finRotate (m + n) ^ n) i).val = _
    rw [finRotate_pow_apply, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  have hMat : (polynomialSylvesterMatrix q p n m).submatrix e e = M.submatrix π id := by
    ext i j
    change (if i.val < m then (X ^ i.val * q).coeff j.val
      else (X ^ (i.val - m) * p).coeff j.val) = M (π i) j
    change _ = if (π i).val < n then (X ^ (π i).val * p).coeff j.val
      else (X ^ ((π i).val - n) * q).coeff j.val
    have hi := i.isLt
    rw [hRot]
    by_cases hSmall : i.val < m
    · rw [if_pos hSmall, Nat.mod_eq_of_lt (by omega), if_neg (by omega),
        show i.val + n - n = i.val by omega]
    · rw [if_neg hSmall, Nat.mod_eq_sub_mod (by omega),
        show i.val + n - (m + n) = i.val - m by omega,
        Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hSign : Equiv.Perm.sign (finRotate (m + n)) = (-1) ^ (m + n - 1) := by
    generalize he : m + n = N at h ⊢
    cases N with
    | zero => omega
    | succ N => simpa only [Nat.add_sub_cancel] using sign_finRotate N
  have he := congrArg Matrix.det hMat
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute] at he
  simpa [π, hSign, pow_mul] using he

/-- A scalar on the left polynomial scales the first block of rows. -/
theorem polynomialSylvester_det_scale_left {R : Type*} [CommRing R]
    (p q : R[X]) (a : R) (m n : ℕ) :
    (polynomialSylvesterMatrix (C a * p) q m n).det =
      a ^ n * (polynomialSylvesterMatrix p q m n).det := by
  let w (i : Fin (m + n)) : R := if i.val < n then a else 1
  let M := polynomialSylvesterMatrix p q m n
  have hMat : polynomialSylvesterMatrix (C a * p) q m n = Matrix.diagonal w * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (if i.val < n then (X ^ i.val * (C a * p)).coeff j.val
      else (X ^ (i.val - n) * q).coeff j.val) = w i * M i j
    change _ = (if i.val < n then a else 1) *
      (if i.val < n then (X ^ i.val * p).coeff j.val else (X ^ (i.val - n) * q).coeff j.val)
    split_ifs
    · rw [← mul_assoc, mul_comm (X ^ i.val) (C a), mul_assoc, coeff_C_mul]
    · rw [one_mul]
  rw [hMat, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  let e : Fin (n + m) ≃ Fin (m + n) := finCongr (Nat.add_comm n m)
  rw [← Equiv.prod_comp e w, Fin.prod_univ_add]
  have h₁ (i : Fin n) : w (e (Fin.castAdd m i)) = a := if_pos i.isLt
  have h₂ (i : Fin m) : w (e (Fin.natAdd n i)) = 1 := if_neg (by
    change ¬ n + i.val < n
    omega)
  simp only [Function.comp_apply, h₁, h₂, Finset.prod_const, Finset.prod_const_one,
    Finset.card_univ, Fintype.card_fin, one_pow, mul_one]

/-- A certified pseudo-remainder reduces the Sylvester calculation
while retaining the factors from scaling and shortening. -/
theorem polynomialSylvester_det_pseudo_remainder {R : Type*} [CommRing R]
    (p q r s : R[X]) (a : R) (k l n : ℕ)
    (hs : s.natDegree + n ≤ k + l) (hr : r.natDegree ≤ k) (hq : q.natDegree ≤ n)
    (he : r = C a * p - s * q) :
    a ^ n * (polynomialSylvesterMatrix p q (k + l) n).det =
      (polynomialSylvesterMatrix r q k n).det * q.coeff n ^ l := by
  rw [← polynomialSylvester_det_scale_left p q a, ← polynomialSylvester_det_sub_multiple _ q s _ _ hs,
    ← he, polynomialSylvester_det_shorten_left r q k l n hr hq]

/-- A constant right input gives a triangular Sylvester matrix. -/
theorem polynomialSylvester_det_constant_right {R : Type*} [CommRing R]
    (p q : R[X]) (m : ℕ) (hq : q.natDegree = 0) :
    (polynomialSylvesterMatrix p q m 0).det = q.coeff 0 ^ m := by
  have he : polynomialSylvesterMatrix p q m 0 = polynomialSylvesterMatrix 0 q m 0 := by
    ext i j
    simp [polynomialSylvesterMatrix]
  rw [he]
  have hZero : (polynomialSylvesterMatrix (0 : R[X]) q 0 0).det = 1 := Matrix.det_fin_zero
  have hNom := congrArg (fun k => (polynomialSylvesterMatrix (0 : R[X]) q k 0).det) (Nat.zero_add m)
  have hShort := polynomialSylvester_det_shorten_left (0 : R[X]) q 0 m 0 (by simp) hq.le
  rw [hZero, one_mul] at hShort
  exact hNom.symm.trans hShort

/-- A pseudo-remainder identity determines the scaled determinant and
its powers of the content and leading coefficient. -/
theorem polynomialSylvester_det_scaled_step {R : Type*} [CommRing R]
    (p q r s : R[X]) (a c : R) (m k n : ℕ)
    (hkm : k ≤ m) (hSize : 0 < n + k)
    (hs : s.natDegree + n ≤ m) (hr : r.natDegree ≤ k) (hq : q.natDegree ≤ n)
    (hRelation : C a * p = s * q + C c * r) :
    a ^ n * (polynomialSylvesterMatrix p q m n).det =
      c ^ n * ((-1 : R) ^ ((n + k - 1) * k) * (polynomialSylvesterMatrix q r n k).det) *
        q.coeff n ^ (m - k) := by
  have hNom : k + (m - k) = m := Nat.add_sub_of_le hkm
  have hRem : C c * r = C a * p - s * q := by rw [hRelation, add_sub_cancel_left]
  have h := polynomialSylvester_det_pseudo_remainder p q (C c * r) s a k (m - k) n
    (hNom.symm ▸ hs) ((natDegree_C_mul_le _ _).trans hr) hq hRem
  rwa [hNom, polynomialSylvester_det_scale_left, polynomialSylvester_det_swap q r n k hSize] at h

/-- Assemble a pseudo-remainder step from its polynomial relation
and a separately checked identity among the determinant factors. -/
theorem polynomialSylvester_det_of_pseudo_remainder_step {R : Type*} [CommRing R] [IsDomain R]
    (p q r s : R[X]) (a c next expected : R) (m k n : ℕ)
    (hkm : k ≤ m) (hSize : 0 < n + k)
    (hs : s.natDegree + n ≤ m) (hr : r.natDegree ≤ k) (hq : q.natDegree ≤ n)
    (ha : a ≠ 0) (hRelation : C a * p = s * q + C c * r)
    (hTail : (polynomialSylvesterMatrix q r n k).det = next)
    (hScalar : a ^ n * expected =
      c ^ n * ((-1 : R) ^ ((n + k - 1) * k) * next) * q.coeff n ^ (m - k)) :
    (polynomialSylvesterMatrix p q m n).det = expected := by
  have h := polynomialSylvester_det_scaled_step p q r s a c m k n hkm hSize hs hr hq hRelation
  rw [hTail] at h
  exact mul_left_cancel₀ (pow_ne_zero _ ha) (h.trans hScalar.symm)

/-- Multiply the scaling identities along a finite determinant chain. -/
theorem determinant_chain_product {R : Type*} [CommMonoid R]
    (A B D : ℕ → R) (n : ℕ) (h : ∀ i < n, A i * D i = B i * D (i + 1)) :
    (∏ i ∈ Finset.range n, A i) * D 0 = (∏ i ∈ Finset.range n, B i) * D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hPrev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      _ = A n * ((∏ i ∈ Finset.range n, A i) * D 0) := by ac_rfl
      _ = (∏ i ∈ Finset.range n, B i) * (A n * D n) := by rw [hPrev]; ac_rfl
      _ = (∏ i ∈ Finset.range n, B i) * (B n * D (n + 1)) := by rw [h n (Nat.lt_succ_self n)]
      _ = _ := by ac_rfl

/-- A factored identity for the entire chain suffices to identify its
initial determinant. -/
theorem determinant_eq_of_chain_product {R : Type*} [CommRing R] [IsDomain R]
    (A B D : ℕ → R) (n : ℕ) (w : R) (h : ∀ i < n, A i * D i = B i * D (i + 1))
    (hA : ∀ i < n, A i ≠ 0)
    (hw : (∏ i ∈ Finset.range n, A i) * w = (∏ i ∈ Finset.range n, B i) * D n) : D 0 = w := by
  apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i hi => hA i (Finset.mem_range.mp hi)))
  exact (determinant_chain_product A B D n h).trans hw.symm

end SaariVerification
