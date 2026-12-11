import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

namespace SaariVerification

open Polynomial

private theorem derivative_degree_and_leading_coeff {F : Type*} [Field F] [CharZero F]
    (p : F[X]) (n : ℕ) (h : p.natDegree = n + 1) :
    p.derivative.natDegree = n ∧ p.derivative.leadingCoeff = ((n + 1 : ℕ) : F) * p.leadingCoeff := by
  have hp : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at h
    omega
  have hc : p.derivative.coeff n = ((n + 1 : ℕ) : F) * p.leadingCoeff := by
    rw [coeff_derivative, ← h, coeff_natDegree, mul_comm]
    rw [h]
    push_cast
    rfl
  have hn : p.derivative.coeff n ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (leadingCoeff_ne_zero.mpr hp)
  have hd : p.derivative.natDegree = n := by
    apply le_antisymm ((natDegree_derivative_le p).trans (by omega)) (le_natDegree_of_ne_zero hn)
  refine ⟨hd, ?_⟩
  rw [← coeff_natDegree, hd, hc]

private theorem quadratic_signed_cube_derivative_degree {F : Type*} [Field F] [CharZero F]
    (B : F[X]) (hB : B.natDegree = 2) :
    (B * (C (-3 / 8 : F) * B.derivative ^ 3 +
        C (9 / 4 : F) * B * B.derivative * B.derivative.derivative)).natDegree = 5 := by
  have hB₀ : B ≠ 0 := by intro he; simp [he] at hB
  let a := B.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hB₀
  obtain ⟨hD, hDL⟩ := derivative_degree_and_leading_coeff B 1 (by simpa using hB)
  obtain ⟨hDD, hDDL⟩ := derivative_degree_and_leading_coeff B.derivative 0 (by simpa using hD)
  have hD₀ : B.derivative ≠ 0 := by intro he; simp [he] at hD
  have hDD₀ : B.derivative.derivative ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [hDDL, hDL]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ha)
  let P := C (-3 / 8 : F) * B.derivative ^ 3
  let Q := C (9 / 4 : F) * B * B.derivative * B.derivative.derivative
  have hP : P.natDegree = 3 := by
    dsimp only [P]
    rw [natDegree_C_mul (by norm_num), natDegree_pow, hD]
  have hQ : Q.natDegree = 3 := by
    dsimp only [Q]
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by norm_num)) hB₀) hD₀) hDD₀,
      natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num)) hB₀) hD₀, natDegree_C_mul (by norm_num), hB, hD, hDD]
  have hPC : P.coeff 3 = (-3 / 8 : F) * (2 * a) ^ 3 := by
    have he : P.coeff 3 = P.leadingCoeff := by rw [← hP, coeff_natDegree]
    rw [he]
    dsimp only [P]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hDL]
    norm_num [a]
  have hQC : Q.coeff 3 = (9 / 4 : F) * a * (2 * a) * (2 * a) := by
    rw [← hQ, coeff_natDegree]
    dsimp only [Q]
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hDDL, hDL]
    norm_num [a]
  have hCoeff : (P + Q).coeff 3 = 6 * a ^ 3 := by
    rw [coeff_add, hPC, hQC]
    ring
  have hCoeff₀ : (P + Q).coeff 3 ≠ 0 := by
    rw [hCoeff]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have hInner : (P + Q).natDegree = 3 :=
    le_antisymm (natDegree_add_le_of_degree_le hP.le hQ.le) (le_natDegree_of_ne_zero hCoeff₀)
  have hInner₀ : P + Q ≠ 0 := by
    intro he
    rw [he, coeff_zero] at hCoeff₀
    exact hCoeff₀ rfl
  change (B * (P + Q)).natDegree = 5
  rw [natDegree_mul hB₀ hInner₀, hB, hInner]

set_option maxHeartbeats 7500000 in
/-- The tangent adjacent force identity forces the common squared
leading length to be affine and the product of the large components
to have degree at most one. -/
theorem infinity_adjacent_force_polynomial_degrees {F : Type*} [Field F] [CharZero F]
    (B T : F[X]) (U ε : F) (hU : U ≠ 0) (hB₀ : 0 < B.natDegree)
    (hB : B.natDegree ≤ 2) (hT : T.natDegree ≤ 2)
    (h : C (-2 * U) * B * (C (-3 / 8 : F) * B.derivative ^ 3 +
        C (9 / 4 : F) * B * B.derivative * B.derivative.derivative) =
      C ε * (C 4 * T.derivative * B - C 3 * T * B.derivative)) :
    B.natDegree = 1 ∧ ε ≠ 0 ∧ T.natDegree ≤ 1 := by
  classical
  have hScalar : (-2 : F) * U ≠ 0 := mul_ne_zero (by norm_num) hU
  have hB₁ : B.natDegree = 1 := by
    by_contra hNe
    have hTwo : B.natDegree = 2 := by omega
    have hLeft : (C (-2 * U) * B * (C (-3 / 8 : F) * B.derivative ^ 3 +
        C (9 / 4 : F) * B * B.derivative * B.derivative.derivative)).natDegree = 5 := by
      rw [mul_assoc, natDegree_C_mul hScalar, quadratic_signed_cube_derivative_degree B hTwo]
    have hRight : (C ε * (C 4 * T.derivative * B - C 3 * T * B.derivative)).natDegree ≤ 3 := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · refine (natDegree_mul_le.trans ?_)
        have hd := (natDegree_C_mul_le (4 : F) T.derivative).trans (natDegree_derivative_le T)
        omega
      · refine (natDegree_mul_le.trans ?_)
        have hd := natDegree_C_mul_le (3 : F) T
        have hDB := natDegree_derivative_le B
        omega
    rw [← h, hLeft] at hRight
    omega
  obtain ⟨hDB, hDBL⟩ := derivative_degree_and_leading_coeff B 0 (by simpa using hB₁)
  have hBne : B ≠ 0 := by intro he; simp [he] at hB₁
  have hDne : B.derivative ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [hDBL]
    exact mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr hBne)
  have hDDB : B.derivative.derivative = 0 := by
    rw [eq_C_of_natDegree_eq_zero hDB, derivative_C]
  rw [hDDB, mul_zero, add_zero] at h
  have hL : (C (-2 * U) * B * (C (-3 / 8 : F) * B.derivative ^ 3)).natDegree = 1 := by
    rw [mul_assoc, natDegree_C_mul hScalar,
      natDegree_mul hBne (mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ hDne)),
      natDegree_C_mul (by norm_num), natDegree_pow, hB₁, hDB]
  have hε : ε ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul] at h
    rw [h, natDegree_zero] at hL
    omega
  refine ⟨hB₁, hε, ?_⟩
  by_contra! hToo
  have hT₂ : T.natDegree = 2 := by omega
  obtain ⟨hDT, hDTL⟩ := derivative_degree_and_leading_coeff T 1 (by simpa using hT₂)
  have hTne : T ≠ 0 := by intro he; simp [he] at hT₂
  have hDTne : T.derivative ≠ 0 := by intro he; simp [he] at hDT
  let P := C (4 : F) * T.derivative * B
  let Q := C (3 : F) * T * B.derivative
  have hP : P.natDegree = 2 := by
    dsimp only [P]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num)) hDTne) hBne,
      natDegree_C_mul (by norm_num), hDT, hB₁]
  have hQ : Q.natDegree = 2 := by
    dsimp only [Q]
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (by norm_num)) hTne) hDne,
      natDegree_C_mul (by norm_num), hT₂, hDB]
  have hCoeff : (P - Q).coeff 2 = 5 * T.leadingCoeff * B.leadingCoeff := by
    have hPC : P.coeff 2 = P.leadingCoeff := by rw [← hP, coeff_natDegree]
    have hQC : Q.coeff 2 = Q.leadingCoeff := by rw [← hQ, coeff_natDegree]
    rw [coeff_sub, hPC, hQC]
    dsimp only [P, Q]
    simp only [leadingCoeff_mul, leadingCoeff_C, hDTL, hDBL]
    push_cast
    ring
  have hCoeff₀ : (P - Q).coeff 2 ≠ 0 := by
    rw [hCoeff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (leadingCoeff_ne_zero.mpr hTne))
      (leadingCoeff_ne_zero.mpr hBne)
  have hR : (C ε * (P - Q)).natDegree ≥ 2 := by
    rw [natDegree_C_mul hε]
    exact le_natDegree_of_ne_zero hCoeff₀
  change _ = C ε * (P - Q) at h
  rw [← h, hL] at hR
  omega

end SaariVerification
