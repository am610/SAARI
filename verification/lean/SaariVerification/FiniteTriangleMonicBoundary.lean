import SaariVerification.FiniteTriangleConicSaturation
import Mathlib.Algebra.Polynomial.Degree.Domain

namespace SaariVerification

open Polynomial

/-- The monic factors shared by the two scale resultants, expressed
in terms of the inverse conic ratio and the scaled third coordinate. -/
noncomputable def finiteTriangleScaleBoundary {K : Type*} [Field K] (t z : K) : K[X] :=
  X ^ 24 * (X - 1) ^ 24 * (X - C t) ^ 16 *
    (X ^ 2 - C t) ^ 144 *
    (X ^ 2 - 2 * X + C t) ^ 136 *
    (X ^ 2 - C (2 * t) * X + C t) ^ 136 *
    (X ^ 4 - C (4 * z) * X ^ 3 + C (-2 * t + 4 * z * (1 + t)) * X ^ 2 -
      C (4 * z * t) * X + C (t ^ 2)) ^ 5

private theorem quadratic_boundary_degree {K : Type*} [Field K] (b c : K) :
    (X ^ 2 - C b * X + C c).natDegree = 2 := by
  have h : (C b * X).natDegree < (X ^ 2 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le b X).trans_lt (by simp)
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]

private theorem quartic_boundary_degree {K : Type*} [Field K] (a b c d : K) :
    (X ^ 4 - C a * X ^ 3 + C b * X ^ 2 - C c * X + C d).natDegree = 4 := by
  have h₁ : (C a * X ^ 3).natDegree < (X ^ 4 : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le a _).trans_lt (by simp)
  have h₂ : (X ^ 4 - C a * X ^ 3 : K[X]).natDegree = 4 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h₁, natDegree_X_pow]
  have h₃ : (X ^ 4 - C a * X ^ 3 + C b * X ^ 2).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt _, h₂]
    rw [h₂]
    exact (natDegree_C_mul_le b _).trans_lt (by simp)
  rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt _, h₃]
  rw [h₃]
  exact (natDegree_C_mul_le c _).trans_lt (by simp)

theorem finiteTriangleScaleBoundary_natDegree {K : Type*} [Field K] (t z : K) :
    (finiteTriangleScaleBoundary t z).natDegree = 916 := by
  have h₁ : (X - 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : K)
  have h₂ : (X ^ 2 - 2 * X + C t).natDegree = 2 := by
    simpa using quadratic_boundary_degree (2 : K) t
  have hX : (X ^ 24 : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hOne : ((X - 1 : K[X]) ^ 24) ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [h₁]; decide))
  have hT : (X - C t) ^ 16 ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_sub_C]; decide))
  have hD : (X ^ 2 - C t) ^ 144 ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_X_pow_sub_C]; decide))
  have hU : (X ^ 2 - 2 * X + C t) ^ 136 ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [h₂]; decide))
  have hV : (X ^ 2 - C (2 * t) * X + C t) ^ 136 ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [quadratic_boundary_degree]; decide))
  have hW : (X ^ 4 - C (4 * z) * X ^ 3 + C (-2 * t + 4 * z * (1 + t)) * X ^ 2 -
      C (4 * z * t) * X + C (t ^ 2)) ^ 5 ≠ 0 :=
    pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [quartic_boundary_degree]; decide))
  have hXO := mul_ne_zero hX hOne
  have hXOT := mul_ne_zero hXO hT
  have hXOTD := mul_ne_zero hXOT hD
  have hXOTDU := mul_ne_zero hXOTD hU
  have hXOTDUV := mul_ne_zero hXOTDU hV
  unfold finiteTriangleScaleBoundary
  rw [natDegree_mul hXOTDUV hW, natDegree_mul hXOTDU hV, natDegree_mul hXOTD hU,
    natDegree_mul hXOT hD, natDegree_mul hXO hT, natDegree_mul hX hOne]
  simp only [natDegree_pow, natDegree_X, h₁, h₂, natDegree_X_sub_C, natDegree_X_pow_sub_C,
    quadratic_boundary_degree, quartic_boundary_degree, Nat.zero_lt_succ]

theorem finiteTriangleScaleBoundary_eval_ne_zero {K : Type*} [Field K]
    (dX x c q h : K) (hdX : dX ≠ 0) (hc : c ≠ 0)
    (hBoundary : finiteTriangleConicBoundary dX x c q h ≠ 0) :
    (finiteTriangleScaleBoundary c⁻¹ (x / dX)).eval q ≠ 0 := by
  let t := c⁻¹
  let z := x / dX
  let W := q ^ 4 - 4 * z * q ^ 3 + (-2 * t + 4 * z * (1 + t)) * q ^ 2 - 4 * z * t * q + t ^ 2
  have hD : 1 - c * q ^ 2 = -c * (q ^ 2 - t) := by
    dsimp only [t]
    field_simp [hc]
    ring
  have hU : 2 * c * q - c * q ^ 2 - 1 = -c * (q ^ 2 - 2 * q + t) := by
    dsimp only [t]
    field_simp [hc]
    ring
  have hV : 1 + c * q ^ 2 - 2 * q = c * (q ^ 2 - 2 * t * q + t) := by
    dsimp only [t]
    field_simp [hc]
    ring
  have hC : c * q - 1 = c * (q - t) := by
    dsimp only [t]
    rw [mul_sub, mul_inv_cancel₀ hc]
  have hW : x * ((2 * c * q - c * q ^ 2 - 1) ^ 2 - (1 - c * q ^ 2) ^ 2) +
      dX * (1 - c * q ^ 2) ^ 2 = dX * c ^ 2 * W := by
    have hDifference : (2 * c * q - c * q ^ 2 - 1) ^ 2 - (1 - c * q ^ 2) ^ 2 =
        -4 * c * q * (q - 1) * (c * q - 1) := by ring
    have hx : dX * z = x := by
      dsimp only [z]
      rw [mul_comm, div_mul_cancel₀ _ hdX]
    rw [hDifference, hD, hC, ← hx]
    dsimp only [W]
    ring
  unfold finiteTriangleConicBoundary at hBoundary
  dsimp only at hBoundary
  rw [hW, hD, hU, hV, hC] at hBoundary
  simp only [finiteTriangleScaleBoundary, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    eval_C, eval_ofNat]
  have hD' : q ^ 2 - t ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hU' : q ^ 2 - 2 * q + t ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hV' : q ^ 2 - 2 * t * q + t ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hC' : q - t ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hq : q ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hq₁ : q - 1 ≠ 0 := by intro hz; simp [hz] at hBoundary
  have hW' : W ≠ 0 := by intro hz; simp [hz] at hBoundary
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ hq) (pow_ne_zero _ hq₁)) (pow_ne_zero _ hC'))
    (pow_ne_zero _ hD')) (pow_ne_zero _ hU')) (pow_ne_zero _ hV')) (pow_ne_zero _ hW')

end SaariVerification
