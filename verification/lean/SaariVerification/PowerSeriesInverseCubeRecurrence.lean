import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

private theorem signed_inverse_cube_differential_identity
    {K : Type*} [Field K] (u : K⟦X⟧ˣ) :
    let A := K⟦X⟧
    let s := (u : A) ^ 2
    let b := (↑u⁻¹ : A) ^ 3
    let d := PowerSeries.derivative K
    2 * s * d b + 3 * d s * b = 0 := by
  intro A s b d
  let v := (↑u⁻¹ : A)
  have hProd : (u : A) * v = 1 := Units.mul_inv u
  have he := congrArg d hProd
  change d ((u : A) * v) = d 1 at he
  rw [d.leibniz, d.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at he
  change 2 * (u : A) ^ 2 * d (v ^ 3) + 3 * d ((u : A) ^ 2) * v ^ 3 = 0
  rw [d.leibniz_pow, d.leibniz_pow]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination 6 * (u : A) * v ^ 2 * he

set_option maxHeartbeats 7200000 in
/-- The signed inverse cube at the next degree is determined by
the squared length and the earlier inverse-cube coefficients. -/
theorem powerSeries_signed_inverse_cube_next_coeff {K : Type*} [Field K] [CharZero K]
    (u : K⟦X⟧ˣ) (n : ℕ) :
    let A := K⟦X⟧
    let s := (u : A) ^ 2
    let b := (↑u⁻¹ : A) ^ 3
    coeff K (n + 1) b =
      -(∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) *
        coeff K (i + 1) s * coeff K (n - i) b) /
        (2 * ((n : K) + 1) * constantCoeff K s) := by
  intro A s b
  let d := PowerSeries.derivative K
  let C := coeff K n
  have h := congrArg C (signed_inverse_cube_differential_identity (K := K) u)
  change C (2 * s * d b + 3 * d s * b) = C 0 at h
  have hScalar (c : K) (v : A) : C ((PowerSeries.C K c) * v) = c * C v :=
    coeff_C_mul _ _ _
  have hL : C (s * d b) =
      constantCoeff K s * (coeff K (n + 1) b * ((n : K) + 1)) +
        ∑ i ∈ Finset.range (n + 1), coeff K (i + 1) s *
          (coeff K (n - i) b * ((n - i : ℕ) : K)) := by
    change coeff K n (s * d b) = _
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ (f := fun i => coeff K (i + 1) s * (coeff K (n - i) b * ((n - i : ℕ) : K)))]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero,
      coeff_zero_eq_constantCoeff_apply, d, coeff_derivative, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have he : n - (i + 1) + 1 = n - i := by have := Finset.mem_range.mp hi; omega
    have he' : ((n - (i + 1) : ℕ) : K) + 1 = ((n - i : ℕ) : K) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : K)) he
    rw [he, he']
  have hR : C (d s * b) =
      ∑ i ∈ Finset.range (n + 1), (coeff K (i + 1) s * ((i : K) + 1)) * coeff K (n - i) b := by
    change coeff K n (d s * b) = _
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [d, coeff_derivative, Nat.cast_add, Nat.cast_one]
  rw [map_add C] at h
  have hTwo : (2 : A) = PowerSeries.C K 2 := (map_ofNat (PowerSeries.C K) 2).symm
  have hThree : (3 : A) = PowerSeries.C K 3 := (map_ofNat (PowerSeries.C K) 3).symm
  rw [show 2 * s * d b = (2 : A) * (s * d b) by ring, show 3 * d s * b = (3 : A) * (d s * b) by ring,
    hTwo, hThree, hScalar, hScalar, hL, hR, map_zero] at h
  let L (i : ℕ) := coeff K (i + 1) s * (coeff K (n - i) b * ((n - i : ℕ) : K))
  let R (i : ℕ) := (coeff K (i + 1) s * ((i : K) + 1)) * coeff K (n - i) b
  have hSum :
      2 * (∑ i ∈ Finset.range (n + 1), L i) + 3 * (∑ i ∈ Finset.range (n + 1), R i) =
        ∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) *
          coeff K (i + 1) s * coeff K (n - i) b := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ n := by have := Finset.mem_range.mp hi; omega
    dsimp only [L, R]
    rw [Nat.cast_sub hle]
    ring
  have hS : constantCoeff K s ≠ 0 := by
    change constantCoeff K ((u : A) ^ 2) ≠ 0
    rw [map_pow]
    exact pow_ne_zero 2 (u.map (constantCoeff K).toMonoidHom).ne_zero
  have hN : (n : K) + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hN) hS)).2
  linear_combination h - hSum

end

end SaariVerification
