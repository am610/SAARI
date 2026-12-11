import SaariVerification.InfinityLaurentNewtonForce
import SaariVerification.MonomialTimeLaurent

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxHeartbeats 5000000 in
/-- A position term supplies the acceleration bound and its
boundary coefficient in a monomial physical-time parameter. -/
theorem LaurentTermAt.monomial_time_acceleration {k K : Type*}
    [Field k] [Field K] [Algebra k K]
    (N : ℤ) (a : K) {f : K⸨X⸩} {j : ℤ} {v : K} (h : LaurentTermAt f j v) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D (D f)) (j - 2 * N) (a ^ 2 * (j : K) * ((j : K) - (N : K)) * v) := by
  intro t D
  have hC (l : ℤ) : (D (D f)).coeff (l - 2 * N) =
      a ^ 2 * (l : K) * ((l : K) - (N : K)) * f.coeff l :=
    monomial_time_laurent_acceleration_coeff (k := k) N a f l
  refine ⟨(LaurentTermAt.of_coeffs ?_).lower, (hC j).trans (by rw [h.coeff])⟩
  intro l hl
  rw [← show (l + 2 * N) - 2 * N = l by omega, hC,
    (h.earlier (by omega : l + 2 * N < j)).coeff, mul_zero]

set_option maxHeartbeats 5600000 in
/-- A monomial time acceleration determines the position at its
first forced degree after subtracting the linear physical-time term. -/
theorem monomial_time_position_term_minus_resonance {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b : ℤ) (hN : N ≠ 0) (hb : b ≠ 0) (hbN : b ≠ N)
    (a : K) (ha : a ≠ 0) (p : K⸨X⸩) (v : K) (hp₀ : p.coeff 0 = 0) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D (D p)) (b - 2 * N) v →
    LaurentTermAt (p - HahnSeries.single N (p.coeff N)) b
      (v / (a ^ 2 * (b : K) * ((b : K) - (N : K)))) := by
  intro t D h
  let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
  have hA (j : ℤ) (hj₀ : j ≠ 0) (hjN : j ≠ N) : A j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hj₀))
      (sub_ne_zero.mpr (Int.cast_injective.ne hjN))
  have hCoeff (j : ℤ) : (D (D p)).coeff (j - 2 * N) = A j * p.coeff j :=
    monomial_time_laurent_acceleration_coeff (k := k) N a p j
  have hLower (j : ℤ) (hj : j < b) : (p - HahnSeries.single N (p.coeff N)).coeff j = 0 := by
    rw [HahnSeries.coeff_sub]
    by_cases hjN : j = N
    · rw [hjN, HahnSeries.coeff_single_same, sub_self]
    rw [HahnSeries.coeff_single_of_ne hjN, sub_zero]
    by_cases hj₀ : j = 0
    · rwa [hj₀]
    have he := hCoeff j
    rw [(h.earlier (by omega : j - 2 * N < b - 2 * N)).coeff] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (hA j hj₀ hjN)
  refine ⟨(LaurentTermAt.of_coeffs hLower).lower, ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hbN, sub_zero]
  change p.coeff b = v / A b
  apply (eq_div_iff (hA b hb hbN)).2
  rw [mul_comm]
  exact (hCoeff b).symm.trans h.coeff

set_option maxHeartbeats 5000000 in
/-- Below the linear time degree, a bounded acceleration determines
the first possible correction to the constant position. -/
theorem monomial_time_position_term_minus_constant {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b : ℤ) (hb : 0 < b) (hbN : b < N)
    (a : K) (ha : a ≠ 0) (p : K⸨X⸩) (v : K)
    (hp : LaurentTermAt p 0 (p.coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D (D p)) (b - 2 * N) v →
    LaurentTermAt (p - HahnSeries.single 0 (p.coeff 0)) b (p.coeff b) := by
  intro t D h
  have hLower (j : ℤ) (hj : j < b) : (p - HahnSeries.single 0 (p.coeff 0)).coeff j = 0 := by
    rw [HahnSeries.coeff_sub]
    by_cases hj₀ : j = 0
    · rw [hj₀, HahnSeries.coeff_single_same, sub_self]
    rw [HahnSeries.coeff_single_of_ne hj₀, sub_zero]
    by_cases hjNeg : j < 0
    · exact (hp.earlier hjNeg).coeff
    have hCoeff : (D (D p)).coeff (j - 2 * N) =
        a ^ 2 * (j : K) * ((j : K) - (N : K)) * p.coeff j :=
      monomial_time_laurent_acceleration_coeff (k := k) N a p j
    rw [(h.earlier (by omega : j - 2 * N < b - 2 * N)).coeff] at hCoeff
    exact (mul_eq_zero.mp hCoeff.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr hj₀))
        (sub_ne_zero.mpr (Int.cast_injective.ne (by omega))))
  refine ⟨(LaurentTermAt.of_coeffs hLower).lower, ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hb.ne', sub_zero]

end

end SaariVerification
