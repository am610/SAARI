import SaariVerification.MonomialTimeResonantTerm

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

/-- A position term gives the velocity bound and its boundary coefficient. -/
theorem LaurentTermAt.monomial_time_velocity {k K : Type*} [Field k] [Field K] [Algebra k K]
    (N : ℤ) (a : K) {f : K⸨X⸩} {j : ℤ} {v : K} (h : LaurentTermAt f j v) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D f) (j - N) (a * (j : K) * v) := by
  intro t D
  have hC (l : ℤ) : (D f).coeff (l - N) = a * (l : K) * f.coeff l :=
    monomial_time_laurent_velocity_coeff (k := k) N a f l
  refine ⟨(LaurentTermAt.of_coeffs ?_).lower, (hC j).trans (by rw [h.coeff])⟩
  intro l hl
  rw [← show (l + N) - N = l by omega, hC, (h.earlier (by omega : l + N < j)).coeff, mul_zero]

/-- The derivation in a monomial time chart kills a constant series. -/
theorem monomial_time_derivative_single_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    (N : ℤ) (a c : K) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    D (HahnSeries.single 0 c) = 0 := by
  intro t D
  apply HahnSeries.ext
  funext j
  have h := monomial_time_laurent_velocity_coeff (k := k) N a (HahnSeries.single 0 c) (j + N)
  change (D (HahnSeries.single 0 c)).coeff (j + N - N) = _ at h
  rw [add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_zero]
  by_cases hj : j + N = 0
  · rw [hj, Int.cast_zero, mul_zero, zero_mul]
  · rw [HahnSeries.coeff_single_of_ne hj, mul_zero]

/-- Integration of an acceleration term determines the first
nonconstant velocity coefficient and its lower bound. -/
theorem monomial_time_velocity_term_minus_constant {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N b : ℤ) (hb : b ≠ 0) (a : K) (ha : a ≠ 0) (f : K⸨X⸩) (v : K) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    LaurentTermAt (D (D f)) (b - N) v →
    LaurentTermAt (D f - HahnSeries.single 0 ((D f).coeff 0)) b (v / (a * (b : K))) := by
  intro t D h
  have hC (l : ℤ) : (D (D f)).coeff (l - N) = a * (l : K) * (D f).coeff l :=
    monomial_time_laurent_velocity_coeff (k := k) N a (D f) l
  have hNZ (l : ℤ) (hl : l ≠ 0) : a * (l : K) ≠ 0 := mul_ne_zero ha (Int.cast_ne_zero.mpr hl)
  refine ⟨(LaurentTermAt.of_coeffs ?_).lower, ?_⟩
  · intro l hl
    rw [HahnSeries.coeff_sub]
    by_cases hz : l = 0
    · simp only [hz, HahnSeries.coeff_single_same, sub_self]
    have he := hC l
    rw [(h.earlier (by omega : l - N < b - N)).coeff] at he
    rw [HahnSeries.coeff_single_of_ne hz, sub_zero]
    exact (mul_eq_zero.mp he.symm).resolve_left (hNZ l hz)
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hb, sub_zero]
    apply (eq_div_iff (hNZ b hb)).2
    rw [mul_comm]
    exact (hC b).symm.trans h.coeff

end

end SaariVerification
