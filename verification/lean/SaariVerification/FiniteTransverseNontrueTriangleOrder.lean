import SaariVerification.FiniteTriangleCriticalShape
import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxHeartbeats 2700000 in
/-- For a finite transverse nontrue triangle, a common vanishing length
order is half the physical-time order. The two force eigenvalue identities
exclude the borderline order even when the first circular force cancels. -/
theorem finite_transverse_nontrue_triangle_time_order {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s : ℤ) (hs : 0 < s) (c : K⸨X⸩)
    (hc : ∀ j < -N, c.coeff j = 0) (hc₀ : c.coeff (-N) ≠ 0)
    (X : Fin 3 → K⟦X⟧) (Y : Fin 3 → K⸨X⸩) (β : Fin 3 → K) (hβ : ∀ i, β i ≠ 0) :
    let x (i : Fin 3) := (X i : K⸨X⸩).coeff 0
    let y (i : Fin 3) := (Y i).coeff (2 * s)
    let D := scaledLaurentEuler c (0 : Derivation k K K)
    (∑ i, x i) = 0 →
    (∀ i, β i ^ 2 = triangleEdgeProduct x y i) → (∑ i, (β i)⁻¹) = 0 →
    (∀ i j, j < 2 * s → (Y i).coeff j = 0) →
    (∀ i, (D (D (X i : K⸨X⸩))).coeff (-3 * s) = triangleNewtonForce β x i) →
    (∀ i j, j < -s → (D (D (Y i))).coeff j = 0) →
    (∀ i, (D (D (Y i))).coeff (-s) = triangleNewtonForce β y i) →
    2 * s = N := by
  classical
  intro x y D hCenter hSq hPot hY hXForce hYBelow hYForce
  have hXSome : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact (triangle_left_column_injective β x y hβ hSq).ne (by decide : (0 : Fin 3) ≠ 1)
      ((h 0).trans (h 1).symm)
  have hYSome : ∃ i, y i ≠ 0 := by
    by_contra! h
    have e := hSq 0
    rw [triangleEdgeProduct_zero, h 0, h 1, sub_self, mul_zero] at e
    exact pow_ne_zero 2 (hβ 0) e
  have hAcceleration (i : Fin 3) := transverse_laurent_acceleration_coeff (k := k) hc (hY i)
  by_cases hBelow : 3 * s < 2 * N
  · by_contra hne
    obtain ⟨i, hi⟩ := hYSome
    have hz := hYBelow i (2 * s - 2 * N) (by omega)
    rw [(hAcceleration i).2] at hz
    have h₁ : ((2 * s : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h₂ : ((2 * s : ℤ) : K) - (N : K) ≠ 0 :=
      sub_ne_zero.mpr (fun he => hne (Int.cast_injective he))
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₀) h₁) h₂) hi) hz
  have hXZero (i : Fin 3) : triangleNewtonForce β x i = 0 := by
    rw [← hXForce i]
    exact transverse_laurent_regular_acceleration_bound (k := k) hc (X i) (-3 * s) (by omega)
  by_cases hStrict : 2 * N < 3 * s
  · have hYZero (i : Fin 3) : triangleNewtonForce β y i = 0 := by
      rw [← hYForce i]
      exact (hAcceleration i).1 (-s) (by omega)
    exact (triangle_newton_force_kernel_false β x y hβ hSq hXZero hYZero).elim
  have hIndex : 2 * s - 2 * N = -s := by omega
  let eigenvalue := c.coeff (-N) ^ 2 * ((2 * s : ℤ) : K) * (((2 * s : ℤ) : K) - (N : K))
  have hEigen (i : Fin 3) : triangleNewtonForce β y i = eigenvalue * y i := by
    have he := (hAcceleration i).2
    rw [hIndex, hYForce i] at he
    exact he
  have hSquareSum := critical_triangle_squared_lengths_sum_eq_zero β x y hβ hSq hPot hCenter 0 eigenvalue
    (fun i => by rw [hXZero i, zero_mul]) hEigen
  have hCube := triangle_signed_lengths_cubes_eq β hβ hPot hSquareSum
  obtain ⟨i, hi⟩ := hXSome
  have hScal := triangle_force_of_equal_signed_cubes β x (fun j => (hCube j).trans (hCube 0).symm) hCenter i
  rw [hXZero i] at hScal
  exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 3 (hβ 0)))) hi hScal.symm).elim

end

end SaariVerification
