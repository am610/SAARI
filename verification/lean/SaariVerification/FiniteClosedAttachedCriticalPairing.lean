import Mathlib.Tactic.LinearCombination

namespace SaariVerification

/-- The critical chiral momentum coefficient and paired Newton
coefficient give incompatible multiples of the attachment reciprocal. -/
theorem closed_attached_critical_pairing_false {K : Type*} [Field K] [CharZero K]
    (N s d : ℤ) (hInner : 3 * d = s) (hTime : 2 * N = 3 * s)
    (a M P : K) (hP : P ≠ 0) :
    let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
    a ^ 2 * ((2 * d : ℤ) : K) * ((N - d : ℤ) : K) * M = P →
    (A (2 * d) - A (2 * s)) * M = 4 * P → False := by
  intro A hChiral hForce
  have hS : (s : K) = 3 * (d : K) := by exact_mod_cast hInner.symm
  have hN : 2 * (N : K) = 3 * (s : K) := by exact_mod_cast hTime
  have hN' : (N : K) = (9 / 2 : K) * (d : K) := by
    rw [hS] at hN
    linear_combination hN / 2
  have hA : A (2 * d) - A (2 * s) = -2 * (a ^ 2 * ((2 * d : ℤ) : K) * ((N - d : ℤ) : K)) := by
    simp only [A, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, hS, hN']
    ring
  rw [hA] at hForce
  exact hP (by linear_combination -(1 / 6 : K) * hForce - (1 / 3 : K) * hChiral)

end SaariVerification
