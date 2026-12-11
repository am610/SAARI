import SaariVerification.FiniteAttachedTriangleDynamics

namespace SaariVerification

open scoped BigOperators

/-- The exact force from the five zero edges, in differences based
at the first member of the true pair. -/
def fiveZeroRelativeForce {F : Type*} [Ring F] (p : Fin 3 → F) (w : Fin 5 → F) : Fin 3 → F :=
  ![-2 * p 0 * w 0 - p 1 * w 1 + (p 1 - p 0) * w 2 - p 2 * w 3 + (p 2 - p 0) * w 4,
    -p 0 * w 0 - 2 * p 1 * w 1 - (p 1 - p 0) * w 2 - p 2 * w 3,
    -p 0 * w 0 - p 1 * w 1 - 2 * p 2 * w 3 - (p 2 - p 0) * w 4]

/-- The remaining exterior edge contributes only to the last two
relative accelerations. -/
theorem five_zero_exact_relative_acceleration {k F : Type*}
    [CommRing k] [Field F] [Algebra k F] (D : Derivation k F F)
    (X : Fin 4 → F) (W : Fin 4 → Fin 4 → F) (hSym : ∀ i j, W i j = W j i)
    (hForce : ∀ i, D (D (X i)) = ∑ j, (X j - X i) * W i j ^ 3) :
    let p (i : Fin 3) := X i.succ - X 0
    let w : Fin 5 → F := ![W 0 1 ^ 3, W 0 2 ^ 3, W 1 2 ^ 3, W 0 3 ^ 3, W 1 3 ^ 3]
    let e : Fin 3 → F := ![0, (X 3 - X 2) * W 2 3 ^ 3, (X 2 - X 3) * W 2 3 ^ 3]
    ∀ i, D (D (p i)) = fiveZeroRelativeForce p w i + e i := by
  intro p w e i
  have h₀ := hForce 0
  simp only [Fin.sum_univ_four, sub_self, zero_mul, zero_add] at h₀
  fin_cases i
  · change D (D (X 1 - X 0)) = _
    rw [map_sub D, map_sub D, hForce 1, h₀, Fin.sum_univ_four, sub_self, zero_mul, add_zero, hSym 1 0]
    change _ = -2 * (X 1 - X 0) * W 0 1 ^ 3 - (X 2 - X 0) * W 0 2 ^ 3 +
      ((X 2 - X 0) - (X 1 - X 0)) * W 1 2 ^ 3 - (X 3 - X 0) * W 0 3 ^ 3 +
      ((X 3 - X 0) - (X 1 - X 0)) * W 1 3 ^ 3 + 0
    ring
  · change D (D (X 2 - X 0)) = _
    rw [map_sub D, map_sub D, hForce 2, h₀, Fin.sum_univ_four, sub_self, zero_mul, add_zero, hSym 2 0, hSym 2 1]
    change _ = - (X 1 - X 0) * W 0 1 ^ 3 - 2 * (X 2 - X 0) * W 0 2 ^ 3 -
      ((X 2 - X 0) - (X 1 - X 0)) * W 1 2 ^ 3 - (X 3 - X 0) * W 0 3 ^ 3 + (X 3 - X 2) * W 2 3 ^ 3
    ring
  · change D (D (X 3 - X 0)) = _
    rw [map_sub D, map_sub D, hForce 3, h₀, Fin.sum_univ_four, sub_self, zero_mul, add_zero,
      hSym 3 0, hSym 3 1, hSym 3 2]
    change _ = -(X 1 - X 0) * W 0 1 ^ 3 - (X 2 - X 0) * W 0 2 ^ 3 - 2 * (X 3 - X 0) * W 0 3 ^ 3 -
      ((X 3 - X 0) - (X 1 - X 0)) * W 1 3 ^ 3 + (X 2 - X 3) * W 2 3 ^ 3
    ring

end SaariVerification
