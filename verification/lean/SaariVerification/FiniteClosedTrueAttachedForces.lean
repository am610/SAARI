import SaariVerification.FiniteAttachedTriangleDynamics

namespace SaariVerification

/-- Differences based at the true pair, followed by the attachment
difference. The weights are ordered as the true edge, the other two
triangle edges, and the attachment. -/
def trueAttachedTriangleForce {F : Type*} [Ring F] (p : Fin 3 → F) (w : Fin 4 → F) : Fin 3 → F :=
  ![-2 * p 0 * w 0 - p 1 * w 1 + (p 1 - p 0) * w 2,
    -p 0 * w 0 - 2 * p 1 * w 1 - (p 1 - p 0) * w 2 + p 2 * w 3,
    p 1 * w 1 + (p 1 - p 0) * w 2 - 2 * p 2 * w 3]

/-- Changing the base vertex expresses the same exact forces in
coordinates based at the true pair. -/
theorem true_attached_relative_acceleration {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F)
    (p external : Fin 3 → F) (w : Fin 4 → F) :
    let q : Fin 3 → F := ![-p 1, p 0 - p 1, p 2]
    let w' : Fin 4 → F := ![w 1, w 2, w 0, w 3]
    let e : Fin 3 → F := ![external 1 - external 0, -external 0, external 2]
    (∀ i, D (D (q i)) = attachedTriangleRelativeForce q w' i + external i) →
    ∀ i, D (D (p i)) = trueAttachedTriangleForce p w i + e i := by
  intro q w' e hForce i
  have h₀ := hForce 0
  have h₁ := hForce 1
  have h₂ := hForce 2
  have hq₀ : q 0 = -p 1 := rfl
  have hq₁ : q 1 = p 0 - p 1 := rfl
  have hq₂ : q 2 = p 2 := rfl
  have hw₀ : w' 0 = w 1 := rfl
  have hw₁ : w' 1 = w 2 := rfl
  have hw₂ : w' 2 = w 0 := rfl
  have hw₃ : w' 3 = w 3 := rfl
  change D (D (q 0)) = -2 * q 0 * w' 0 - q 1 * w' 1 + (q 1 - q 0) * w' 2 - q 2 * w' 3 + external 0 at h₀
  change D (D (q 1)) = -q 0 * w' 0 - 2 * q 1 * w' 1 + (q 0 - q 1) * w' 2 - q 2 * w' 3 + external 1 at h₁
  change D (D (q 2)) = -q 0 * w' 0 - q 1 * w' 1 - 2 * q 2 * w' 3 + external 2 at h₂
  simp only [hq₀, hq₁, hq₂, hw₀, hw₁, hw₂, hw₃, map_neg D, map_sub D, neg_neg] at h₀ h₁ h₂
  fin_cases i
  · change D (D (p 0)) = (-2 * p 0 * w 0 - p 1 * w 1 + (p 1 - p 0) * w 2) + (external 1 - external 0)
    linear_combination h₁ - h₀
  · change D (D (p 1)) = (-p 0 * w 0 - 2 * p 1 * w 1 - (p 1 - p 0) * w 2 + p 2 * w 3) + (-external 0)
    linear_combination -h₀
  · change D (D (p 2)) = (p 1 * w 1 + (p 1 - p 0) * w 2 - 2 * p 2 * w 3) + external 2
    linear_combination h₂

end SaariVerification
