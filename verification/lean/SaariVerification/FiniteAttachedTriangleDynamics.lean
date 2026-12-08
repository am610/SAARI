import SaariVerification.FiniteAttachedTriangleGeometry

/-!
Relative accelerations at an attached triangle. The potentially
singular edges are 12, 13, 23, and 01. The regular edges are 02 and 03.
-/

namespace SaariVerification

open scoped BigOperators

/-- The three differences from the incident vertex to the other bodies. -/
def attachedTriangleDifferences {A : Type*} [Sub A] (x : Fin 4 → A) : Fin 3 → A :=
  ![x 2 - x 1, x 3 - x 1, x 0 - x 1]

/-- Relative acceleration from the three triangle edges and the attachment. -/
def attachedTriangleRelativeForce {A : Type*} [Ring A] (x : Fin 3 → A) (w : Fin 4 → A) :
    Fin 3 → A :=
  ![-2 * x 0 * w 0 - x 1 * w 1 + (x 1 - x 0) * w 2 - x 2 * w 3,
    -x 0 * w 0 - 2 * x 1 * w 1 + (x 0 - x 1) * w 2 - x 2 * w 3,
    -x 0 * w 0 - x 1 * w 1 - 2 * x 2 * w 3]

/-- Relative force from the two exterior edges 02 and 03. -/
def attachedTriangleExteriorForce {A : Type*} [Ring A] (x : Fin 4 → A) (w : Fin 2 → A) :
    Fin 3 → A :=
  ![(x 0 - x 2) * w 0, (x 0 - x 3) * w 1,
    (x 2 - x 0) * w 0 + (x 3 - x 0) * w 1]

set_option maxHeartbeats 4600000 in
/-- Subtracting the incident vertex acceleration gives the exact forces
on all three relative position components. -/
theorem attached_triangle_exact_relative_accelerations {k A F : Type*}
    [CommRing k] [CommRing A] [Algebra k A] [Field F] [Algebra k F]
    (f : A →ₐ[k] F) (D : Derivation k F F) (x : Fin 4 → A)
    (r : Fin 4 → A) (e : Fin 2 → Aˣ) (W : Fin 4 → Fin 4 → F)
    (hSym : ∀ i j, W i j = W j i)
    (h12 : W 1 2 = (f (r 0))⁻¹) (h13 : W 1 3 = (f (r 1))⁻¹)
    (h23 : W 2 3 = (f (r 2))⁻¹) (h01 : W 0 1 = (f (r 3))⁻¹)
    (h02 : W 0 2 = (f (e 0 : A))⁻¹) (h03 : W 0 3 = (f (e 1 : A))⁻¹)
    (hForce : ∀ i, D (D (f (x i))) = ∑ j, (f (x j) - f (x i)) * W i j ^ 3) :
    let d := attachedTriangleDifferences x
    let w (j : Fin 4) := (f (r j))⁻¹ ^ 3
    let ext := attachedTriangleExteriorForce x (fun j => (↑(e j)⁻¹ : A) ^ 3)
    ∀ i, D (D (f (d i))) = attachedTriangleRelativeForce (f ∘ d) w i + f (ext i) := by
  intro d w ext i
  have h10 := (hSym 1 0).trans h01
  have h20 := (hSym 2 0).trans h02
  have h30 := (hSym 3 0).trans h03
  have h21 := (hSym 2 1).trans h12
  have h31 := (hSym 3 1).trans h13
  have h32 := (hSym 3 2).trans h23
  have hEq₁ := hForce 1
  rw [Fin.sum_univ_four, h10, h12, h13, sub_self, zero_mul, add_zero] at hEq₁
  fin_cases i
  · change D (D (f (x 2 - x 1))) =
      -2 * f (x 2 - x 1) * w 0 - f (x 3 - x 1) * w 1 +
        (f (x 3 - x 1) - f (x 2 - x 1)) * w 2 - f (x 0 - x 1) * w 3 +
          f ((x 0 - x 2) * (↑(e 0)⁻¹ : A) ^ 3)
    rw [map_sub, map_sub, map_sub, hForce 2, hEq₁, Fin.sum_univ_four, h20, h21, h23,
      sub_self, zero_mul, add_zero]
    simp only [map_sub, map_mul, map_pow, map_units_inv, w]
    ring
  · change D (D (f (x 3 - x 1))) =
      -f (x 2 - x 1) * w 0 - 2 * f (x 3 - x 1) * w 1 +
        (f (x 2 - x 1) - f (x 3 - x 1)) * w 2 - f (x 0 - x 1) * w 3 +
          f ((x 0 - x 3) * (↑(e 1)⁻¹ : A) ^ 3)
    rw [map_sub, map_sub, map_sub, hForce 3, hEq₁, Fin.sum_univ_four, h30, h31, h32,
      sub_self, zero_mul, add_zero]
    simp only [map_sub, map_mul, map_pow, map_units_inv, w]
    ring
  · change D (D (f (x 0 - x 1))) =
      -f (x 2 - x 1) * w 0 - f (x 3 - x 1) * w 1 - 2 * f (x 0 - x 1) * w 3 +
        f ((x 2 - x 0) * (↑(e 0)⁻¹ : A) ^ 3 + (x 3 - x 0) * (↑(e 1)⁻¹ : A) ^ 3)
    rw [map_sub, map_sub, map_sub, hForce 0, hEq₁, Fin.sum_univ_four, h01, h02, h03,
      sub_self, zero_mul, zero_add]
    simp only [map_add, map_sub, map_mul, map_pow, map_units_inv, w]
    ring

end SaariVerification
