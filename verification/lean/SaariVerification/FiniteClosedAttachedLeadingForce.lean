import SaariVerification.FiniteAttachedTriangleDynamics
import SaariVerification.FiniteClosedPathOrders

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

/-- The internal contribution to the acceleration of one difference
from the attachment's incident vertex. -/
def attachedTriangleInnerForce {A : Type*} [Ring A] (x y p q r : A) : A :=
  -2 * x * p - y * q + (y - x) * r

/-- All internal terms have the same possible leading degree when the
three inner signed lengths vanish to a common order. -/
theorem closed_attached_inner_force_term {K : Type*} [Field K]
    (p q : ℤ) {X Y P Q R : K⸨X⸩} {x y a b c : K}
    (hX : LaurentTermAt X p x) (hY : LaurentTermAt Y p y)
    (hP : LaurentTermAt P q a) (hQ : LaurentTermAt Q q b) (hR : LaurentTermAt R q c) :
    LaurentTermAt (attachedTriangleInnerForce X Y P Q R) (p + q)
      (attachedTriangleInnerForce x y a b c) := by
  have h := (((hX.mul hP).neg_two_mul).sub (hY.mul hQ)).add ((hY.sub hX).mul hR)
  simpa only [attachedTriangleInnerForce, mul_assoc (-2 : K⸨X⸩), mul_assoc (-2 : K)] using h

theorem attached_triangle_relative_force_first {A : Type*} [Ring A] (X : Fin 3 → A) (W : Fin 4 → A) :
    attachedTriangleRelativeForce X W 0 = attachedTriangleInnerForce (X 0) (X 1) (W 0) (W 1) (W 2) - X 2 * W 3 := rfl

theorem attached_triangle_relative_force_second {A : Type*} [CommRing A] (X : Fin 3 → A) (W : Fin 4 → A) :
    attachedTriangleRelativeForce X W 1 = attachedTriangleInnerForce (X 1) (X 0) (W 1) (W 0) (W 2) - X 2 * W 3 := by
  change -X 0 * W 0 - 2 * X 1 * W 1 + (X 0 - X 1) * W 2 - X 2 * W 3 = _
  unfold attachedTriangleInnerForce
  ring

end

end SaariVerification
