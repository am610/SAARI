import SaariVerification.FiniteTriangleIndependentPhysicalShapeData

namespace SaariVerification.IndependentPhysicalShape

private def shiftShape (x : A) : A := DenseMonicQuotient.mulX (h := relation) x

private theorem shiftShape_eq (x : A) : shiftShape x = root*x :=
  (DenseMonicQuotient.root_mul_eq_mulX (h := relation) x).symm

def intShape : List ℤ → A
  | [] => 0
  | c :: cs => (c : A) + shiftShape (intShape cs)

theorem intShape_eq (zs : List ℤ) : intShape zs = evaluateCoefficients (Int.castRingHom A) root zs := by
  induction zs with
  | nil => rfl
  | cons c cs ih =>
    change (c : A) + shiftShape (intShape cs) = (c : A) + root * _
    rw [shiftShape_eq, ih]

end SaariVerification.IndependentPhysicalShape
