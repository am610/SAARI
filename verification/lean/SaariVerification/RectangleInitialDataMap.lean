import SaariVerification.RectangleSymbolicInertia

namespace SaariVerification.NewtonianTrajectory

open RectangleCoefficientState

variable {R S : Type*} [CommRing R] [CommRing S]

theorem rectangleInitialPosition_map (f : R →+* S) (a b : R) :
    (fun j i => f (rectangleInitialPosition a b j i)) = rectangleInitialPosition (f a) (f b) := by
  funext j i
  fin_cases j <;> fin_cases i <;> simp [rectangleInitialPosition, rectangleX, rectangleY]

theorem rectangleInitialVelocity_map (f : R →+* S) (a b B C P Q : R) :
    (fun j i => f (rectangleInitialVelocity a b B C P Q j i)) =
      rectangleInitialVelocity (f a) (f b) (f B) (f C) (f P) (f Q) := by
  funext j i
  fin_cases j <;> fin_cases i <;> simp [rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign]

end SaariVerification.NewtonianTrajectory
