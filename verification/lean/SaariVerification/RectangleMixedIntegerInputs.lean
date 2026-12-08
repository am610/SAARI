import SaariVerification.RectangleMixedRemainderValues
import SaariVerification.RectangleThreeSquareRecurrence

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open RectangleCoefficientState

abbrev MixedIntegerRing (t : ℤ) :=
  ThreeSquareRing (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t)

abbrev mixedIntegerInputs (t : ℤ) :=
  threeSquareInputsAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t) (mixedVelocityDenominatorAt t) t

theorem threeSquareRemainderAtInteger_eq_mixedInputs (t : ℤ) (n : ℕ) :
    threeSquareRemainderAtInteger (mixedBSquareAt t) (mixedPSquareAt t) (mixedQSquareAt t) (mixedVelocityDenominatorAt t) t n =
      let data := mixedIntegerInputs t
      computeClearedInertia data.denominator data.position data.velocity data.scalars n := rfl

end SaariVerification.NewtonianTrajectory.RectangleCertificate
