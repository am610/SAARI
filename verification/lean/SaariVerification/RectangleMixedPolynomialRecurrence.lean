import SaariVerification.RectangleMixedSquares
import SaariVerification.RectangleThreeSquareRecurrence

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial

abbrev MixedCoefficientRing := ThreeSquareRing mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare

noncomputable def mixedEmbed : ℤ[X] →+* MixedCoefficientRing := threeSquareEmbed _ _ _

noncomputable def integerMixedRemainder (n : ℕ) : MixedCoefficientRing :=
  integerThreeSquareRemainder mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare mixedVelocityDenominator n

end SaariVerification.NewtonianTrajectory.RectangleCertificate
