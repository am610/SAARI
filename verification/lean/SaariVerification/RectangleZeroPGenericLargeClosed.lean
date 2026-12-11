import SaariVerification.RectangleZeroPGenericLargeIdentities
import SaariVerification.RectangleZeroPGenericLargeExclusion

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates GenericLargeWitness

/-- The two integer Taylor numerators have no common root above the
degree-347 parameter factor. -/
theorem zeroP_generic_large_no_common_root (t r : ℂ)
    (ht : pZeroLargeParameterPolynomial.eval₂ (Int.castRingHom ℂ) t = 0)
    (h6 : pZeroGenericSixthPolynomial.eval₂ (eval₂RingHom (Int.castRingHom ℂ) t) r = 0)
    (h10 : pZeroGenericTenthPolynomial.eval₂ (eval₂RingHom (Int.castRingHom ℂ) t) r = 0) : False :=
  zeroP_generic_large_no_common_root_of_lifts _ _ _ _ _ _ _
    zeroP_generic_large_bezout_lift zeroP_generic_large_leading_lift t r ht h6 h10

end SaariVerification.NewtonianTrajectory.RectangleCertificate
