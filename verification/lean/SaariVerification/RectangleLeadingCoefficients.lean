import SaariVerification.BezoutPolynomialCertificate
/-!
The degree-12 rectangle parameter factors are coprime over the rationals
to the leading coefficients of the corresponding ratio quadratics.
The coefficient data come from the critical-factor records in
`verification/rectangle_global_certificate.json`. Lean checks the
modular Bézout identities and the characteristic-zero lifting.
-/

namespace SaariVerification.RectangleCertificates

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

def pZeroCriticalParameterCoefficients : List ℤ :=
  [-3, -2, 4, -22, 17, 68, -16, 28, -17, -2, 12, -6] ++ [3]

def pZeroRatioLeadingCoefficients : List ℤ :=
  [-1, 0, 0, -4, 5, 60, 0, -244, -10, 460, 0, -460, 10, 244, 0, -60, -5, 4, 0, 0] ++ [1]

private def pZeroBezoutFirst : List (ZMod 101) :=
  [23, 75, 50, 91, 16, 35, 88, 17, 44, 11, 3, 73, 22, 5, 21, 20, 29, 41, 7, 66]

private def pZeroBezoutSecond : List (ZMod 101) :=
  [31, 32, 95, 4, 51, 71, 33, 86, 90, 36, 72, 4]

set_option maxHeartbeats 1000000 in
theorem pZero_criticalParameter_coprime_ratioLeading :
    IsCoprime ((polynomialOfCoefficients pZeroCriticalParameterCoefficients).map (algebraMap ℤ ℚ))
      ((polynomialOfCoefficients pZeroRatioLeadingCoefficients).map (algebraMap ℤ ℚ)) := by
  unfold pZeroCriticalParameterCoefficients pZeroRatioLeadingCoefficients
  apply rationalCoprime_of_modular_bezout_coefficients (prime := 101)
    (s := pZeroBezoutFirst) (t := pZeroBezoutSecond)
  · decide
  · decide
  · decide

def qZeroCriticalParameterCoefficients : List ℤ :=
  [-1, 0, 8, 32, 3, 32, 16, 96, -3, 32, -24, 0] ++ [1]

def qZeroRatioLeadingCoefficients : List ℤ :=
  [1, 0, 0, -32, -5, 48, 0, -512, 10, 1040, 0, -800, -10, 464, 0, -192, 5, -16, 0, 0] ++ [-1]

private def qZeroBezoutFirst : List (ZMod 101) :=
  [9, 71, 74, 59, 56, 53, 3, 48, 10, 45, 68, 94, 2, 96, 98, 73, 73, 15, 11, 62]

private def qZeroBezoutSecond : List (ZMod 101) :=
  [10, 71, 2, 28, 93, 85, 1, 13, 94, 42, 11, 62]

set_option maxHeartbeats 1000000 in
theorem qZero_criticalParameter_coprime_ratioLeading :
    IsCoprime ((polynomialOfCoefficients qZeroCriticalParameterCoefficients).map (algebraMap ℤ ℚ))
      ((polynomialOfCoefficients qZeroRatioLeadingCoefficients).map (algebraMap ℤ ℚ)) := by
  unfold qZeroCriticalParameterCoefficients qZeroRatioLeadingCoefficients
  apply rationalCoprime_of_modular_bezout_coefficients (prime := 101)
    (s := qZeroBezoutFirst) (t := qZeroBezoutSecond)
  · decide
  · decide
  · decide

end SaariVerification.RectangleCertificates
