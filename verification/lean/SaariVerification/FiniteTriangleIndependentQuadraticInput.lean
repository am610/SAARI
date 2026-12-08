import SaariVerification.FiniteTriangleIndependentQuadraticInputSample0
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample1
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample2
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample3
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample4
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample5
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample6
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample7
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample8
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample9
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample10
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample11
import SaariVerification.FiniteTriangleIndependentQuadraticInputSample12

namespace SaariVerification.FiniteTriangleIndependentQuadraticInput

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

theorem numerator_identity {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    C ((1250788627474992675 : ℤ) : K) * quadratic (QuadraticJetReplay.scalePolynomial a q jet2A) (QuadraticJetReplay.scalePolynomial a q jet2B) (QuadraticJetReplay.scalePolynomial a q jet2C) (QuadraticJetReplay.scalePolynomial a q jet3A) (QuadraticJetReplay.scalePolynomial a q jet3B) (QuadraticJetReplay.scalePolynomial a q jet3C) =
      C (((4407984230400 : ℤ) : K) * (triangleAngularExactRow a boundaryRows).eval q) * QuadraticJetReplay.scalePolynomial a q recorded := by
  apply assemble22 a q jet2A jet2B jet2C jet3A jet3B jet3C recorded boundaryRows 1250788627474992675 4407984230400 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  · exact sample0 a q ha
  · exact sample1 a q ha
  · exact sample2 a q ha
  · exact sample3 a q ha
  · exact sample4 a q ha
  · exact sample5 a q ha
  · exact sample6 a q ha
  · exact sample7 a q ha
  · exact sample8 a q ha
  · exact sample9 a q ha
  · exact sample10 a q ha
  · exact sample11 a q ha
  · exact sample12 a q ha

end SaariVerification.FiniteTriangleIndependentQuadraticInput
