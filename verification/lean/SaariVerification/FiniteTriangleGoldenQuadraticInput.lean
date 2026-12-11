import SaariVerification.FiniteTriangleGoldenQuadraticInputSample0
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample1
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample2
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample3
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample4
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample5
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample6
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample7
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample8
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample9
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample10
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample11
import SaariVerification.FiniteTriangleGoldenQuadraticInputSample12

namespace SaariVerification.FiniteTriangleGoldenQuadraticInput

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

theorem numerator_identity {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    C ((59049 : ℤ) : K) * quadratic (QuadraticJetReplay.scalePolynomial a q jet2A) (QuadraticJetReplay.scalePolynomial a q jet2B) (QuadraticJetReplay.scalePolynomial a q jet2C) (QuadraticJetReplay.scalePolynomial a q jet3A) (QuadraticJetReplay.scalePolynomial a q jet3B) (QuadraticJetReplay.scalePolynomial a q jet3C) =
      C (((122444006400 : ℤ) : K) * (triangleAngularExactRow a boundaryRows).eval q) * QuadraticJetReplay.scalePolynomial a q recorded := by
  apply assemble22 a q jet2A jet2B jet2C jet3A jet3B jet3C recorded boundaryRows 59049 122444006400 (by decide) (by decide)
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

end SaariVerification.FiniteTriangleGoldenQuadraticInput
