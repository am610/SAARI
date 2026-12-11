import SaariVerification.FiniteTriangleGoldenJetPair5Sample0
import SaariVerification.FiniteTriangleGoldenJetPair5Sample1
import SaariVerification.FiniteTriangleGoldenJetPair5Sample2
import SaariVerification.FiniteTriangleGoldenJetPair5Sample3
import SaariVerification.FiniteTriangleGoldenJetPair5Sample4
import SaariVerification.FiniteTriangleGoldenJetPair5Sample5
import SaariVerification.FiniteTriangleGoldenJetPair5Sample6
import SaariVerification.FiniteTriangleGoldenJetPair5Sample7
import SaariVerification.FiniteTriangleGoldenJetPair5Sample8
import SaariVerification.FiniteTriangleGoldenJetPair5Sample9
import SaariVerification.FiniteTriangleGoldenJetPair5Sample10
import SaariVerification.FiniteTriangleGoldenJetPair5Sample11
import SaariVerification.FiniteTriangleGoldenJetPair5Sample12
import SaariVerification.FiniteTriangleGoldenJetPair5Sample13
import SaariVerification.FiniteTriangleGoldenJetPair5Sample14
import SaariVerification.FiniteTriangleGoldenJetPair5Sample15
import SaariVerification.FiniteTriangleGoldenJetPair5Sample16
import SaariVerification.FiniteTriangleGoldenJetPair5Sample17
import SaariVerification.FiniteTriangleGoldenJetPair5Sample18
import SaariVerification.FiniteTriangleGoldenJetPair5Sample19
import SaariVerification.FiniteTriangleGoldenJetPair5Sample20
import SaariVerification.FiniteTriangleGoldenJetPair5Sample21
import SaariVerification.FiniteTriangleGoldenJetPair5Sample22

namespace SaariVerification.FiniteTriangleGoldenJetPair5

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

theorem numerator_identity {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0) :
    C ((3874204890000 : ℤ) : K) * QuarticJetReplay.quarticResultant (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2A) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2B) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2C) (QuadraticJetReplay.scalePolynomial a q jet5A) (QuadraticJetReplay.scalePolynomial a q jet5B) (QuadraticJetReplay.scalePolynomial a q jet5C) (QuadraticJetReplay.scalePolynomial a q jet5D) (QuadraticJetReplay.scalePolynomial a q jet5E) =
      C (((16658371892536934400000000 : ℤ) : K) * (triangleAngularExactRow a FiniteTriangleGoldenQuadraticInput.boundaryRows).eval q ^ 2) *
        QuadraticJetReplay.scalePolynomial a q recorded := by
  apply QuarticJetReplay.assemble24 a q FiniteTriangleGoldenQuadraticInput.jet2A FiniteTriangleGoldenQuadraticInput.jet2B FiniteTriangleGoldenQuadraticInput.jet2C jet5A jet5B jet5C jet5D jet5E recorded FiniteTriangleGoldenQuadraticInput.boundaryRows 3874204890000 16658371892536934400000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  · exact sample13 a q ha
  · exact sample14 a q ha
  · exact sample15 a q ha
  · exact sample16 a q ha
  · exact sample17 a q ha
  · exact sample18 a q ha
  · exact sample19 a q ha
  · exact sample20 a q ha
  · exact sample21 a q ha
  · exact sample22 a q ha

end SaariVerification.FiniteTriangleGoldenJetPair5
