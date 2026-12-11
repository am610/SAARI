import SaariVerification.FiniteTriangleIndependentJetPair5Sample0
import SaariVerification.FiniteTriangleIndependentJetPair5Sample1
import SaariVerification.FiniteTriangleIndependentJetPair5Sample2
import SaariVerification.FiniteTriangleIndependentJetPair5Sample3
import SaariVerification.FiniteTriangleIndependentJetPair5Sample4
import SaariVerification.FiniteTriangleIndependentJetPair5Sample5
import SaariVerification.FiniteTriangleIndependentJetPair5Sample6
import SaariVerification.FiniteTriangleIndependentJetPair5Sample7
import SaariVerification.FiniteTriangleIndependentJetPair5Sample8
import SaariVerification.FiniteTriangleIndependentJetPair5Sample9
import SaariVerification.FiniteTriangleIndependentJetPair5Sample10
import SaariVerification.FiniteTriangleIndependentJetPair5Sample11
import SaariVerification.FiniteTriangleIndependentJetPair5Sample12
import SaariVerification.FiniteTriangleIndependentJetPair5Sample13
import SaariVerification.FiniteTriangleIndependentJetPair5Sample14
import SaariVerification.FiniteTriangleIndependentJetPair5Sample15
import SaariVerification.FiniteTriangleIndependentJetPair5Sample16
import SaariVerification.FiniteTriangleIndependentJetPair5Sample17
import SaariVerification.FiniteTriangleIndependentJetPair5Sample18
import SaariVerification.FiniteTriangleIndependentJetPair5Sample19
import SaariVerification.FiniteTriangleIndependentJetPair5Sample20
import SaariVerification.FiniteTriangleIndependentJetPair5Sample21
import SaariVerification.FiniteTriangleIndependentJetPair5Sample22

namespace SaariVerification.FiniteTriangleIndependentJetPair5

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

theorem numerator_identity {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    C ((69532097360923377814321444057940250000 : ℤ) : K) * QuarticJetReplay.quarticResultant (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2A) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2B) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2C) (QuadraticJetReplay.scalePolynomial a q jet5A) (QuadraticJetReplay.scalePolynomial a q jet5B) (QuadraticJetReplay.scalePolynomial a q jet5C) (QuadraticJetReplay.scalePolynomial a q jet5D) (QuadraticJetReplay.scalePolynomial a q jet5E) =
      C (((1349328123295491686400000000 : ℤ) : K) * (triangleAngularExactRow a FiniteTriangleIndependentQuadraticInput.boundaryRows).eval q ^ 2) *
        QuadraticJetReplay.scalePolynomial a q recorded := by
  apply QuarticJetReplay.assemble24 a q FiniteTriangleIndependentQuadraticInput.jet2A FiniteTriangleIndependentQuadraticInput.jet2B FiniteTriangleIndependentQuadraticInput.jet2C jet5A jet5B jet5C jet5D jet5E recorded FiniteTriangleIndependentQuadraticInput.boundaryRows 69532097360923377814321444057940250000 1349328123295491686400000000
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

end SaariVerification.FiniteTriangleIndependentJetPair5
