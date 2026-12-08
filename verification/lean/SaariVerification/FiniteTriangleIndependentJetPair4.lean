import SaariVerification.FiniteTriangleIndependentJetPair4Sample0
import SaariVerification.FiniteTriangleIndependentJetPair4Sample1
import SaariVerification.FiniteTriangleIndependentJetPair4Sample2
import SaariVerification.FiniteTriangleIndependentJetPair4Sample3
import SaariVerification.FiniteTriangleIndependentJetPair4Sample4
import SaariVerification.FiniteTriangleIndependentJetPair4Sample5
import SaariVerification.FiniteTriangleIndependentJetPair4Sample6
import SaariVerification.FiniteTriangleIndependentJetPair4Sample7
import SaariVerification.FiniteTriangleIndependentJetPair4Sample8
import SaariVerification.FiniteTriangleIndependentJetPair4Sample9
import SaariVerification.FiniteTriangleIndependentJetPair4Sample10
import SaariVerification.FiniteTriangleIndependentJetPair4Sample11
import SaariVerification.FiniteTriangleIndependentJetPair4Sample12
import SaariVerification.FiniteTriangleIndependentJetPair4Sample13
import SaariVerification.FiniteTriangleIndependentJetPair4Sample14
import SaariVerification.FiniteTriangleIndependentJetPair4Sample15
import SaariVerification.FiniteTriangleIndependentJetPair4Sample16
import SaariVerification.FiniteTriangleIndependentJetPair4Sample17
import SaariVerification.FiniteTriangleIndependentJetPair4Sample18
import SaariVerification.FiniteTriangleIndependentJetPair4Sample19
import SaariVerification.FiniteTriangleIndependentJetPair4Sample20
import SaariVerification.FiniteTriangleIndependentJetPair4Sample21
import SaariVerification.FiniteTriangleIndependentJetPair4Sample22

namespace SaariVerification.FiniteTriangleIndependentJetPair4

open Polynomial BivariateIdentityExpr QuadraticJetReplay

set_option maxRecDepth 70000
set_option maxHeartbeats 12000000

theorem numerator_identity {K : Type*} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0) :
    C ((23660227574203093839595491380826890625 : ℤ) : K) * QuarticJetReplay.quarticResultant (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2A) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2B) (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2C) (QuadraticJetReplay.scalePolynomial a q jet4A) (QuadraticJetReplay.scalePolynomial a q jet4B) (QuadraticJetReplay.scalePolynomial a q jet4C) (QuadraticJetReplay.scalePolynomial a q jet4D) (QuadraticJetReplay.scalePolynomial a q jet4E) =
      C (((7346342004608788070400000000 : ℤ) : K) * (triangleAngularExactRow a FiniteTriangleIndependentQuadraticInput.boundaryRows).eval q ^ 2) *
        QuadraticJetReplay.scalePolynomial a q recorded := by
  apply QuarticJetReplay.assemble24 a q FiniteTriangleIndependentQuadraticInput.jet2A FiniteTriangleIndependentQuadraticInput.jet2B FiniteTriangleIndependentQuadraticInput.jet2C jet4A jet4B jet4C jet4D jet4E recorded FiniteTriangleIndependentQuadraticInput.boundaryRows 23660227574203093839595491380826890625 7346342004608788070400000000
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

end SaariVerification.FiniteTriangleIndependentJetPair4
