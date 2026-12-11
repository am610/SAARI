import SaariVerification.FiniteTriangleGoldenQuadraticInputData
import SaariVerification.FiniteTriangleGoldenJetPair4Data
import SaariVerification.FiniteTriangleGoldenJetPair5Data
import SaariVerification.FiniteTriangleIndependentQuadraticInputData
import SaariVerification.FiniteTriangleIndependentJetPair4Data
import SaariVerification.FiniteTriangleIndependentJetPair5Data
import SaariVerification.FiniteTriangleNumeratorVanishing

namespace SaariVerification

namespace FiniteTriangleGoldenRecordedJet

noncomputable def p2 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval2
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet2C) h w

noncomputable def p3 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval2
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.jet3C) h w

noncomputable def p4 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval4
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4C)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4D)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.jet4E) h w

noncomputable def p5 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval4
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5C)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5D)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.jet5E) h w

end FiniteTriangleGoldenRecordedJet

namespace FiniteTriangleIndependentRecordedJet

noncomputable def p2 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval2
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet2C) h w

noncomputable def p3 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval2
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.jet3C) h w

noncomputable def p4 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval4
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4C)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4D)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.jet4E) h w

noncomputable def p5 {K : Type*} [Field K] (a q h w : K) : K :=
  NumeratorVanishing.eval4
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5A)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5B)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5C)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5D)
    (QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.jet5E) h w

end FiniteTriangleIndependentRecordedJet

/-- The integer numerators exported for the four potential coefficients, in order. -/
noncomputable def terminalRecordedJet {K : Type*} [Field K] (m : Bool) (a q h w : K) : Fin 4 → K :=
  if m then ![FiniteTriangleIndependentRecordedJet.p2 a q h w, FiniteTriangleIndependentRecordedJet.p3 a q h w,
    FiniteTriangleIndependentRecordedJet.p4 a q h w, FiniteTriangleIndependentRecordedJet.p5 a q h w]
  else ![FiniteTriangleGoldenRecordedJet.p2 a q h w, FiniteTriangleGoldenRecordedJet.p3 a q h w,
    FiniteTriangleGoldenRecordedJet.p4 a q h w, FiniteTriangleGoldenRecordedJet.p5 a q h w]

end SaariVerification
