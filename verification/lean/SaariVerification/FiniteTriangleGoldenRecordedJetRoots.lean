import SaariVerification.FiniteTriangleRecordedJetInputs
import SaariVerification.FiniteTriangleGoldenQuadraticInput
import SaariVerification.FiniteTriangleGoldenQuadraticInputBoundaryNonzero
import SaariVerification.FiniteTriangleGoldenJetPair4
import SaariVerification.FiniteTriangleGoldenJetPair5

namespace SaariVerification.FiniteTriangleGoldenRecordedJet

open Polynomial

theorem root3 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleGoldenQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p3 a q h w = 0) :
    (FiniteTriangleGoldenExactAngular.g3 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleGoldenExactAngular.g3 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenQuadraticInput.recorded := by
    rw [FiniteTriangleGoldenExactAngular.g3, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair22 _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((122444006400 : ℤ) : K) ≠ 0) hb (FiniteTriangleGoldenQuadraticInput.numerator_identity a q ha) h2 hj

theorem root4 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleGoldenQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p4 a q h w = 0) :
    (FiniteTriangleGoldenExactAngular.g4 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleGoldenExactAngular.g4 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair4.recorded := by
    rw [FiniteTriangleGoldenExactAngular.g4, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair24 _ _ _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((5668473768988262400000000 : ℤ) : K) ≠ 0) hb (FiniteTriangleGoldenJetPair4.numerator_identity a q ha) h2 hj

theorem root5 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial false).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleGoldenQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p5 a q h w = 0) :
    (FiniteTriangleGoldenExactAngular.g5 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleGoldenExactAngular.g5 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleGoldenJetPair5.recorded := by
    rw [FiniteTriangleGoldenExactAngular.g5, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair24 _ _ _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((16658371892536934400000000 : ℤ) : K) ≠ 0) hb (FiniteTriangleGoldenJetPair5.numerator_identity a q ha) h2 hj

end SaariVerification.FiniteTriangleGoldenRecordedJet
