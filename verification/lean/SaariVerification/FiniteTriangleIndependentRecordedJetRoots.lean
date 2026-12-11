import SaariVerification.FiniteTriangleRecordedJetInputs
import SaariVerification.FiniteTriangleIndependentQuadraticInput
import SaariVerification.FiniteTriangleIndependentQuadraticInputBoundaryNonzero
import SaariVerification.FiniteTriangleIndependentJetPair4
import SaariVerification.FiniteTriangleIndependentJetPair5

namespace SaariVerification.FiniteTriangleIndependentRecordedJet

open Polynomial

theorem root3 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleIndependentQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p3 a q h w = 0) :
    (FiniteTriangleIndependentExactAngular.g3 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleIndependentExactAngular.g3 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentQuadraticInput.recorded := by
    rw [FiniteTriangleIndependentExactAngular.g3, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair22 _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((4407984230400 : ℤ) : K) ≠ 0) hb (FiniteTriangleIndependentQuadraticInput.numerator_identity a q ha) h2 hj

theorem root4 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleIndependentQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p4 a q h w = 0) :
    (FiniteTriangleIndependentExactAngular.g4 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleIndependentExactAngular.g4 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair4.recorded := by
    rw [FiniteTriangleIndependentExactAngular.g4, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair24 _ _ _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((7346342004608788070400000000 : ℤ) : K) ≠ 0) hb (FiniteTriangleIndependentJetPair4.numerator_identity a q ha) h2 hj

theorem root5 {K : Type*} [Field K] [CharZero K] (a q h w : K)
    (ha : (triangleTerminalProfilePolynomial true).eval₂ (Int.castRingHom K) a = 0)
    (hb : (triangleAngularExactRow a FiniteTriangleIndependentQuadraticInput.boundaryRows).eval q ≠ 0)
    (h2 : p2 a q h w = 0) (hj : p5 a q h w = 0) :
    (FiniteTriangleIndependentExactAngular.g5 a).eval₂ (evalRingHom q) h = 0 := by
  have hmap : (FiniteTriangleIndependentExactAngular.g5 a).map (evalRingHom q) =
      QuadraticJetReplay.scalePolynomial a q FiniteTriangleIndependentJetPair5.recorded := by
    rw [FiniteTriangleIndependentExactAngular.g5, map_polynomialOfCoefficients]
    rfl
  rw [← eval_map, hmap]
  exact NumeratorVanishing.pair24 _ _ _ _ _ _ _ _ _ _ _ _ h w
    (by norm_num : ((1349328123295491686400000000 : ℤ) : K) ≠ 0) hb (FiniteTriangleIndependentJetPair5.numerator_identity a q ha) h2 hj

end SaariVerification.FiniteTriangleIndependentRecordedJet
