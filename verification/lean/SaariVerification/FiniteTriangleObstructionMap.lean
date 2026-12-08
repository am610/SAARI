import SaariVerification.LaurentPolynomialCoefficientMap
import SaariVerification.FiniteTriangleLocalizedObstruction

namespace SaariVerification.TriangleExteriorPolynomialData

open Polynomial
open scoped LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

private noncomputable def constantEmbedding (R : Type*) [CommRing R] : R →+* R[T;T⁻¹][X] :=
  Polynomial.C.comp LaurentPolynomial.C

private noncomputable def liftedCoefficientMap (f : R →+* S) : R[T;T⁻¹][X] →+* S[T;T⁻¹][X] :=
  Polynomial.mapRingHom (laurentCoefficientMap f)

private theorem liftedCoefficientMap_constant (f : R →+* S) (r : R) :
    liftedCoefficientMap f (constantEmbedding R r) = constantEmbedding S (f r) := by
  change (Polynomial.C (LaurentPolynomial.C r)).map (laurentCoefficientMap f) = Polynomial.C (LaurentPolynomial.C (f r))
  rw [Polynomial.map_C, laurentCoefficientMap_C]

private theorem liftedCoefficientMap_scalars (f : R →+* S) (C : TriangleJetScalars R) :
    (C.map (constantEmbedding R)).map (liftedCoefficientMap f) =
      (C.map f).map (constantEmbedding S) := by
  have h : (fun r => liftedCoefficientMap f (constantEmbedding R r)) = fun r => constantEmbedding S (f r) :=
    funext (liftedCoefficientMap_constant f)
  exact congrArg (fun g => C.map g) h

private theorem liftedCoefficientMap_scale (f : R →+* S) (r : R) (j : ℤ) :
    liftedCoefficientMap f (Polynomial.C (LaurentPolynomial.C r * LaurentPolynomial.T j)) =
      Polynomial.C (LaurentPolynomial.C (f r) * LaurentPolynomial.T j) := by
  change (Polynomial.C (LaurentPolynomial.C r * LaurentPolynomial.T j)).map (laurentCoefficientMap f) = _
  rw [Polynomial.map_C, map_mul, laurentCoefficientMap_C, laurentCoefficientMap_T]

private theorem liftedCoefficientMap_seed (f : R →+* S) (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) :
    (P.polynomialSeed C).map (liftedCoefficientMap f) = (P.mapValues f).polynomialSeed (C.map f) := by
  let e := constantEmbedding R
  let e' := constantEmbedding S
  let F := liftedCoefficientMap f
  have hFun (u : Fin 3 → R) : (F ∘ (e ∘ u)) = e' ∘ (f ∘ u) :=
    funext fun i => liftedCoefficientMap_constant f (u i)
  have hExt : (F ∘ fun i => Polynomial.C (LaurentPolynomial.C (P.exteriorFactor i) * LaurentPolynomial.T (-1))) =
      fun i => Polynomial.C (LaurentPolynomial.C (f (P.exteriorFactor i)) * LaurentPolynomial.T (-1)) :=
    funext fun i => liftedCoefficientMap_scale f (P.exteriorFactor i) (-1)
  have hX : F Polynomial.X = Polynomial.X := Polynomial.map_X _
  unfold polynomialSeed
  change (TriangleJetSeed.ofExteriorWith (C.map e) (e ∘ P.x) (e ∘ P.y) (e ∘ P.innerReciprocal)
    (fun i => Polynomial.C (LaurentPolynomial.C (P.exteriorFactor i) * LaurentPolynomial.T (-1)))
    (e P.a) (Polynomial.C (LaurentPolynomial.C P.bScale * LaurentPolynomial.T 2)) Polynomial.X
    (e P.aInv) (Polynomial.C (LaurentPolynomial.C P.bScaleInv * LaurentPolynomial.T (-2)))
    (e P.pairingInv)).map F = _
  rw [TriangleJetSeed.map_ofExteriorWith, show (C.map e).map F = (C.map f).map e' from liftedCoefficientMap_scalars f C,
    hFun, hFun, hFun, hExt, hX]
  simp only [F, e, liftedCoefficientMap_constant, liftedCoefficientMap_scale, mapValues, Function.comp_apply]
  rfl

private theorem liftedCoefficientMap_potentialLaurent (f : R →+* S) (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    liftedCoefficientMap f (P.potentialLaurent C j) = (P.mapValues f).potentialLaurent (C.map f) j := by
  unfold potentialLaurent
  change liftedCoefficientMap f ((TriangleJetCoefficients.calculateWith
    (C.map (constantEmbedding R)) (P.polynomialSeed C) (j + 1)).potentialCoeff j) = _
  rw [TriangleJetCoefficients.map_potentialCoeff, TriangleJetCoefficients.map_calculateWith,
    liftedCoefficientMap_scalars, liftedCoefficientMap_seed]
  rfl

theorem map_potentialPolynomial (f : R →+* S) (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    (P.potentialPolynomial C j).map (Polynomial.mapRingHom f) =
      (P.mapValues f).potentialPolynomial (C.map f) j := by
  rw [potentialPolynomial, map_clearLaurentPower]
  change clearLaurentPower (j + 1) j (liftedCoefficientMap f (P.potentialLaurent C j)) = _
  rw [liftedCoefficientMap_potentialLaurent]
  rfl

theorem map_angularResultant (f : R →+* S) (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    (P.angularResultant C j).map f = (P.mapValues f).angularResultant (C.map f) j := by
  unfold angularResultant
  change Polynomial.mapRingHom f (polynomialSylvesterMatrix (P.potentialPolynomial C 2)
    (P.potentialPolynomial C j) 2 j).det = _
  rw [RingHom.map_det, polynomialSylvesterMatrix_map, map_potentialPolynomial, map_potentialPolynomial]

/-- The complete obstruction commutes with changing the coefficient ring. -/
theorem map_resultantObstruction (f : R →+* S) (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) :
    f (P.resultantObstruction C) = (P.mapValues f).resultantObstruction (C.map f) := by
  unfold resultantObstruction
  rw [f.map_det, polynomialSylvesterMatrix_map, map_angularResultant, map_angularResultant]

end SaariVerification.TriangleExteriorPolynomialData
