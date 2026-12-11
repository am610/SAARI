import SaariVerification.FiniteTriangleBoundaryResidues
import SaariVerification.FiniteTriangleScaleQuotient

namespace SaariVerification

open Polynomial
open scoped BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 6500000

/-- The integral boundary product used before mapping to either the
profile field or the residue field. -/
noncomputable def triangleIntegralScaleBoundary {R : Type*} [CommRing R] (t z : R) : R[X] :=
  ∏ i : Fin 7, finiteTriangleScaleBoundaryFactor t z i ^ finiteTriangleScaleBoundaryExponent i

theorem triangleIntegralScaleBoundary_map {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (t z : R) :
    (triangleIntegralScaleBoundary t z).map f = finiteTriangleScaleBoundary (f t) (f z) := by
  rw [finiteTriangleScaleBoundary_eq_prod]
  simp [triangleIntegralScaleBoundary, Polynomial.map_prod, Polynomial.map_pow, finiteTriangleBoundaryFactor_map]

theorem triangleIntegralScaleBoundary_monic {R : Type*} [CommRing R] [Nontrivial R] (t z : R) :
    (triangleIntegralScaleBoundary t z).Monic := by
  apply monic_prod_of_monic
  intro i _
  apply Monic.pow
  apply monic_of_natDegree_le_of_coeff_eq_one (finiteTriangleBoundaryFactorDegree i)
    (finiteTriangleBoundaryFactor_natDegree t z i).le
  rw [← polynomialOfCoefficients_boundaryFactor, coeff_polynomialOfCoefficients]
  fin_cases i <;> rfl

-- Use the polynomial ring instances over a commutative ring throughout.
-- The field-specific Euclidean-domain instance is another path to the same operations.
attribute [local instance 2000] CommRing.toCommSemiring CommSemiring.toSemiring
attribute [local instance 2000] Polynomial.commRing
attribute [local irreducible] Matrix.detRowAlternating polynomialSylvesterMatrix finiteTriangleScaleBoundary

/-- Common zeros of the three angular eliminants are excluded away from the
boundary by the two modular scale determinants. Only the left quotient
requires a sharp degree bound. -/
theorem finiteTriangle_angular_no_common_zero_of_divisibility {R F K : Type*}
    [CommRing R] [IsDomain R] [Field F] [Field K]
    (red : R →+* F) (f : R →+* K) (hf : Function.Injective f)
    (t z : R) (G : Fin 3 → R[X][X]) (W : Fin 2 → F[X])
    (hDeg : ∀ i, (G i).natDegree ≤ triangleAngularScaleDegree i)
    (hThree : ∀ n, ((G 0).coeff n).natDegree ≤ angularThreeDegrees n)
    (hFour : ∀ n, ((G 1).coeff n).natDegree ≤ angularFourDegrees n)
    (hDiv : ∀ j : Fin 2, triangleIntegralScaleBoundary t z ∣
      (polynomialSylvesterMatrix (G 0) (G j.succ) 8 14).det)
    (hResidue : ∀ j : Fin 2,
      (polynomialSylvesterMatrix ((G 0).map (mapRingHom red))
        ((G j.succ).map (mapRingHom red)) 8 14).det =
          finiteTriangleScaleBoundary (red t) (red z) * W j)
    (hLeft : (W 0).natDegree = 2304) (hCoprime : IsCoprime (W 0) (W 1))
    (q h : K) (hBoundary : (finiteTriangleScaleBoundary (f t) (f z)).eval q ≠ 0)
    (hRoots : ∀ i, (G i).eval₂ (eval₂RingHom f q) h = 0) : False := by
  let d := triangleIntegralScaleBoundary t z
  have hd : d.Monic := triangleIntegralScaleBoundary_monic t z
  let Q (j : Fin 2) := finiteTriangleScaleQuotient (G 0) (G j.succ) d
  have hQ (j : Fin 2) : (Q j).map red = W j := by
    apply finiteTriangleScaleQuotient_map_of_residue_identity red (G 0) (G j.succ) d hd
    rw [show d.map red = _ from triangleIntegralScaleBoundary_map red t z]
    with_reducible exact hResidue j
  have hdDegree : d.natDegree = 916 := by
    rw [← natDegree_map_eq_of_injective hf, show d.map f = _ from triangleIntegralScaleBoundary_map f t z]
    exact finiteTriangleScaleBoundary_natDegree _ _
  have hBound : (Q 0).natDegree ≤ 2304 :=
    finiteTriangleScaleQuotient_left_natDegree_le _ _ d hd hdDegree hThree hFour (hDiv 0)
  have hVanish (j : Fin 2) : (Q j).eval₂ f q = 0 := by
    have hG0 : (G 0).natDegree ≤ 8 := hDeg 0
    have hGj : (G j.succ).natDegree ≤ 14 := by fin_cases j <;> exact hDeg _
    have hz := polynomialSylvester_map_det_eq_zero_of_common_root (eval₂RingHom f q)
      (G 0) (G j.succ) 8 14 (by decide) hG0 hGj h (hRoots 0) (hRoots j.succ)
    rw [finiteTriangleScaleQuotient_factor _ _ d hd (hDiv j), map_mul] at hz
    apply (mul_eq_zero.mp hz).resolve_left
    change d.eval₂ f q ≠ 0
    rwa [← eval_map, show d.map f = _ from triangleIntegralScaleBoundary_map f t z]
  apply no_common_root_of_coprime_reduction_of_left_degree red f hf (Q 0) (Q 1)
    2304 (Q 1).natDegree (by omega) hBound le_rfl _ _ _ q (hVanish 0) (hVanish 1)
  · rwa [hQ]
  · rw [hQ]
    intro hz
    rw [hz, natDegree_zero] at hLeft
    contradiction
  · rwa [hQ, hQ]

end SaariVerification
