import SaariVerification.FiniteTriangleScaleDegree
import SaariVerification.FiniteTriangleSaturatedResultants
import Mathlib.Algebra.Polynomial.Div

namespace SaariVerification

open Polynomial

/-- The terminal scale quotient is defined by monic division, so its
full characteristic-zero coefficient list need not be stored. -/
noncomputable def finiteTriangleScaleQuotient {R : Type*} [CommRing R]
    (A B : R[X][X]) (d : R[X]) : R[X] :=
  (polynomialSylvesterMatrix A B 8 14).det /ₘ d

theorem finiteTriangleScaleQuotient_factor {R : Type*} [CommRing R]
    (A B : R[X][X]) (d : R[X]) (hd : d.Monic)
    (hDvd : d ∣ (polynomialSylvesterMatrix A B 8 14).det) :
    (polynomialSylvesterMatrix A B 8 14).det = d * finiteTriangleScaleQuotient A B d := by
  obtain ⟨v, hv⟩ := hDvd
  unfold finiteTriangleScaleQuotient
  rw [hv, mul_divByMonic_cancel_left _ hd]

/-- A checked modular determinant identity specifies the image of
the exact quotient under any reduction that preserves monicity. -/
theorem finiteTriangleScaleQuotient_map_of_residue_identity {R F : Type*} [CommRing R] [CommRing F]
    (red : R →+* F) (A B : R[X][X]) (d : R[X]) (hd : d.Monic) (w : F[X])
    (hResidue : (polynomialSylvesterMatrix (A.map (Polynomial.mapRingHom red))
      (B.map (Polynomial.mapRingHom red)) 8 14).det = d.map red * w) :
    (finiteTriangleScaleQuotient A B d).map red = w := by
  unfold finiteTriangleScaleQuotient
  have hm : (polynomialSylvesterMatrix A B 8 14).det.map red =
      (polynomialSylvesterMatrix (A.map (Polynomial.mapRingHom red))
        (B.map (Polynomial.mapRingHom red)) 8 14).det := by
    change Polynomial.mapRingHom red (polynomialSylvesterMatrix A B 8 14).det = _
    rw [RingHom.map_det, polynomialSylvesterMatrix_map]
  rw [map_divByMonic red hd, hm, hResidue, mul_divByMonic_cancel_left _ (hd.map red)]

theorem finiteTriangleScaleQuotient_left_natDegree_le {R : Type*} [CommRing R] [IsDomain R]
    (A B : R[X][X]) (d : R[X]) (hd : d.Monic) (hDegree : d.natDegree = 916)
    (hA : ∀ i, (A.coeff i).natDegree ≤ angularThreeDegrees i)
    (hB : ∀ i, (B.coeff i).natDegree ≤ angularFourDegrees i)
    (hDvd : d ∣ (polynomialSylvesterMatrix A B 8 14).det) :
    (finiteTriangleScaleQuotient A B d).natDegree ≤ 2304 :=
  finite_triangle_left_quotient_natDegree_le A B d _ hA hB hDegree
    (finiteTriangleScaleQuotient_factor A B d hd hDvd)

end SaariVerification
