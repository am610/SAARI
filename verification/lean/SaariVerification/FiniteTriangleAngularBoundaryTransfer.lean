import SaariVerification.FiniteTriangleTerminalScaleTransfer

namespace SaariVerification

open Polynomial

/-- Pull a monic determinant divisor back from the profile field. -/
private theorem pullback_sylvester_divisor {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (A B : R[X][X]) (d : R[X]) (hd : d.Monic)
    (a b : S[X][X]) (e : S[X]) (ha : A.map (mapRingHom f) = a)
    (hb : B.map (mapRingHom f) = b) (he : d.map f = e) (m n : ℕ)
    (h : e ∣ (polynomialSylvesterMatrix a b m n).det) :
    d ∣ (polynomialSylvesterMatrix A B m n).det := by
  apply (Polynomial.map_dvd_map f hf hd).mp
  change d.map f ∣ Polynomial.mapRingHom f (polynomialSylvesterMatrix A B m n).det
  rwa [RingHom.map_det, polynomialSylvesterMatrix_map, ha, hb, he]

attribute [local irreducible] Matrix.detRowAlternating polynomialSylvesterMatrix

/-- Row valuations over an injective field specialization imply divisibility in
the integral coefficient ring. The residue field supplies pairwise coprimality. -/
theorem finiteTriangle_angular_boundary_dvd {R F K : Type*} [CommRing R] [IsDomain R] [Field F] [Field K]
    (red : R →+* F) (f : R →+* K) (hf : Function.Injective f)
    (mode : Bool) (t z : R) (G : Fin 3 → R[X][X])
    (g : Fin 3 → K[X][X]) (hMap : ∀ i, (G i).map (mapRingHom f) = g i)
    (hDegree : ∀ i, (g i).natDegree ≤ triangleAngularScaleDegree i)
    (hFactors : Pairwise fun a b => IsCoprime (finiteTriangleScaleBoundaryFactor (red t) (red z) a)
      (finiteTriangleScaleBoundaryFactor (red t) (red z) b))
    (hCoeff : ∀ a i n, n ≤ triangleAngularScaleDegree i →
      finiteTriangleScaleBoundaryFactor (f t) (f z) a ^ triangleAngularBoundaryOrder mode a i n ∣ (g i).coeff n)
    (j : Fin 2) :
    triangleIntegralScaleBoundary t z ∣ (polynomialSylvesterMatrix (G 0) (G j.succ) 8 14).det := by
  have hp := finiteTriangleBoundaryFactors_isCoprime_of_residue red f hf t z hFactors
  have hv := finiteTriangleScaleBoundary_dvd_det mode (f t) (f z) g j hDegree hp hCoeff
  exact pullback_sylvester_divisor f hf (G 0) (G j.succ) _ (triangleIntegralScaleBoundary_monic t z)
    (g 0) (g j.succ) _ (hMap 0) (hMap j.succ) (triangleIntegralScaleBoundary_map f t z) 8 14 hv

end SaariVerification
