import SaariVerification.FiniteTriangleGoldenExactAngular3
import SaariVerification.FiniteTriangleGoldenExactAngular4
import SaariVerification.FiniteTriangleGoldenExactAngular5
import SaariVerification.FiniteTriangleGoldenScaleReplay4
import SaariVerification.FiniteTriangleGoldenScaleReplay5
import SaariVerification.FiniteTriangleGoldenBoundaryResidue
import SaariVerification.FiniteTriangleAngularPairCertificates

namespace SaariVerification.FiniteTriangleGoldenExactAngular

open Polynomial

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩
set_option maxRecDepth 9500
set_option maxHeartbeats 3200000

noncomputable def angular {R : Type*} [CommRing R] (a : R) : Fin 3 → R[X][X] :=
  ![g3 a, g4 a, g5 a]

private theorem angular_degree {R : Type*} [CommRing R] (a : R) (i : Fin 3) :
    (angular a i).natDegree ≤ triangleAngularScaleDegree i := by
  fin_cases i
  · exact g3_degree a
  · exact g4_degree a
  · exact g5_degree a

theorem angular_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) (i : Fin 3) :
    (angular a i).map (mapRingHom f) = angular (f a) i := by
  fin_cases i
  · exact g3_map f a
  · exact g4_map f a
  · exact g5_map f a

private theorem right_g3_residue : g3 (10 : ZMod 89) = FiniteTriangleGoldenScaleReplay5.pair1.reduce 89 :=
  g3_residue.trans (congrArg (fun e : BivariateIdentityExpr => e.reduce 89)
    (show FiniteTriangleGoldenScaleReplay4.pair1 = FiniteTriangleGoldenScaleReplay5.pair1 from rfl))

attribute [local irreducible] g3 g4 g5 Matrix.detRowAlternating polynomialSylvesterMatrix

private noncomputable def quotient : Fin 2 → (ZMod 89)[X] :=
  ![FiniteTriangleGoldenScaleReplay4.scalar FiniteTriangleGoldenFinalCoprime.left,
    FiniteTriangleGoldenScaleReplay5.scalar FiniteTriangleGoldenFinalCoprime.right]

private theorem residue (j : Fin 2) :
    (polynomialSylvesterMatrix (angular (10 : ZMod 89) 0) (angular 10 j.succ) 8 14).det =
      finiteTriangleScaleBoundary 9 33 * quotient j :=
  angular_pair_residues (fun a b : (ZMod 89)[X][X] => (polynomialSylvesterMatrix a b 8 14).det)
    (fun u => finiteTriangleScaleBoundary 9 33 * u) (angular 10)
    (FiniteTriangleGoldenScaleReplay4.pair1.reduce 89) (FiniteTriangleGoldenScaleReplay4.pair0.reduce 89)
    (FiniteTriangleGoldenScaleReplay5.pair1.reduce 89) (FiniteTriangleGoldenScaleReplay5.pair0.reduce 89)
    (FiniteTriangleGoldenScaleReplay4.scalar FiniteTriangleGoldenFinalCoprime.left)
    (FiniteTriangleGoldenScaleReplay5.scalar FiniteTriangleGoldenFinalCoprime.right)
    g3_residue g4_residue right_g3_residue g5_residue
    FiniteTriangleGoldenScaleReplay4.modular_scale_resultant_canonical
    FiniteTriangleGoldenScaleReplay5.modular_scale_resultant_canonical j

private theorem quotient_degree : (quotient 0).natDegree = 2304 :=
  FiniteTriangleGoldenFinalCoprime.left_natDegree

private theorem quotient_coprime : IsCoprime (quotient 0) (quotient 1) :=
  FiniteTriangleGoldenFinalCoprime.coprime

/-- The two modular determinant replays and the Bézout certificate exclude
a common zero of the exact angular polynomials once their boundary orders and
the chart parameters are identified. -/
theorem no_common_root_of_boundary_orders {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (red : R →+* ZMod 89) (f : R →+* K) (hf : Function.Injective f) (α t z : R)
    (hα : red α = 10) (ht : red t = 9) (hz : red z = 33)
    (hCoeff : ∀ a i n, n ≤ triangleAngularScaleDegree i →
      finiteTriangleScaleBoundaryFactor (f t) (f z) a ^ triangleAngularBoundaryOrder false a i n ∣
        (angular (f α) i).coeff n)
    (q h : K) (hD : (finiteTriangleScaleBoundary (f t) (f z)).eval q ≠ 0)
    (hG : ∀ i, (angular α i).eval₂ (eval₂RingHom f q) h = 0) : False := by
  have hp : Pairwise fun a b => IsCoprime (finiteTriangleScaleBoundaryFactor (red t) (red z) a)
      (finiteTriangleScaleBoundaryFactor (red t) (red z) b) := by
    rw [ht, hz]
    exact FiniteTriangleGoldenBoundaryResidue.pairwise_coprime
  apply finiteTriangle_angular_no_common_zero_of_divisibility red f hf t z (angular α) quotient
    (angular_degree α) (g3_slope_degree α) (g4_slope_degree α)
    (finiteTriangle_angular_boundary_dvd red f hf false t z (angular α) (angular (f α))
      (angular_map f α) (angular_degree _) hp hCoeff)
    (angular_pair_specialization red α t z _ _ _ (angular α) angular quotient
      (angular_map red α) hα ht hz residue) quotient_degree quotient_coprime q h hD hG

end SaariVerification.FiniteTriangleGoldenExactAngular
