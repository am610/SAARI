import SaariVerification.FiniteTriangleScaleDegree
import SaariVerification.FiniteTriangleIndependentExactAngular5Row0
import SaariVerification.FiniteTriangleIndependentExactAngular5Row1
import SaariVerification.FiniteTriangleIndependentExactAngular5Row2
import SaariVerification.FiniteTriangleIndependentExactAngular5Row3
import SaariVerification.FiniteTriangleIndependentExactAngular5Row4
import SaariVerification.FiniteTriangleIndependentExactAngular5Row5
import SaariVerification.FiniteTriangleIndependentExactAngular5Row6
import SaariVerification.FiniteTriangleIndependentExactAngular5Row7
import SaariVerification.FiniteTriangleIndependentExactAngular5Row8
import SaariVerification.FiniteTriangleIndependentExactAngular5Row9
import SaariVerification.FiniteTriangleIndependentExactAngular5Row10
import SaariVerification.FiniteTriangleIndependentExactAngular5Row11
import SaariVerification.FiniteTriangleIndependentExactAngular5Row12
import SaariVerification.FiniteTriangleIndependentExactAngular5Row13
import SaariVerification.FiniteTriangleIndependentExactAngular5Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

noncomputable def g5 {R : Type*} [CommRing R] (a : R) : R[X][X] :=
  polynomialOfCoefficients [triangleAngularExactRow a row5_0,
    triangleAngularExactRow a row5_1,
    triangleAngularExactRow a row5_2,
    triangleAngularExactRow a row5_3,
    triangleAngularExactRow a row5_4,
    triangleAngularExactRow a row5_5,
    triangleAngularExactRow a row5_6,
    triangleAngularExactRow a row5_7,
    triangleAngularExactRow a row5_8,
    triangleAngularExactRow a row5_9,
    triangleAngularExactRow a row5_10,
    triangleAngularExactRow a row5_11,
    triangleAngularExactRow a row5_12,
    triangleAngularExactRow a row5_13,
    triangleAngularExactRow a row5_14]

theorem g5_degree {R : Type*} [CommRing R] (a : R) : (g5 a).natDegree ≤ 14 :=
  natDegree_polynomialOfCoefficients_le _ 14 le_rfl

theorem g5_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (g5 a).map (mapRingHom f) = g5 (f a) := by
  simp only [g5, map_polynomialOfCoefficients, List.map_cons, List.map_nil, coe_mapRingHom,
    triangleAngularExactRow_map]

theorem g5_residue : g5 (100 : ZMod 113) = FiniteTriangleIndependentScaleReplay5.pair0.reduce 113 := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 14
  · rw [g5, coeff_polynomialOfCoefficients]
    interval_cases n
    · exact row5_0_residue
    · exact row5_1_residue
    · exact row5_2_residue
    · exact row5_3_residue
    · exact row5_4_residue
    · exact row5_5_residue
    · exact row5_6_residue
    · exact row5_7_residue
    · exact row5_8_residue
    · exact row5_9_residue
    · exact row5_10_residue
    · exact row5_11_residue
    · exact row5_12_residue
    · exact row5_13_residue
    · exact row5_14_residue
  · have hb : (FiniteTriangleIndependentScaleReplay5.pair0.reduce 113).natDegree ≤ 14 :=
      (reduce_natDegree_le _ _).trans (by decide)
    rw [coeff_eq_zero_of_natDegree_lt ((g5_degree _).trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge hn))]

end SaariVerification.FiniteTriangleIndependentExactAngular
