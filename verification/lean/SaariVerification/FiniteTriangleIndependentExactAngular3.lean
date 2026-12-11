import SaariVerification.FiniteTriangleScaleDegree
import SaariVerification.FiniteTriangleIndependentExactAngular3Row0
import SaariVerification.FiniteTriangleIndependentExactAngular3Row1
import SaariVerification.FiniteTriangleIndependentExactAngular3Row2
import SaariVerification.FiniteTriangleIndependentExactAngular3Row3
import SaariVerification.FiniteTriangleIndependentExactAngular3Row4
import SaariVerification.FiniteTriangleIndependentExactAngular3Row5
import SaariVerification.FiniteTriangleIndependentExactAngular3Row6
import SaariVerification.FiniteTriangleIndependentExactAngular3Row7
import SaariVerification.FiniteTriangleIndependentExactAngular3Row8

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

noncomputable def g3 {R : Type*} [CommRing R] (a : R) : R[X][X] :=
  polynomialOfCoefficients [triangleAngularExactRow a row3_0,
    triangleAngularExactRow a row3_1,
    triangleAngularExactRow a row3_2,
    triangleAngularExactRow a row3_3,
    triangleAngularExactRow a row3_4,
    triangleAngularExactRow a row3_5,
    triangleAngularExactRow a row3_6,
    triangleAngularExactRow a row3_7,
    triangleAngularExactRow a row3_8]

theorem g3_degree {R : Type*} [CommRing R] (a : R) : (g3 a).natDegree ≤ 8 :=
  natDegree_polynomialOfCoefficients_le _ 8 le_rfl

theorem g3_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (g3 a).map (mapRingHom f) = g3 (f a) := by
  simp only [g3, map_polynomialOfCoefficients, List.map_cons, List.map_nil, coe_mapRingHom,
    triangleAngularExactRow_map]

theorem g3_residue : g3 (100 : ZMod 113) = FiniteTriangleIndependentScaleReplay4.pair1.reduce 113 := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 8
  · rw [g3, coeff_polynomialOfCoefficients]
    interval_cases n
    · exact row3_0_residue
    · exact row3_1_residue
    · exact row3_2_residue
    · exact row3_3_residue
    · exact row3_4_residue
    · exact row3_5_residue
    · exact row3_6_residue
    · exact row3_7_residue
    · exact row3_8_residue
  · have hb : (FiniteTriangleIndependentScaleReplay4.pair1.reduce 113).natDegree ≤ 8 :=
      (reduce_natDegree_le _ _).trans (by decide)
    rw [coeff_eq_zero_of_natDegree_lt ((g3_degree _).trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge hn))]

theorem g3_slope_degree {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    ((g3 a).coeff n).natDegree ≤ angularThreeDegrees n := by
  by_cases hn : n ≤ 8
  · rw [g3, coeff_polynomialOfCoefficients]
    interval_cases n
    · exact row3_0_degree a
    · exact row3_1_degree a
    · exact row3_2_degree a
    · exact row3_3_degree a
    · exact row3_4_degree a
    · exact row3_5_degree a
    · exact row3_6_degree a
    · exact row3_7_degree a
    · exact row3_8_degree a
  · rw [coeff_eq_zero_of_natDegree_lt ((g3_degree a).trans_lt (lt_of_not_ge hn)), natDegree_zero]
    exact Nat.zero_le _

end SaariVerification.FiniteTriangleIndependentExactAngular
