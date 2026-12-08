import SaariVerification.FiniteTriangleScaleDegree
import SaariVerification.FiniteTriangleIndependentExactAngular4Row0
import SaariVerification.FiniteTriangleIndependentExactAngular4Row1
import SaariVerification.FiniteTriangleIndependentExactAngular4Row2
import SaariVerification.FiniteTriangleIndependentExactAngular4Row3
import SaariVerification.FiniteTriangleIndependentExactAngular4Row4
import SaariVerification.FiniteTriangleIndependentExactAngular4Row5
import SaariVerification.FiniteTriangleIndependentExactAngular4Row6
import SaariVerification.FiniteTriangleIndependentExactAngular4Row7
import SaariVerification.FiniteTriangleIndependentExactAngular4Row8
import SaariVerification.FiniteTriangleIndependentExactAngular4Row9
import SaariVerification.FiniteTriangleIndependentExactAngular4Row10
import SaariVerification.FiniteTriangleIndependentExactAngular4Row11
import SaariVerification.FiniteTriangleIndependentExactAngular4Row12
import SaariVerification.FiniteTriangleIndependentExactAngular4Row13
import SaariVerification.FiniteTriangleIndependentExactAngular4Row14

namespace SaariVerification.FiniteTriangleIndependentExactAngular

open Polynomial BivariateIdentityExpr

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

noncomputable def g4 {R : Type*} [CommRing R] (a : R) : R[X][X] :=
  polynomialOfCoefficients [triangleAngularExactRow a row4_0,
    triangleAngularExactRow a row4_1,
    triangleAngularExactRow a row4_2,
    triangleAngularExactRow a row4_3,
    triangleAngularExactRow a row4_4,
    triangleAngularExactRow a row4_5,
    triangleAngularExactRow a row4_6,
    triangleAngularExactRow a row4_7,
    triangleAngularExactRow a row4_8,
    triangleAngularExactRow a row4_9,
    triangleAngularExactRow a row4_10,
    triangleAngularExactRow a row4_11,
    triangleAngularExactRow a row4_12,
    triangleAngularExactRow a row4_13,
    triangleAngularExactRow a row4_14]

theorem g4_degree {R : Type*} [CommRing R] (a : R) : (g4 a).natDegree ≤ 14 :=
  natDegree_polynomialOfCoefficients_le _ 14 le_rfl

theorem g4_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (g4 a).map (mapRingHom f) = g4 (f a) := by
  simp only [g4, map_polynomialOfCoefficients, List.map_cons, List.map_nil, coe_mapRingHom,
    triangleAngularExactRow_map]

theorem g4_residue : g4 (100 : ZMod 113) = FiniteTriangleIndependentScaleReplay4.pair0.reduce 113 := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 14
  · rw [g4, coeff_polynomialOfCoefficients]
    interval_cases n
    · exact row4_0_residue
    · exact row4_1_residue
    · exact row4_2_residue
    · exact row4_3_residue
    · exact row4_4_residue
    · exact row4_5_residue
    · exact row4_6_residue
    · exact row4_7_residue
    · exact row4_8_residue
    · exact row4_9_residue
    · exact row4_10_residue
    · exact row4_11_residue
    · exact row4_12_residue
    · exact row4_13_residue
    · exact row4_14_residue
  · have hb : (FiniteTriangleIndependentScaleReplay4.pair0.reduce 113).natDegree ≤ 14 :=
      (reduce_natDegree_le _ _).trans (by decide)
    rw [coeff_eq_zero_of_natDegree_lt ((g4_degree _).trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge hn))]

theorem g4_slope_degree {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    ((g4 a).coeff n).natDegree ≤ angularFourDegrees n := by
  by_cases hn : n ≤ 14
  · rw [g4, coeff_polynomialOfCoefficients]
    interval_cases n
    · exact row4_0_degree a
    · exact row4_1_degree a
    · exact row4_2_degree a
    · exact row4_3_degree a
    · exact row4_4_degree a
    · exact row4_5_degree a
    · exact row4_6_degree a
    · exact row4_7_degree a
    · exact row4_8_degree a
    · exact row4_9_degree a
    · exact row4_10_degree a
    · exact row4_11_degree a
    · exact row4_12_degree a
    · exact row4_13_degree a
    · exact row4_14_degree a
  · rw [coeff_eq_zero_of_natDegree_lt ((g4_degree a).trans_lt (lt_of_not_ge hn)), natDegree_zero]
    exact Nat.zero_le _

end SaariVerification.FiniteTriangleIndependentExactAngular
