import SaariVerification.PolynomialSylvesterValuation
import SaariVerification.FiniteTriangleMonicBoundary

namespace SaariVerification

open Polynomial
open scoped BigOperators

/-- Each factor is monic in the slope variable. -/
noncomputable def finiteTriangleScaleBoundaryFactor {K : Type*} [CommRing K] (t z : K) : Fin 7 → K[X] :=
  ![X, X - 1, X - C t, X ^ 2 - C t, X ^ 2 - 2 * X + C t, X ^ 2 - C (2 * t) * X + C t,
    X ^ 4 - C (4 * z) * X ^ 3 + C (-2 * t + 4 * z * (1 + t)) * X ^ 2 -
      C (4 * z * t) * X + C (t ^ 2)]

def finiteTriangleScaleBoundaryExponent (i : Fin 7) : ℕ :=
  #[24, 24, 16, 144, 136, 136, 5][i.val]

theorem finiteTriangleScaleBoundary_eq_prod {K : Type*} [Field K] (t z : K) :
    finiteTriangleScaleBoundary t z =
      ∏ i, finiteTriangleScaleBoundaryFactor t z i ^ finiteTriangleScaleBoundaryExponent i := by
  simp [finiteTriangleScaleBoundary, finiteTriangleScaleBoundaryFactor, finiteTriangleScaleBoundaryExponent,
    Fin.prod_univ_succ, mul_assoc]

/-- The three angular quotients have scale degrees 8, 14 and 14. -/
def triangleAngularScaleDegree (i : Fin 3) : ℕ :=
  #[8, 14, 14][i.val]

/-- Lower bounds on divisibility of each angular coefficient by a
monic boundary factor, in scale coefficient order. -/
def triangleAngularBoundaryOrder (independent : Bool) (factor : Fin 7) (angular : Fin 3) (n : ℕ) : ℕ :=
  let data :=
    #[#[#[#[2, 1, 0, 3, 2, 1, 4, 3, 2],
      #[4, 2, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4],
      #[2, 1, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4]],
    #[#[2, 1, 0, 3, 2, 1, 4, 3, 2],
      #[4, 2, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4],
      #[2, 1, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4]],
    #[#[6, 3, 0, 4, 2, 0, 4, 2, 0],
      #[8, 6, 4, 2, 0, 4, 2, 6, 4, 2, 6, 4, 8, 6, 4],
      #[8, 5, 2, 1, 0, 2, 1, 4, 2, 1, 4, 2, 6, 4, 2]],
    #[#[12, 8, 4, 2, 0, 2, 4, 10, 16],
      #[24, 20, 16, 13, 10, 7, 4, 2, 0, 2, 4, 6, 8, 16, 24],
      #[24, 20, 16, 12, 8, 6, 4, 2, 0, 2, 4, 6, 8, 18, 28]],
    #[#[8, 5, 2, 1, 0, 3, 6, 13, 20],
      #[16, 13, 10, 8, 6, 4, 2, 1, 0, 3, 6, 9, 12, 21, 30],
      #[16, 13, 10, 7, 4, 3, 2, 1, 0, 3, 6, 9, 12, 23, 34]],
    #[#[8, 5, 2, 1, 0, 3, 6, 13, 20],
      #[16, 13, 10, 8, 6, 4, 2, 1, 0, 3, 6, 9, 12, 21, 30],
      #[16, 13, 10, 7, 4, 3, 2, 1, 0, 3, 6, 9, 12, 23, 34]],
    #[#[0, 0, 0, 0, 0, 0, 1, 1, 1],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2]]],
  #[#[#[2, 1, 0, 3, 2, 1, 4, 3, 2],
      #[4, 2, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4],
      #[2, 1, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4]],
    #[#[2, 1, 0, 3, 2, 1, 4, 3, 2],
      #[4, 2, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4],
      #[2, 1, 0, 0, 0, 1, 1, 3, 2, 2, 4, 3, 6, 5, 4]],
    #[#[4, 2, 0, 4, 2, 0, 4, 2, 0],
      #[8, 6, 4, 2, 0, 4, 2, 6, 4, 2, 6, 4, 8, 6, 4],
      #[8, 6, 4, 2, 0, 4, 2, 6, 4, 2, 6, 4, 8, 6, 4]],
    #[#[12, 8, 4, 2, 0, 2, 4, 10, 16],
      #[24, 20, 16, 13, 10, 7, 4, 2, 0, 2, 4, 6, 8, 16, 24],
      #[24, 20, 16, 12, 8, 6, 4, 2, 0, 2, 4, 6, 8, 18, 28]],
    #[#[8, 5, 2, 1, 0, 3, 6, 13, 20],
      #[16, 13, 10, 8, 6, 4, 2, 1, 0, 3, 6, 9, 12, 21, 30],
      #[16, 13, 10, 7, 4, 3, 2, 1, 0, 3, 6, 9, 12, 23, 34]],
    #[#[8, 5, 2, 1, 0, 3, 6, 13, 20],
      #[16, 13, 10, 8, 6, 4, 2, 1, 0, 3, 6, 9, 12, 21, 30],
      #[16, 13, 10, 7, 4, 3, 2, 1, 0, 3, 6, 9, 12, 23, 34]],
    #[#[0, 0, 0, 0, 0, 0, 1, 1, 1],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2]]]]
  let rows := (data[independent.toNat]?.getD #[])[factor.val]?.getD #[]
  (rows[angular.val]?.getD #[])[n]?.getD 1000

private def rowWeight (independent : Bool) (factor : Fin 7) (right : Fin 2) (i : Fin 22) : ℕ :=
  let data :=
    #[#[#[#[2, 3, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3],
      #[3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3]],
    #[#[2, 3, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3],
      #[3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3]],
    #[#[4, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10],
      #[6, 9, 10, 11, 9, 10, 8, 9, 10, 8, 9, 7, 8, 9, 8, 11, 9, 10, 11, 9, 10, 11]],
    #[#[12, 16, 19, 22, 25, 28, 30, 32, 30, 28, 26, 24, 22, 16, 24, 28, 30, 32, 30, 28, 26, 20],
      #[12, 16, 20, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 16, 24, 28, 30, 32, 30, 28, 26, 20]],
    #[#[23, 26, 29, 31, 33, 35, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26],
      #[23, 26, 29, 32, 35, 36, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26]],
    #[#[23, 26, 29, 31, 33, 35, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26],
      #[23, 26, 29, 32, 35, 36, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26]],
    #[#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1],
      #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1]]],
  #[#[#[2, 3, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3],
      #[3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3]],
    #[#[2, 3, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3],
      #[3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 3, 4, 5, 4, 4, 4, 3, 3]],
    #[#[4, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10],
      #[4, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10]],
    #[#[12, 16, 19, 22, 25, 28, 30, 32, 30, 28, 26, 24, 22, 16, 24, 28, 30, 32, 30, 28, 26, 20],
      #[12, 16, 20, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 16, 24, 28, 30, 32, 30, 28, 26, 20]],
    #[#[23, 26, 29, 31, 33, 35, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26],
      #[23, 26, 29, 32, 35, 36, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26]],
    #[#[23, 26, 29, 31, 33, 35, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26],
      #[23, 26, 29, 32, 35, 36, 37, 38, 39, 36, 33, 30, 27, 20, 31, 34, 37, 38, 39, 36, 33, 26]],
    #[#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1],
      #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1]]]]
  let rows := (data[independent.toNat]?.getD #[])[factor.val]?.getD #[]
  (rows[right.val]?.getD #[])[i.val]?.getD 0

private def columnWeight (independent : Bool) (factor : Fin 7) (right : Fin 2) (i : Fin 22) : ℕ :=
  let data :=
    #[#[#[#[0, 1, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[1, 2, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]],
    #[#[0, 1, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[1, 2, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]],
    #[#[0, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6],
      #[0, 3, 6, 9, 10, 11, 9, 10, 11, 9, 10, 11, 9, 10, 8, 9, 10, 8, 9, 7, 8, 9]],
    #[#[0, 4, 8, 12, 15, 18, 21, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 20, 18, 12, 6, 0],
      #[0, 4, 8, 12, 16, 20, 22, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 20, 18, 12, 6, 0]],
    #[#[15, 18, 21, 24, 27, 29, 31, 33, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0],
      #[15, 18, 21, 24, 27, 30, 33, 34, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0]],
    #[#[15, 18, 21, 24, 27, 29, 31, 33, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0],
      #[15, 18, 21, 24, 27, 30, 33, 34, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0]],
    #[#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]]],
  #[#[#[0, 1, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[1, 2, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]],
    #[#[0, 1, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[1, 2, 3, 4, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]],
    #[#[0, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6],
      #[0, 2, 4, 6, 8, 10, 6, 8, 10, 6, 8, 10, 6, 8, 4, 6, 8, 4, 6, 2, 4, 6]],
    #[#[0, 4, 8, 12, 15, 18, 21, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 20, 18, 12, 6, 0],
      #[0, 4, 8, 12, 16, 20, 22, 24, 26, 28, 30, 32, 30, 28, 26, 24, 22, 20, 18, 12, 6, 0]],
    #[#[15, 18, 21, 24, 27, 29, 31, 33, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0],
      #[15, 18, 21, 24, 27, 30, 33, 34, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0]],
    #[#[15, 18, 21, 24, 27, 29, 31, 33, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0],
      #[15, 18, 21, 24, 27, 30, 33, 34, 35, 36, 37, 38, 39, 36, 33, 30, 27, 24, 21, 14, 7, 0]],
    #[#[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0],
      #[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0]]]]
  let rows := (data[independent.toNat]?.getD #[])[factor.val]?.getD #[]
  (rows[right.val]?.getD #[])[i.val]?.getD 0

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8000 in
private theorem boundary_weights (independent : Bool) (factor : Fin 7) (right : Fin 2) :
    ∀ i j : Fin 22,
      (i.val < 14 → i.val ≤ j.val → rowWeight independent factor right i ≤
        triangleAngularBoundaryOrder independent factor 0 (j.val - i.val) + columnWeight independent factor right j) ∧
      (14 ≤ i.val → i.val - 14 ≤ j.val → rowWeight independent factor right i ≤
        triangleAngularBoundaryOrder independent factor right.succ (j.val - (i.val - 14)) +
          columnWeight independent factor right j) := by
  cases independent <;> fin_cases factor <;> fin_cases right <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem boundary_weight_total (independent : Bool) (factor : Fin 7) (right : Fin 2) :
    finiteTriangleScaleBoundaryExponent factor + (∑ j, columnWeight independent factor right j) ≤
      ∑ i, rowWeight independent factor right i := by
  cases independent <;> fin_cases factor <;> fin_cases right <;> decide +kernel

/-- The full boundary divisor follows from the separate coefficient
divisibilities in the angular quotients. -/
theorem finiteTriangleScaleBoundary_dvd_det {K : Type*} [Field K]
    (independent : Bool) (t z : K) (g : Fin 3 → K[X][X]) (right : Fin 2)
    (hDegree : ∀ i, (g i).natDegree ≤ triangleAngularScaleDegree i)
    (hCoprime : Pairwise fun a b => IsCoprime
      (finiteTriangleScaleBoundaryFactor t z a) (finiteTriangleScaleBoundaryFactor t z b))
    (hCoeff : ∀ factor i k, k ≤ triangleAngularScaleDegree i →
      (finiteTriangleScaleBoundaryFactor t z factor) ^ triangleAngularBoundaryOrder independent factor i k ∣
        (g i).coeff k) :
    finiteTriangleScaleBoundary t z ∣ (polynomialSylvesterMatrix (g 0) (g right.succ) 8 14).det := by
  rw [finiteTriangleScaleBoundary_eq_prod]
  apply Fintype.prod_dvd_of_coprime
  · intro a b hab
    exact (hCoprime hab).pow
  · intro factor
    have h (i : Fin 3) (k : ℕ) :
        (finiteTriangleScaleBoundaryFactor t z factor) ^ triangleAngularBoundaryOrder independent factor i k ∣
          (g i).coeff k := by
      by_cases hk : k ≤ triangleAngularScaleDegree i
      · exact hCoeff factor i k hk
      · rw [coeff_eq_zero_of_natDegree_lt ((hDegree i).trans_lt (lt_of_not_ge hk))]
        exact dvd_zero _
    exact pow_dvd_sylvester_of_coefficient_weights (g 0) (g right.succ) 8 14
      (finiteTriangleScaleBoundaryFactor t z factor)
      (triangleAngularBoundaryOrder independent factor 0)
      (triangleAngularBoundaryOrder independent factor right.succ)
      (rowWeight independent factor right) (columnWeight independent factor right) _
      (h 0) (h right.succ) (boundary_weights independent factor right) (boundary_weight_total independent factor right)

end SaariVerification
