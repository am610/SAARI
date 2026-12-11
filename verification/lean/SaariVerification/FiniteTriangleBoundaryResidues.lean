import SaariVerification.FiniteTriangleScaleBoundaryWeights
import SaariVerification.PackedModularBezout
import SaariVerification.PolynomialCoprimeReduction

namespace SaariVerification

open Polynomial

/-- The boundary factor coefficients, in increasing slope degree. -/
def finiteTriangleBoundaryFactorCoefficients {R : Type*} [CommRing R] (t z : R) : Fin 7 → List R :=
  ![[0, 1], [-1, 1], [-t, 1], [-t, 0, 1], [t, -2, 1], [t, -2 * t, 1],
    [t ^ 2, -4 * z * t, -2 * t + 4 * z * (1 + t), -4 * z, 1]]

theorem polynomialOfCoefficients_boundaryFactor {R : Type*} [CommRing R] (t z : R) (i : Fin 7) :
    polynomialOfCoefficients (finiteTriangleBoundaryFactorCoefficients t z i) =
      finiteTriangleScaleBoundaryFactor t z i := by
  fin_cases i <;> simp [finiteTriangleBoundaryFactorCoefficients, finiteTriangleScaleBoundaryFactor,
    polynomialOfCoefficients, map_ofNat] <;> ring

def finiteTriangleBoundaryFactorDegree (i : Fin 7) : ℕ := ![1, 1, 1, 2, 2, 2, 4] i

theorem finiteTriangleBoundaryFactor_natDegree {R : Type*} [CommRing R] [Nontrivial R] (t z : R) (i : Fin 7) :
    (finiteTriangleScaleBoundaryFactor t z i).natDegree = finiteTriangleBoundaryFactorDegree i := by
  let bs := finiteTriangleBoundaryFactorCoefficients t z i
  let d := finiteTriangleBoundaryFactorDegree i
  have hLen : bs.length ≤ d + 1 := by fin_cases i <;> exact le_rfl
  have hLead : bs.getD d 0 = 1 := by fin_cases i <;> rfl
  rw [← polynomialOfCoefficients_boundaryFactor]
  exact le_antisymm (natDegree_polynomialOfCoefficients_le bs d hLen)
    (le_natDegree_of_ne_zero (by rw [coeff_polynomialOfCoefficients, hLead]; exact one_ne_zero))

theorem finiteTriangleBoundaryFactor_map {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (t z : R) (i : Fin 7) :
    (finiteTriangleScaleBoundaryFactor t z i).map f = finiteTriangleScaleBoundaryFactor (f t) (f z) i := by
  fin_cases i <;> simp [finiteTriangleScaleBoundaryFactor, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_ofNat]

/-- The checked residue factor pairs give the corresponding coprime
boundary factors in the characteristic-zero coefficient field. -/
theorem finiteTriangleBoundaryFactors_isCoprime_of_residue {R F K : Type*}
    [CommRing R] [Nontrivial R] [Field F] [Field K] (red : R →+* F) (f : R →+* K)
    (hf : Function.Injective f) (t z : R)
    (h : Pairwise fun i j : Fin 7 =>
      IsCoprime (finiteTriangleScaleBoundaryFactor (red t) (red z) i)
        (finiteTriangleScaleBoundaryFactor (red t) (red z) j)) :
    Pairwise fun i j : Fin 7 => IsCoprime (finiteTriangleScaleBoundaryFactor (f t) (f z) i)
      (finiteTriangleScaleBoundaryFactor (f t) (f z) j) := by
  intro i j hij
  let p := finiteTriangleScaleBoundaryFactor t z i
  let q := finiteTriangleScaleBoundaryFactor t z j
  have hp := finiteTriangleBoundaryFactor_natDegree t z i
  have hq := finiteTriangleBoundaryFactor_natDegree t z j
  have hpm : (p.map red).natDegree = finiteTriangleBoundaryFactorDegree i := by
    change ((finiteTriangleScaleBoundaryFactor t z i).map red).natDegree = _
    rw [finiteTriangleBoundaryFactor_map, finiteTriangleBoundaryFactor_natDegree]
  have hsz (i : Fin 7) : 0 < finiteTriangleBoundaryFactorDegree i := by fin_cases i <;> decide
  have hp₀ : p.map red ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hpm
    exact (hsz i).ne hpm
  have hPQ : IsCoprime (p.map red) (q.map red) := by
    simpa only [p, q, finiteTriangleBoundaryFactor_map] using h hij
  have hy := isCoprime_of_coprime_reduction_of_left_degree red f hf p q
    (finiteTriangleBoundaryFactorDegree i) (finiteTriangleBoundaryFactorDegree j)
    (by have hi := hsz i; omega) hp.le hq.le hpm hp₀ hPQ
  simpa only [p, q, finiteTriangleBoundaryFactor_map] using hy

end SaariVerification
