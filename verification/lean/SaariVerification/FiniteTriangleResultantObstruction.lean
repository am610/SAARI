import SaariVerification.FiniteTrianglePotentialPolynomials
import SaariVerification.PolynomialSylvesterWeightedDegree
import SaariVerification.PolynomialSylvesterCoprime

namespace SaariVerification.TriangleExteriorPolynomialData

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Eliminate the angular value using the degree-two potential jet
and another fixed even jet. -/
noncomputable def angularResultant (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) : R[X] :=
  (polynomialSylvesterMatrix (P.potentialPolynomial C 2) (P.potentialPolynomial C j) 2 j).det

/-- Eliminate the scale using the fourth and sixth angular resultants. -/
noncomputable def resultantObstruction (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) : R :=
  (polynomialSylvesterMatrix (P.angularResultant C 4) (P.angularResultant C 6) 14 20).det

theorem angularResultant_four_degree (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) :
    (P.angularResultant C 4).natDegree ≤ 14 := by
  apply polynomialSylvester_det_natDegree_le_of_total_degree (dp := 3) (dq := 5)
  · exact potentialPolynomial_totalDegree_le C P 2 (by decide)
  · exact potentialPolynomial_totalDegree_le C P 4 (by decide)
  · decide

theorem angularResultant_six_degree (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) :
    (P.angularResultant C 6).natDegree ≤ 20 := by
  apply polynomialSylvester_det_natDegree_le_of_total_degree (dp := 3) (dq := 7)
  · exact potentialPolynomial_totalDegree_le C P 2 (by decide)
  · exact potentialPolynomial_totalDegree_le C P 6 (by decide)
  · decide

/-- A common admissible jet seed annihilates the two-stage resultant. -/
theorem resultantObstruction_eq_zero_of_jet_equations {K : Type*} [Field K]
    (f : R →+* K) (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (h : Kˣ) (ℓ : K)
    (hJets : ∀ j : ℕ, j = 2 ∨ j = 4 ∨ j = 6 →
      (TriangleJetCoefficients.calculateWith (C.map f) (evaluatedSeed f h ℓ C P) (j + 1)).potentialCoeff j = 0) :
    f (P.resultantObstruction C) = 0 := by
  let g := Polynomial.eval₂RingHom f (h : K)
  have hPoly (j : ℕ) (he : j = 2 ∨ j = 4 ∨ j = 6) :
      (P.potentialPolynomial C j).eval₂ g ℓ = 0 := by
    have hj : j % 2 = 0 := by rcases he with h | h | h <;> rw [h]
    rw [potentialPolynomial_eval₂ f h ℓ C P j hj, hJets j he, mul_zero]
  have hAng (j : ℕ) (hj : j = 4 ∨ j = 6) : (P.angularResultant C j).eval₂ f (h : K) = 0 :=
    polynomialSylvester_map_det_eq_zero_of_common_root g (P.potentialPolynomial C 2)
      (P.potentialPolynomial C j) 2 j (by omega)
      (potentialPolynomial_angularDegree_le C P 2) (potentialPolynomial_angularDegree_le C P j) ℓ
      (hPoly 2 (Or.inl rfl)) (hPoly j (Or.inr hj))
  exact polynomialSylvester_map_det_eq_zero_of_common_root f (P.angularResultant C 4) (P.angularResultant C 6)
    14 20 (by decide) (angularResultant_four_degree C P) (angularResultant_six_degree C P) (h : K)
    (hAng 4 (Or.inl rfl)) (hAng 6 (Or.inr rfl))

private theorem mappedResultant_ne_zero {K : Type*} [Field K]
    (f : R →+* K) (p q : R[X]) (m n : ℕ)
    (hm : (p.map f).natDegree = m) (hp : p.map f ≠ 0) (hq : (q.map f).natDegree ≤ n)
    (h : IsCoprime (p.map f) (q.map f)) :
    f (polynomialSylvesterMatrix p q m n).det ≠ 0 := by
  rw [f.map_det, polynomialSylvesterMatrix_map, ← hm]
  exact polynomialSylvester_det_ne_zero_of_isCoprime_of_right_degree_le _ _ _ hp hq h

/-- A coprime residue check with the fourth resultant's leading degree
preserved proves that the obstruction is nonzero at that specialization. -/
theorem resultantObstruction_ne_zero_of_coprime {K : Type*} [Field K]
    (f : R →+* K) (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (hDegree : ((P.angularResultant C 4).map f).natDegree = 14)
    (hCoprime : IsCoprime ((P.angularResultant C 4).map f) ((P.angularResultant C 6).map f)) :
    f (P.resultantObstruction C) ≠ 0 := by
  have h₀ : (P.angularResultant C 4).map f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hDegree
    omega
  unfold resultantObstruction
  exact mappedResultant_ne_zero f (P.angularResultant C 4) (P.angularResultant C 6) 14 20 hDegree h₀
    (natDegree_map_le.trans (angularResultant_six_degree C P)) hCoprime

end SaariVerification.TriangleExteriorPolynomialData
