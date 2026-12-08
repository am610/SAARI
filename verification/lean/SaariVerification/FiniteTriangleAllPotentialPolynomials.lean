import SaariVerification.FiniteTrianglePotentialPolynomials

namespace SaariVerification.TriangleExteriorPolynomialData

open Polynomial
open scoped LaurentPolynomial

variable {R : Type*} [CommRing R]

private theorem potentialLaurent_bounded_of_components (C : TriangleJetScalars R)
    (P : TriangleExteriorPolynomialData R) (j : ℕ) {l c d u : ℤ}
    (hd : 0 ≤ d) (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (hl : 0 ≤ l) (hAngular : 2 * l - 2 * c ≤ d)
    (hInner : TriangleJetCoefficients.jetLevel d (j + 1) ≤ u)
    (hOuter : -c + TriangleJetCoefficients.jetLevel d j ≤ u) :
    bivariateLaurentBound l c (P.potentialLaurent C j) u := by
  let G := bivariateLaurentFiltration R l c
  let T := TriangleJetCoefficients.calculateWith (C.map (Polynomial.C.comp LaurentPolynomial.C)) (P.polynomialSeed C) (j + 1)
  have h := potentialLaurent_calculation_bounded C P j hd hc hc₂ hc₄ hl hAngular
  change G.bounded (T.potentialCoeff j) u
  unfold TriangleJetCoefficients.potentialCoeff
  exact G.add (G.sum Finset.univ (fun i => T.r i (j + 1)) _ fun i _ => G.mono hInner (h.r i _ le_rfl))
    (G.sum Finset.univ (fun i => T.e i j) _ fun i _ => G.mono hOuter (h.e i _ (Nat.le_succ _)))

/-- The same scale power clears all positive potential coefficients.
The angular degree bound includes the inner coefficient at order `j + 1`. -/
noncomputable def clearedPotential (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    R[X][X] :=
  clearLaurentPower (j + 1) (2 * ((j + 1) / 2)) (P.potentialLaurent C j)

theorem clearedPotential_angularDegree_le (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) : (P.clearedPotential C j).natDegree ≤ 2 * ((j + 1) / 2) :=
  clearLaurentPower_natDegree_le _ _ _

private theorem potentialLaurent_angularBound_all (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) : bivariateLaurentBound 1 0 (P.potentialLaurent C j) (↑(2 * ((j + 1) / 2) : ℕ) : ℤ) := by
  refine potentialLaurent_bounded_of_components C P j (l := 1) (c := 0) (d := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [TriangleJetCoefficients.jetLevel, Nat.cast_mul, Nat.cast_ofNat, le_refl]
  · simp only [neg_zero, zero_add, TriangleJetCoefficients.jetLevel, Nat.cast_mul, Nat.cast_ofNat]
    omega

private theorem potentialLaurent_lowerScaleBound_all (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) : bivariateLaurentBound 0 (-1) (P.potentialLaurent C j) (↑(j + 1)) := by
  refine potentialLaurent_bounded_of_components C P j (l := 0) (c := -1) (d := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · simp only [TriangleJetCoefficients.jetLevel, Nat.cast_add, Nat.cast_one]
    omega
  · simp only [neg_neg, TriangleJetCoefficients.jetLevel, Nat.cast_add, Nat.cast_one]
    omega

theorem clearedPotential_totalDegree_le (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j i : ℕ) (hi : (P.clearedPotential C j).coeff i ≠ 0) :
    ((P.clearedPotential C j).coeff i).natDegree + i ≤ j + 1 := by
  apply clearLaurentPower_totalDegree_le _ _ _ _ i hi
  exact potentialLaurent_bounded_of_components C P j (l := 1) (c := 1) (d := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [TriangleJetCoefficients.jetLevel])
    (by simp [TriangleJetCoefficients.jetLevel])

theorem clearedPotential_map_toLaurent (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    (P.clearedPotential C j).map Polynomial.toLaurent =
      Polynomial.C (LaurentPolynomial.T (↑(j + 1) : ℤ)) * P.potentialLaurent C j :=
  clearLaurentPower_map_toLaurent _ _ _ (potentialLaurent_angularBound_all C P j)
    (potentialLaurent_lowerScaleBound_all C P j)

section Evaluation

variable {K : Type*} [Field K] (f : R →+* K) (h : Kˣ) (ℓ : K)

/-- Specialization recovers the calculated jet after multiplying by
the clearing power, including at the odd potential orders. -/
theorem clearedPotential_eval₂ (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    (P.clearedPotential C j).eval₂ (Polynomial.eval₂RingHom f (h : K)) ℓ =
      (h : K) ^ (j + 1) *
        (TriangleJetCoefficients.calculateWith (C.map f) (evaluatedSeed f h ℓ C P) (j + 1)).potentialCoeff j := by
  let E := Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ f h) ℓ
  have hRing : (LaurentPolynomial.eval₂ f h).comp (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]) =
      Polynomial.eval₂RingHom f (h : K) := RingHom.ext (LaurentPolynomial.eval₂_toLaurent f h)
  have hEval : (P.clearedPotential C j).eval₂ (Polynomial.eval₂RingHom f (h : K)) ℓ =
      E ((P.clearedPotential C j).map Polynomial.toLaurent) := by
    change _ = ((P.clearedPotential C j).map Polynomial.toLaurent).eval₂ (LaurentPolynomial.eval₂ f h) ℓ
    rw [Polynomial.eval₂_map, hRing]
  rw [hEval, clearedPotential_map_toLaurent C P j, map_mul E]
  have hT : E (Polynomial.C (LaurentPolynomial.T (↑(j + 1) : ℤ))) = (h : K) ^ (j + 1) :=
    (eval₂_C _ _).trans (LaurentPolynomial.eval₂_T_n f h _)
  rw [hT]
  exact congrArg ((h : K) ^ (j + 1) * ·) (potentialLaurent_eval₂ f h ℓ C P j)

end Evaluation

end SaariVerification.TriangleExteriorPolynomialData
