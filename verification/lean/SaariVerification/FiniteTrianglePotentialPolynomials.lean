import SaariVerification.BivariateLaurentClearing
import SaariVerification.FiniteTriangleGradedExteriorSeed

namespace SaariVerification

open Polynomial
open scoped LaurentPolynomial BigOperators

/-- Data depending only on the shape and exterior conic slope. The scale
and angular value remain as polynomial variables. -/
structure TriangleExteriorPolynomialData (R : Type*) where
  x : Fin 3 → R
  y : Fin 3 → R
  innerReciprocal : Fin 3 → R
  exteriorFactor : Fin 3 → R
  a : R
  bScale : R
  aInv : R
  bScaleInv : R
  pairingInv : R

namespace TriangleExteriorPolynomialData

variable {R : Type*} [CommRing R]

private noncomputable def conicConstant : R →+* R[T;T⁻¹][X] :=
  Polynomial.C.comp LaurentPolynomial.C

private noncomputable def scaleMonomial (c : R) (i : ℤ) : R[T;T⁻¹][X] :=
  Polynomial.C (LaurentPolynomial.C c * LaurentPolynomial.T i)

/-- The exterior conic uses the third signed length as scale and keeps the
angular value as an ordinary polynomial variable. -/
noncomputable def polynomialSeed (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) :
    TriangleJetSeed R[T;T⁻¹][X] :=
  TriangleJetSeed.ofExteriorWith (C.map conicConstant)
    (conicConstant ∘ P.x) (conicConstant ∘ P.y)
    (conicConstant ∘ P.innerReciprocal) (fun i => scaleMonomial (P.exteriorFactor i) (-1))
    (conicConstant P.a) (scaleMonomial P.bScale 2) X
    (conicConstant P.aInv) (scaleMonomial P.bScaleInv (-2)) (conicConstant P.pairingInv)

/-- The positive potential jet before clearing its Laurent scale. -/
noncomputable def potentialLaurent (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    R[T;T⁻¹][X] :=
  (TriangleJetCoefficients.calculateWith (C.map conicConstant) (P.polynomialSeed C) (j + 1)).potentialCoeff j

/-- At positive even orders, (h^{j+1}) clears the Laurent scale and the
result has angular degree at most `j`. -/
noncomputable def potentialPolynomial (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    R[X][X] :=
  clearLaurentPower (j + 1) j (P.potentialLaurent C j)

private theorem scaleMonomial_bounded (l c : ℤ) (r : R) (i : ℤ) :
    (bivariateLaurentFiltration R l c).bounded (scaleMonomial r i) (c * i) := by
  simpa only [scaleMonomial, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add]
    using bivariateLaurent_monomial_bound l c 0 i r

private theorem X_bounded (l c : ℤ) :
    (bivariateLaurentFiltration R l c).bounded (X : R[T;T⁻¹][X]) l := by
  simpa only [← C_mul_X_pow_eq_monomial, LaurentPolynomial.T_zero, mul_one, map_one, pow_one,
    Nat.cast_one, mul_zero, add_zero, one_mul] using bivariateLaurent_monomial_bound l c 1 0 (1 : R)

private theorem potentialLaurent_bounded (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0)
    {l c d : ℤ} (hd : 0 ≤ d) (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (hl : 0 ≤ l) (hAngular : 2 * l - 2 * c ≤ d) :
    bivariateLaurentBound l c (P.potentialLaurent C j) (max 0 (-c) + TriangleJetCoefficients.jetLevel d j) := by
  let G := bivariateLaurentFiltration R l c
  let B := C.map (conicConstant (R := R))
  have hc₀ (r : R) : G.bounded (conicConstant r) 0 := bivariateLaurent_constant_bound l c r
  have hB : TriangleJetCoefficients.BoundedScalars G B :=
    ⟨hc₀ C.half, hc₀ C.third, fun j => hc₀ (C.plus j), fun j => hc₀ (C.minus j)⟩
  have hPlus := scaleMonomial_bounded l c P.bScale 2
  have hMinus := scaleMonomial_bounded l c P.bScaleInv (-2)
  have hExt (i : Fin 3) := scaleMonomial_bounded l c (P.exteriorFactor i) (-1)
  have hP : TriangleJetCoefficients.BoundedSeed G c d (P.polynomialSeed C) :=
    TriangleJetSeed.ofExteriorWith_bounded G hd hc hc₂ hc₄ hl hAngular B hB
      (hc₀ C.quarter) (hc₀ C.threeEighths)
      (conicConstant ∘ P.x) (conicConstant ∘ P.y) (conicConstant ∘ P.innerReciprocal)
      (fun i => scaleMonomial (P.exteriorFactor i) (-1)) (conicConstant P.a)
      (scaleMonomial P.bScale 2) X (conicConstant P.aInv) (scaleMonomial P.bScaleInv (-2))
      (conicConstant P.pairingInv) (fun i => hc₀ (P.x i)) (fun i => hc₀ (P.y i)) (fun i => hc₀ (P.innerReciprocal i))
      (fun i => G.mono (by omega) (hExt i)) (hc₀ P.a) (G.mono (by omega) hPlus) (X_bounded l c)
      (hc₀ P.aInv) (G.mono (by omega) hMinus) (hc₀ P.pairingInv)
  exact TriangleJetCoefficients.even_potentialCoeff_bounded G hj
    (TriangleJetCoefficients.calculateWith_bounded G hd hc hc₂ hc₄ B hB (P.polynomialSeed C) hP (j + 1))

private theorem jetLevel_two_of_even (j : ℕ) (hj : j % 2 = 0) :
    TriangleJetCoefficients.jetLevel 2 j = (j : ℤ) := by
  unfold TriangleJetCoefficients.jetLevel
  omega

theorem potentialLaurent_angularBound (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) : bivariateLaurentBound 1 0 (P.potentialLaurent C j) j := by
  have h := potentialLaurent_bounded C P j hj (l := 1) (c := 0) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [jetLevel_two_of_even j hj, neg_zero, max_self, zero_add] using h

theorem potentialLaurent_lowerScaleBound (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) : bivariateLaurentBound 0 (-1) (P.potentialLaurent C j) (↑(j + 1)) := by
  have h := potentialLaurent_bounded C P j hj (l := 0) (c := -1) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [jetLevel_two_of_even j hj] at h
  convert h using 1
  norm_num
  omega

theorem potentialLaurent_totalBound (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) : bivariateLaurentBound 1 1 (P.potentialLaurent C j) 0 := by
  have h := potentialLaurent_bounded C P j hj (l := 1) (c := 1) (d := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [TriangleJetCoefficients.jetLevel] using h

theorem potentialPolynomial_angularDegree_le (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) : (P.potentialPolynomial C j).natDegree ≤ j :=
  clearLaurentPower_natDegree_le _ _ _

theorem potentialPolynomial_totalDegree_le (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) (i : ℕ) (hi : (P.potentialPolynomial C j).coeff i ≠ 0) :
    ((P.potentialPolynomial C j).coeff i).natDegree + i ≤ j + 1 :=
  clearLaurentPower_totalDegree_le _ _ _ (potentialLaurent_totalBound C P j hj) i hi

theorem potentialPolynomial_map_toLaurent (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) :
    (P.potentialPolynomial C j).map Polynomial.toLaurent =
      Polynomial.C (LaurentPolynomial.T (↑(j + 1) : ℤ)) * P.potentialLaurent C j :=
  clearLaurentPower_map_toLaurent _ _ _ (potentialLaurent_angularBound C P j hj)
    (potentialLaurent_lowerScaleBound C P j hj)

section Evaluation

variable {K : Type*} [Field K] (f : R →+* K) (h : Kˣ) (ℓ : K)

private noncomputable def evaluation : R[T;T⁻¹][X] →+* K :=
  Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ f h) ℓ

private theorem evaluation_C (r : R) :
    evaluation f h ℓ (conicConstant r) = f r := by
  exact (eval₂_C _ _).trans (LaurentPolynomial.eval₂_C f h r)

private theorem evaluation_scale (r : R) (j : ℤ) :
    evaluation f h ℓ (scaleMonomial r j) = f r * (h ^ j).val := by
  exact (eval₂_C _ _).trans (LaurentPolynomial.eval₂_C_mul_T f h r j)

private theorem evaluation_scalars (C : TriangleJetScalars R) :
    (C.map conicConstant).map (evaluation f h ℓ) = C.map f := by
  have he : (fun a : R => evaluation f h ℓ (conicConstant a)) = f := funext (evaluation_C f h ℓ)
  exact congrArg (fun g => C.map g) he

/-- The ring-valued conic seed specialized at admissible nonzero scale. -/
def evaluatedSeed (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) : TriangleJetSeed K :=
  TriangleJetSeed.ofExteriorWith (C.map f)
    (f ∘ P.x) (f ∘ P.y) (f ∘ P.innerReciprocal) (fun i => f (P.exteriorFactor i) * (h : K)⁻¹)
    (f P.a) ((h : K) ^ 2 * f P.bScale) ℓ (f P.aInv)
    (((h : K) ^ 2)⁻¹ * f P.bScaleInv) (f P.pairingInv)

private theorem evaluation_polynomialSeed (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) :
    (P.polynomialSeed C).map (evaluation f h ℓ) = evaluatedSeed f h ℓ C P := by
  have hc (u : Fin 3 → R) : (evaluation f h ℓ ∘ (conicConstant ∘ u)) = f ∘ u :=
    funext fun i => evaluation_C f h ℓ (u i)
  have he : (evaluation f h ℓ ∘ fun i => scaleMonomial (P.exteriorFactor i) (-1)) =
      fun i => f (P.exteriorFactor i) * (h : K)⁻¹ := by
    funext i
    rw [Function.comp_apply, evaluation_scale]
    simp
  have hb : evaluation f h ℓ (scaleMonomial P.bScale 2) = (h : K) ^ 2 * f P.bScale := by
    rw [evaluation_scale, mul_comm]
    rfl
  have hInv : evaluation f h ℓ (scaleMonomial P.bScaleInv (-2)) = ((h : K) ^ 2)⁻¹ * f P.bScaleInv := by
    rw [evaluation_scale, mul_comm, zpow_neg]
    have h₂ : h ^ (2 : ℤ) = h ^ (2 : ℕ) := zpow_natCast h 2
    rw [h₂, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hX : evaluation f h ℓ X = ℓ := eval₂_X _ _
  simp only [polynomialSeed, TriangleJetSeed.map_ofExteriorWith, evaluation_scalars, hc, he, hb,
    evaluation_C, hX, hInv, evaluatedSeed]

private theorem evaluation_potentialLaurent (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    evaluation f h ℓ (P.potentialLaurent C j) =
      (TriangleJetCoefficients.calculateWith (C.map f) (evaluatedSeed f h ℓ C P) (j + 1)).potentialCoeff j := by
  simp only [potentialLaurent, TriangleJetCoefficients.map_potentialCoeff,
    TriangleJetCoefficients.map_calculateWith, evaluation_scalars, evaluation_polynomialSeed]

/-- The cleared polynomial evaluates to the exact calculated potential
coefficient multiplied by its clearing power. -/
theorem potentialPolynomial_eval₂ (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ) (hj : j % 2 = 0) :
    (P.potentialPolynomial C j).eval₂ (Polynomial.eval₂RingHom f (h : K)) ℓ =
      (h : K) ^ (j + 1) *
        (TriangleJetCoefficients.calculateWith (C.map f) (evaluatedSeed f h ℓ C P) (j + 1)).potentialCoeff j := by
  let E := evaluation f h ℓ
  have hRing : (LaurentPolynomial.eval₂ f h).comp (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]) =
      Polynomial.eval₂RingHom f (h : K) := RingHom.ext (LaurentPolynomial.eval₂_toLaurent f h)
  have hEval (p : R[X][X]) : p.eval₂ (Polynomial.eval₂RingHom f (h : K)) ℓ = E (p.map Polynomial.toLaurent) := by
    change _ = (p.map Polynomial.toLaurent).eval₂ (LaurentPolynomial.eval₂ f h) ℓ
    rw [Polynomial.eval₂_map, hRing]
  rw [hEval, potentialPolynomial_map_toLaurent C P j hj, map_mul]
  have hT : E (Polynomial.C (LaurentPolynomial.T (↑(j + 1) : ℤ))) = (h : K) ^ (j + 1) := by
    exact (eval₂_C _ _).trans (LaurentPolynomial.eval₂_T_n f h _)
  rw [hT]
  exact congrArg ((h : K) ^ (j + 1) * ·) (evaluation_potentialLaurent f h ℓ C P j)

/-- The Laurent polynomial evaluates to the calculated jet before scale clearing. -/
theorem potentialLaurent_eval₂ (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R) (j : ℕ) :
    (P.potentialLaurent C j).eval₂ (LaurentPolynomial.eval₂ f h) ℓ =
      (TriangleJetCoefficients.calculateWith (C.map f) (evaluatedSeed f h ℓ C P) (j + 1)).potentialCoeff j :=
  evaluation_potentialLaurent f h ℓ C P j

end Evaluation

set_option maxHeartbeats 7500000 in
theorem potentialLaurent_calculation_bounded (C : TriangleJetScalars R) (P : TriangleExteriorPolynomialData R)
    (j : ℕ)
    {l c d : ℤ} (hd : 0 ≤ d) (hc : 0 ≤ 2 * c + d) (hc₂ : -c ≤ d) (hc₄ : -3 * c ≤ 2 * d)
    (hl : 0 ≤ l) (hAngular : 2 * l - 2 * c ≤ d) :
    TriangleJetCoefficients.BoundedThrough (bivariateLaurentFiltration R l c) c d (j + 1)
      (TriangleJetCoefficients.calculateWith (C.map conicConstant) (P.polynomialSeed C) (j + 1)) := by
  let G := bivariateLaurentFiltration R l c
  let B := C.map (conicConstant (R := R))
  have hc₀ (r : R) : G.bounded (conicConstant r) 0 := bivariateLaurent_constant_bound l c r
  have hB : TriangleJetCoefficients.BoundedScalars G B :=
    ⟨hc₀ C.half, hc₀ C.third, fun j => hc₀ (C.plus j), fun j => hc₀ (C.minus j)⟩
  have hPlus := scaleMonomial_bounded l c P.bScale 2
  have hMinus := scaleMonomial_bounded l c P.bScaleInv (-2)
  have hExt (i : Fin 3) := scaleMonomial_bounded l c (P.exteriorFactor i) (-1)
  have hP : TriangleJetCoefficients.BoundedSeed G c d (P.polynomialSeed C) :=
    TriangleJetSeed.ofExteriorWith_bounded G hd hc hc₂ hc₄ hl hAngular B hB
      (hc₀ C.quarter) (hc₀ C.threeEighths)
      (conicConstant ∘ P.x) (conicConstant ∘ P.y) (conicConstant ∘ P.innerReciprocal)
      (fun i => scaleMonomial (P.exteriorFactor i) (-1)) (conicConstant P.a)
      (scaleMonomial P.bScale 2) X (conicConstant P.aInv) (scaleMonomial P.bScaleInv (-2))
      (conicConstant P.pairingInv) (fun i => hc₀ (P.x i)) (fun i => hc₀ (P.y i)) (fun i => hc₀ (P.innerReciprocal i))
      (fun i => G.mono (by omega) (hExt i)) (hc₀ P.a) (G.mono (by omega) hPlus) (X_bounded l c)
      (hc₀ P.aInv) (G.mono (by omega) hMinus) (hc₀ P.pairingInv)
  exact TriangleJetCoefficients.calculateWith_bounded G hd hc hc₂ hc₄ B hB (P.polynomialSeed C) hP (j + 1)

end TriangleExteriorPolynomialData

end SaariVerification
