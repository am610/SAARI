import SaariVerification.FiniteTriangleGoldenSecondNormalization40
import SaariVerification.FiniteTriangleGoldenSecondNormalization41
import SaariVerification.FiniteTriangleGoldenSecondNormalization42
import SaariVerification.FiniteTriangleGoldenSecondNormalization50
import SaariVerification.FiniteTriangleGoldenSecondNormalization51
import SaariVerification.FiniteTriangleGoldenSecondNormalization52
import SaariVerification.FiniteTriangleGoldenSecondNormalization60
import SaariVerification.FiniteTriangleGoldenSecondNormalization70

namespace SaariVerification

open Polynomial
open scoped BigOperators

private structure GoldenNormalizationCoefficient where
  scaleDegree : ℕ
  angularDegree : ℕ
  coefficientScale : ℕ
  cleared : GoldenPolynomialIdentityExpr
  factored : GoldenPolynomialIdentityExpr

private noncomputable def goldenNormalizationCoefficients : Fin 8 → GoldenNormalizationCoefficient :=
  ![⟨4, 0, FiniteTriangleGoldenSecondNormalization40.coefficientScale, FiniteTriangleGoldenSecondNormalization40.left, FiniteTriangleGoldenSecondNormalization40.right⟩,
    ⟨4, 1, FiniteTriangleGoldenSecondNormalization41.coefficientScale, FiniteTriangleGoldenSecondNormalization41.left, FiniteTriangleGoldenSecondNormalization41.right⟩,
    ⟨4, 2, FiniteTriangleGoldenSecondNormalization42.coefficientScale, FiniteTriangleGoldenSecondNormalization42.left, FiniteTriangleGoldenSecondNormalization42.right⟩,
    ⟨5, 0, FiniteTriangleGoldenSecondNormalization50.coefficientScale, FiniteTriangleGoldenSecondNormalization50.left, FiniteTriangleGoldenSecondNormalization50.right⟩,
    ⟨5, 1, FiniteTriangleGoldenSecondNormalization51.coefficientScale, FiniteTriangleGoldenSecondNormalization51.left, FiniteTriangleGoldenSecondNormalization51.right⟩,
    ⟨5, 2, FiniteTriangleGoldenSecondNormalization52.coefficientScale, FiniteTriangleGoldenSecondNormalization52.left, FiniteTriangleGoldenSecondNormalization52.right⟩,
    ⟨6, 0, FiniteTriangleGoldenSecondNormalization60.coefficientScale, FiniteTriangleGoldenSecondNormalization60.left, FiniteTriangleGoldenSecondNormalization60.right⟩,
    ⟨7, 0, FiniteTriangleGoldenSecondNormalization70.coefficientScale, FiniteTriangleGoldenSecondNormalization70.left, FiniteTriangleGoldenSecondNormalization70.right⟩]

/-- Assemble the checked coefficient data into a polynomial in slope,
scale, and angular value. Each coefficient is divided by its own
integer clearing factor before assembling the polynomial. -/
noncomputable def goldenSecondPotentialNormalizationPolynomial {K : Type*} [Field K] (φ : K)
    (factored : Bool) : K[X][X][X] :=
  ∑ i : Fin 8,
    let c := goldenNormalizationCoefficients i
    let p := if factored then c.factored else c.cleared
    Polynomial.C (Polynomial.C (Polynomial.C (c.coefficientScale : K)⁻¹ *
      p.interpret (Int.castRingHom K) φ) * X ^ c.scaleDegree) * X ^ c.angularDegree

/-- Evaluate one checked normalization row in an executable slope ring. -/
noncomputable def goldenSecondPotentialNormalizationReplayTerm {R : Type*} [CommRing R] (f : ℚ →+* R)
    (φ q : R) (factored : Bool) (i : Fin 8) : ℕ × ℕ × R :=
  let c := goldenNormalizationCoefficients i
  let p := if factored then c.factored else c.cleared
  (c.scaleDegree, c.angularDegree,
    f ((c.coefficientScale : ℚ)⁻¹) * p.evaluateAt (Int.castRingHom R) φ q)

theorem map_goldenSecondPotentialNormalizationReplayTerm {R S : Type*} [CommRing R] [CommRing S]
    (f : ℚ →+* R) (g : R →+* S) (φ q : R) (factored : Bool) (i : Fin 8) :
    g (goldenSecondPotentialNormalizationReplayTerm f φ q factored i).2.2 =
      (goldenSecondPotentialNormalizationReplayTerm (g.comp f) (g φ) (g q) factored i).2.2 := by
  have hInt : g.comp (Int.castRingHom R) = Int.castRingHom S := by
    apply RingHom.ext
    intro a
    change g (a : R) = (a : S)
    exact map_intCast g a
  simp only [goldenSecondPotentialNormalizationReplayTerm, map_mul, GoldenPolynomialIdentityExpr.map_evaluateAt,
    hInt, RingHom.comp_apply]

theorem eval_goldenSecondPotentialNormalizationPolynomial {K : Type*} [Field K] [CharZero K]
    (φ q h ℓ : K) (factored : Bool) :
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.evalRingHom q) h) ℓ)
        (goldenSecondPotentialNormalizationPolynomial φ factored) =
      ∑ i : Fin 8,
        let c := goldenSecondPotentialNormalizationReplayTerm (Rat.castHom K) φ q factored i
        c.2.2 * h ^ c.1 * ℓ ^ c.2.1 := by
  rw [goldenSecondPotentialNormalizationPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [goldenSecondPotentialNormalizationReplayTerm, Polynomial.coe_eval₂RingHom, eval₂_C,
    eval₂_mul, eval₂_pow, eval₂_X, coe_evalRingHom, eval_mul, eval_C,
    GoldenPolynomialIdentityExpr.eval_interpret, map_inv₀, map_natCast]

/-- All eight coefficient identities of the golden second potential
normalization assemble over every field containing the golden ratio. -/
theorem goldenSecondPotentialNormalizationPolynomial_eq {K : Type*} [Field K] (φ : K)
    (hφ : φ ^ 2 = φ + 1) :
    goldenSecondPotentialNormalizationPolynomial φ false =
      goldenSecondPotentialNormalizationPolynomial φ true := by
  have hRow (i : Fin 8) :
      (goldenNormalizationCoefficients i).cleared.interpret (Int.castRingHom K) φ =
        (goldenNormalizationCoefficients i).factored.interpret (Int.castRingHom K) φ := by
    fin_cases i
    · exact FiniteTriangleGoldenSecondNormalization40.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization41.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization42.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization50.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization51.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization52.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization60.interpreted_eq φ hφ
    · exact FiniteTriangleGoldenSecondNormalization70.interpreted_eq φ hφ
  unfold goldenSecondPotentialNormalizationPolynomial
  apply Finset.sum_congr rfl
  intro i _
  simp only [Bool.false_eq_true, if_false, if_true, hRow i]

end SaariVerification
