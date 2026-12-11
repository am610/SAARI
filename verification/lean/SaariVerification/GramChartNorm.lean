import SaariVerification.PotentialChart
import SaariVerification.SignedSumSquareAlgebra

namespace SaariVerification

open scoped BigOperators

noncomputable section

def chartLengthProduct (S : ℝ) : ChartPolynomials := ∏ i, chartNumerators S i

private abbrev ChartLocalization (S : ℝ) := Localization.Away (chartLengthProduct S)

private def chartInverseSquare (S : ℝ) (i : Fin 6) : ChartLocalization S :=
  let g := algebraMap ChartPolynomials (ChartLocalization S)
  g chartDenominator * (IsLocalization.Away.invSelf (chartLengthProduct S) *
    g (∏ j ∈ Finset.univ.erase i, chartNumerators S j))

private theorem chartInverseSquare_mul (S : ℝ) (i : Fin 6) :
    chartInverseSquare S i * algebraMap ChartPolynomials (ChartLocalization S) (chartNumerators S i) =
      algebraMap ChartPolynomials (ChartLocalization S) chartDenominator := by
  unfold chartInverseSquare
  rw [mul_assoc, mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change _ * (IsLocalization.Away.invSelf (chartLengthProduct S) *
    algebraMap ChartPolynomials (ChartLocalization S) (chartLengthProduct S)) = _
  rw [mul_comm (IsLocalization.Away.invSelf (chartLengthProduct S)), IsLocalization.Away.mul_invSelf, mul_one]

/-- A polynomial in the squared reciprocals has a numerator in the
Gram coordinates, with a power of the length product as denominator. -/
theorem gramChart_polynomial_numerator (S : ℝ) (g : MvPolynomial (Fin 6) ℂ) :
    ∃ n : ℕ, ∃ p : ChartPolynomials, ∀ {E : Type*} [Field E] [Algebra ℂ E] (x : Fin 4 → E) (s : Fin 6 → E),
      (∀ i, MvPolynomial.aeval x (chartNumerators S i) ≠ 0) →
      (∀ i, s i * MvPolynomial.aeval x (chartNumerators S i) = MvPolynomial.aeval x chartDenominator) →
      MvPolynomial.aeval x p = (MvPolynomial.aeval x (chartLengthProduct S)) ^ n *
        MvPolynomial.aeval s g := by
  let z := MvPolynomial.aeval (chartInverseSquare S) g
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (chartLengthProduct S) z
  refine ⟨n, p, ?_⟩
  intro E _ _ x s hn hs
  let e : ChartPolynomials →ₐ[ℂ] E := MvPolynomial.aeval x
  have he : e (chartLengthProduct S) ≠ 0 := by
    rw [chartLengthProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  let φ : ChartLocalization S →ₐ[ℂ] E := chartLift (chartLengthProduct S) e he.isUnit
  have hComp (p : ChartPolynomials) : φ (algebraMap ChartPolynomials (ChartLocalization S) p) = e p :=
    chartLift_apply_map _ e _ p
  have hRoot (i : Fin 6) : φ (chartInverseSquare S i) = s i := by
    apply mul_right_cancel₀ (hn i)
    have h := congrArg φ (chartInverseSquare_mul S i)
    rw [map_mul, hComp, hComp] at h
    exact h.trans (hs i).symm
  have hz : φ z = MvPolynomial.aeval s g := by
    change (φ.comp (MvPolynomial.aeval (chartInverseSquare S))) g = _
    congr 1
    ext i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hRoot i
  have h := congrArg φ hp
  rw [map_mul, map_pow, hComp, hComp, hz] at h
  change _ = e p at h
  exact h.symm.trans (mul_comm _ _)

theorem gramChart_squarePolynomial_numerator (S : ℝ) (g : MvPolynomial (Fin 6) ℂ) :
    ∃ n : ℕ, ∃ p : ChartPolynomials, ∀ {E : Type*} [Field E] [Algebra ℂ E] (x : Fin 4 → E) (w : Fin 6 → E),
      (∀ i, MvPolynomial.aeval x (chartNumerators S i) ≠ 0) →
      (∀ i, w i ^ 2 * MvPolynomial.aeval x (chartNumerators S i) = MvPolynomial.aeval x chartDenominator) →
      MvPolynomial.aeval x p = (MvPolynomial.aeval x (chartLengthProduct S)) ^ n *
        MvPolynomial.aeval (fun i => w i ^ 2) g := by
  obtain ⟨n, p, hp⟩ := gramChart_polynomial_numerator S g
  exact ⟨n, p, fun x w hn hw => hp x (fun i => w i ^ 2) hn hw⟩

/-- The signed-reciprocal potential norm is the Gram polynomial
up to an explicit power of the length product. -/
theorem gramChart_signedSumNorm_numerator (S U : ℝ) :
    ∃ n : ℕ, ∃ p : ChartPolynomials, ∀ {E : Type*} [Field E] [Algebra ℂ E] (x : Fin 4 → E) (w : Fin 6 → E),
      (∀ i, MvPolynomial.aeval x (chartNumerators S i) ≠ 0) →
      (∀ i, w i ^ 2 * MvPolynomial.aeval x (chartNumerators S i) = MvPolynomial.aeval x chartDenominator) →
      MvPolynomial.aeval x p = (MvPolynomial.aeval x (chartLengthProduct S)) ^ n *
        signedSumNorm w (algebraMap ℂ E (U : ℂ)) := by
  obtain ⟨g, hg⟩ := exists_signedSumNorm_square_algebra (σ := Fin 6) (U : ℂ)
  obtain ⟨n, p, hp⟩ := gramChart_squarePolynomial_numerator S g
  refine ⟨n, p, ?_⟩
  intro E _ _ x w hn hw
  rw [hp x w hn hw, hg w]

end

end SaariVerification
