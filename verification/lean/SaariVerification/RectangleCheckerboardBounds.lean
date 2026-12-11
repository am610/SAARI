import SaariVerification.RectangleCheckerboardParameterBounds
import SaariVerification.RectangleCheckerboardReplay
import SaariVerification.RectangleRecurrenceBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

private noncomputable abbrev M₀ := CoefficientMagnitude.integerPolynomial

private noncomputable def M₁ : CoefficientMagnitude (SquareExtension ℤ[X] checkerboardScaledPSquare) :=
  M₀.squareExtension checkerboardScaledPSquare (2 ^ 14) checkerboardScaledPSquare_size

private theorem qRelation_size : M₁.size (SquareExtension.C checkerboardScaledQSquare) ≤ (2 ^ 13) ^ 2 := by
  unfold M₁
  rw [CoefficientMagnitude.squareExtension_C_size]
  exact checkerboardScaledQSquare_size

private noncomputable def M₂ : CoefficientMagnitude CheckerboardCoefficientRing :=
  M₁.squareExtension (SquareExtension.C checkerboardScaledQSquare) (2 ^ 13) qRelation_size

private theorem embed_size (a : ℤ[X]) : M₂.size (checkerboardEmbed a) = M₀.size a := by
  simp [checkerboardEmbed, M₂, M₁]

private theorem leftRoot_size : M₂.size (SquareExtension.C SquareExtension.root) ≤ 2 ^ 14 := by
  rw [M₂, CoefficientMagnitude.squareExtension_C_size, M₁]
  exact CoefficientMagnitude.squareExtension_root_le _ _ _ _

private theorem rightRoot_size : M₂.size SquareExtension.root ≤ 2 ^ 14 := by
  exact (CoefficientMagnitude.squareExtension_root_le _ _ _ _ : M₂.size SquareExtension.root ≤ 2 ^ 13).trans
    (by decide)

def checkerboardScalarBounds : ScalarMagnitudeBounds := ⟨2 ^ 32, 2 ^ 32, 2 ^ 122, 2 ^ 92, 2 ^ 64⟩

def checkerboardInertiaBound (n : ℕ) : ℕ :=
  inertiaMagnitudeBound checkerboardScalarBounds.denominator (computeMagnitudeBounds checkerboardScalarBounds 2 (2 ^ 14) n) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem checkerboardMagnitude_bound (n : ℕ) :
    M₂.size (integerCheckerboardRemainder n) ≤ checkerboardInertiaBound n := by
  let B := checkerboardEmbed
  let x := rectangleInitialPosition (B (1 - X ^ 2)) (B (2 * X))
  let v := rectangleInitialVelocity (B (1 - X ^ 2)) (B (2 * X)) 0 0
    (SquareExtension.C SquareExtension.root) SquareExtension.root
  let c := scalarsWithForce (integerClearedScalars.map B) (B checkerboardVelocityDenominator ^ 2)
  obtain ⟨hDen, hHalf, hInitial, hCube, hPos⟩ := integerClearedScalars_size
  have hX : M₀.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X
  have hXX : M₀.size ((X : ℤ[X]) ^ 2) ≤ 1 := by
    rw [pow_two]
    exact (M₀.mul X X).trans (Nat.mul_le_mul hX hX)
  have ha : M₂.size (B (1 - X ^ 2)) ≤ 2 := by
    rw [show B = checkerboardEmbed from rfl, embed_size]
    exact (M₀.sub_le _ _).trans (Nat.add_le_add M₀.one hXX)
  have hb : M₂.size (B (2 * X)) ≤ 2 := by
    rw [show B = checkerboardEmbed from rfl, embed_size]
    exact (M₀.mul _ _).trans (by simpa using Nat.mul_le_mul (M₀.natCast_le 2) hX)
  have hx (a : Fin 2) (i : Fin 4) : M₂.size (x a i) ≤ 2 := by
    simp at ha hb
    fin_cases a <;> fin_cases i <;> simp [x, rectangleInitialPosition, rectangleX, rectangleY, M₂.neg, -neg_sub]
    all_goals first | exact ha | exact hb
  have hv (a : Fin 2) (i : Fin 4) : M₂.size (v a i) ≤ 2 ^ 14 := by
    fin_cases a
    · fin_cases i <;> simp [v, rectangleInitialVelocity, rectangleSign, M₂.neg] <;> exact leftRoot_size
    · fin_cases i <;> simp [v, rectangleInitialVelocity, rectangleSign, M₂.neg] <;> exact rightRoot_size
  have hτ : M₂.size (B checkerboardVelocityDenominator) ≤ 2 ^ 16 := by
    change M₂.size (checkerboardEmbed checkerboardVelocityDenominator) ≤ _
    rw [embed_size]
    exact checkerboardVelocityDenominator_size.trans (by decide)
  have hc (i j : Fin 4) : M₂.size (c.initialInverseCube i j) ≤ checkerboardScalarBounds.initialCube := by
    change M₂.size (B checkerboardVelocityDenominator ^ 2 *
      checkerboardEmbed (integerClearedScalars.initialInverseCube i j)) ≤ 2 ^ 122
    refine (M₂.mul _ _).trans ((Nat.mul_le_mul ?_ ?_).trans (show (2 ^ 16) ^ 2 * (2 ^ 90) ≤ (2 ^ 122 : ℕ) by decide))
    · exact (M₂.pow_le _ 2).trans (Nat.pow_le_pow_left hτ 2)
    · rw [embed_size]
      exact hInitial i j
  change M₂.size ((computeClearedTable (B denominator) x v c n).toState.clearedInertiaCoefficient
    (B denominator) n) ≤ _
  rw [computeClearedTable_toState]
  refine clearedInertiaCoefficient_magnitude_le M₂ checkerboardScalarBounds (B denominator) x v c
    2 (2 ^ 14) ?_ hx hv hc ?_ ?_ ?_ n
  · simpa only [B, checkerboardScalarBounds, embed_size] using hDen
  · simpa only [c, B, scalarsWithForce, RectangleCoefficientScalars.map, checkerboardScalarBounds, embed_size] using hHalf
  · intro k i j
    simpa only [c, B, scalarsWithForce, RectangleCoefficientScalars.map, checkerboardScalarBounds, embed_size] using hCube k i j
  · intro k
    simpa only [c, B, scalarsWithForce, RectangleCoefficientScalars.map, checkerboardScalarBounds, embed_size] using hPos k

/-- Each of the four integer-polynomial coefficients of a checkerboard remainder
is bounded by the same number computed from the cleared recurrence. -/
theorem checkerboardCoefficients_bound (n : ℕ) :
    let p := integerCheckerboardRemainder n
    coefficientAbsSum p.constant.constant ≤ checkerboardInertiaBound n ∧
      coefficientAbsSum p.constant.linear ≤ checkerboardInertiaBound n ∧
      coefficientAbsSum p.linear.constant ≤ checkerboardInertiaBound n ∧
      coefficientAbsSum p.linear.linear ≤ checkerboardInertiaBound n := by
  intro p
  have h := checkerboardMagnitude_bound n
  change (coefficientAbsSum p.constant.constant + coefficientAbsSum p.constant.linear * 2 ^ 14) +
    (coefficientAbsSum p.linear.constant + coefficientAbsSum p.linear.linear * 2 ^ 14) * 2 ^ 13 ≤
      checkerboardInertiaBound n at h
  have hw (a : ℕ) : a ≤ a * 2 ^ 14 := by
    simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ 2 ^ 14 by decide)
  have hz (a : ℕ) : a ≤ a * 2 ^ 13 := by
    simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ 2 ^ 13 by decide)
  exact ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h),
    (hw _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h)),
    (Nat.le_add_right _ _).trans ((hz _).trans ((Nat.le_add_left _ _).trans h)),
    (hw _).trans ((Nat.le_add_left _ _).trans ((hz _).trans ((Nat.le_add_left _ _).trans h)))⟩

end SaariVerification.NewtonianTrajectory.RectangleCertificate
