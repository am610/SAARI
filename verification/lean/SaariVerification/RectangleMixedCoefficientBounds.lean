import SaariVerification.RectangleMixedPolynomialRecurrence
import SaariVerification.RectangleMixedValueBounds
import SaariVerification.RectangleMixedRecurrenceMagnitude

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCoefficientState

private noncomputable abbrev M₀ := CoefficientMagnitude.integerPolynomial

private noncomputable def M₁ : CoefficientMagnitude (SquareExtension ℤ[X] mixedScaledBSquare) :=
  M₀.squareExtension mixedScaledBSquare (2 ^ 35) mixedBSquare_size

private noncomputable def M₂ : CoefficientMagnitude (TwoSquareRing mixedScaledBSquare mixedScaledPSquare) :=
  M₁.squareExtension (SquareExtension.C mixedScaledPSquare) (2 ^ 37) (by
    rw [M₁, CoefficientMagnitude.squareExtension_C_size]
    exact mixedPSquare_size)

private theorem thirdRelation_size :
    M₂.size (twoSquareEmbed mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare) ≤ (2 ^ 37) ^ 2 := by
  simp [M₂, M₁, twoSquareEmbed]
  exact mixedQSquare_size

private noncomputable def M₃ : CoefficientMagnitude MixedCoefficientRing :=
  M₂.squareExtension (twoSquareEmbed mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare) (2 ^ 37) thirdRelation_size

private theorem embed_size (p : ℤ[X]) : M₃.size (mixedEmbed p) = coefficientAbsSum p := by
  change M₃.size (SquareExtension.C (SquareExtension.C (SquareExtension.C p))) = _
  simp only [M₃, M₂, M₁, CoefficientMagnitude.squareExtension_C_size]
  rfl

def mixedScalarBounds : ScalarMagnitudeBounds := ⟨2 ^ 32, 2 ^ 32, 2 ^ 174, 2 ^ 92, 2 ^ 64⟩

def mixedInertiaBound (n : ℕ) : ℕ :=
  inertiaMagnitudeBound mixedScalarBounds.denominator (computeMagnitudeBounds mixedScalarBounds 2 (24 * 2 ^ 37) n) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
private theorem integerMixedRemainder_magnitude_of_embed (M : CoefficientMagnitude MixedCoefficientRing)
    (hE : ∀ p : ℤ[X], M.size (mixedEmbed p) = coefficientAbsSum p)
    (hB : M.size firstSquareRoot ≤ 2 ^ 37) (hP : M.size secondSquareRoot ≤ 2 ^ 37)
    (hQ : M.size thirdSquareRoot ≤ 2 ^ 37) (n : ℕ) : M.size (integerMixedRemainder n) ≤ mixedInertiaBound n := by
  let a := mixedEmbed (1 - X ^ 2)
  let b := mixedEmbed (2 * X)
  let τ := mixedEmbed mixedVelocityDenominator
  let c := scalarsWithForce (integerClearedScalars.map mixedEmbed) (τ ^ 2)
  have hX : M₀.size (X : ℤ[X]) ≤ 1 := le_of_eq coefficientAbsSum_X
  have hXX : M₀.size ((X : ℤ[X]) ^ 2) ≤ 1 := by
    rw [pow_two]
    exact (M₀.mul X X).trans (Nat.mul_le_mul hX hX)
  have ha : M.size a ≤ 2 := by
    change M.size (mixedEmbed (1 - X ^ 2)) ≤ _
    rw [hE]
    exact (M₀.sub_le _ _).trans (Nat.add_le_add M₀.one hXX)
  have hb : M.size b ≤ 2 := by
    change M.size (mixedEmbed (2 * X)) ≤ _
    rw [hE]
    exact (M₀.mul _ _).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul (M₀.natCast_le 2) hX)
  have hb3 : M.size (b ^ 3) ≤ 8 := (M.pow_le b 3).trans (Nat.pow_le_pow_left hb 3)
  have hτ : M.size τ ≤ 2 ^ 39 := by
    change M.size (mixedEmbed mixedVelocityDenominator) ≤ _
    rw [hE]
    exact mixedVelocityDenominator_size
  obtain ⟨hDen, hHalf, hInitial, hCube, hStep⟩ := integerClearedScalars_size
  have hInitial' (i j : Fin 4) : M.size ((b ^ 3) ^ 2 * c.initialInverseCube i j) ≤ mixedScalarBounds.initialCube := by
    change M.size ((b ^ 3) ^ 2 * (τ ^ 2 * mixedEmbed (integerClearedScalars.initialInverseCube i j))) ≤ 2 ^ 174
    have h₁ : M.size ((b ^ 3) ^ 2) ≤ 64 := (M.pow_le _ 2).trans (Nat.pow_le_pow_left hb3 2)
    have h₂ : M.size (τ ^ 2) ≤ (2 ^ 39) ^ 2 := (M.pow_le _ 2).trans (Nat.pow_le_pow_left hτ 2)
    have h₃ : M.size (mixedEmbed (integerClearedScalars.initialInverseCube i j)) ≤ 2 ^ 90 := by
      rw [hE]
      exact hInitial i j
    exact ((M.mul _ _).trans (Nat.mul_le_mul h₁ ((M.mul _ _).trans (Nat.mul_le_mul h₂ h₃)))).trans (by decide)
  change M.size (mixedClearedRecurrence (mixedEmbed denominator) a b firstSquareRoot secondSquareRoot thirdSquareRoot c n) ≤ _
  refine mixedClearedRecurrence_magnitude_le M mixedScalarBounds _ a b _ _ _ c (2 ^ 37) n ?_ ha hb hB hP hQ hInitial' ?_ ?_ ?_
  · simpa only [hE, mixedScalarBounds] using hDen
  · simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, mixedScalarBounds] using hHalf
  · intro k i j
    simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, mixedScalarBounds] using hCube k i j
  · intro k
    simpa only [c, scalarsWithForce, RectangleCoefficientScalars.map, hE, mixedScalarBounds] using hStep k

set_option maxRecDepth 8192 in
private theorem firstSquareRoot_size : M₃.size firstSquareRoot ≤ 2 ^ 37 := by
  have h : M₃.size firstSquareRoot ≤ 2 ^ 35 := by
    rw [firstSquareRoot, M₃, CoefficientMagnitude.squareExtension_C_size, M₂,
      CoefficientMagnitude.squareExtension_C_size, M₁]
    exact CoefficientMagnitude.squareExtension_root_le M₀ mixedScaledBSquare (2 ^ 35) mixedBSquare_size
  exact h.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 35 ≤ 37))

set_option maxRecDepth 8192 in
private theorem secondSquareRoot_size : M₃.size secondSquareRoot ≤ 2 ^ 37 := by
  rw [secondSquareRoot, M₃, CoefficientMagnitude.squareExtension_C_size, M₂]
  exact CoefficientMagnitude.squareExtension_root_le _ _ _ _

private theorem threeSquare_third_size {R : Type*} [CommRing R] (p q r : R)
    (M : CoefficientMagnitude (TwoSquareRing p q)) (w : ℕ)
    (h : M.size (twoSquareEmbed p q r) ≤ w ^ 2) :
    (M.squareExtension (twoSquareEmbed p q r) w h).size (thirdSquareRoot (p := p) (q := q) (r := r)) ≤ w :=
  CoefficientMagnitude.squareExtension_root_le M (twoSquareEmbed p q r) w h

set_option maxRecDepth 8192 in
private theorem thirdSquareRoot_size : M₃.size thirdSquareRoot ≤ 2 ^ 37 :=
  threeSquare_third_size mixedScaledBSquare mixedScaledPSquare mixedScaledQSquare M₂ (2 ^ 37) thirdRelation_size

private theorem integerMixedRemainder_magnitude_le (n : ℕ) :
    M₃.size (integerMixedRemainder n) ≤ mixedInertiaBound n :=
  integerMixedRemainder_magnitude_of_embed M₃ embed_size firstSquareRoot_size secondSquareRoot_size thirdSquareRoot_size n

theorem integerMixedRemainder_constant_bound (n : ℕ) :
    coefficientAbsSum (integerMixedRemainder n).constant.constant.constant ≤ mixedInertiaBound n := by
  let x := integerMixedRemainder n
  have h₃ : M₂.size x.constant ≤ M₃.size x := by
    change M₂.size x.constant ≤ M₂.size x.constant + M₂.size x.linear * 2 ^ 37
    exact Nat.le_add_right _ _
  have h₂ : M₁.size x.constant.constant ≤ M₂.size x.constant := by
    change M₁.size x.constant.constant ≤ M₁.size x.constant.constant + M₁.size x.constant.linear * 2 ^ 37
    exact Nat.le_add_right _ _
  have h₁ : coefficientAbsSum x.constant.constant.constant ≤ M₁.size x.constant.constant := by
    change M₀.size x.constant.constant.constant ≤ M₀.size x.constant.constant.constant + M₀.size x.constant.constant.linear * 2 ^ 35
    exact Nat.le_add_right _ _
  exact h₁.trans (h₂.trans (h₃.trans (integerMixedRemainder_magnitude_le n)))

end SaariVerification.NewtonianTrajectory.RectangleCertificate
