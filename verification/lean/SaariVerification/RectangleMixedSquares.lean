import SaariVerification.RectangleMixedLinearSystem
import SaariVerification.RectangleMixedDeterminantFactors

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial Matrix RectangleCertificates
open scoped Matrix

noncomputable section

def mixedVelocityDenominator : ℤ[X] :=
  400 * X * (X - 1) * (X + 1) * (X ^ 2 + 1) ^ 7 * polynomialOfCoefficients mixedSingularLeftCoefficients

def mixedBScaleNumerator : ℤ[X] := 64 * X ^ 6 * (X ^ 2 + 1) ^ 5 * polynomialOfCoefficients mixedSingularRightCoefficients
def mixedPScaleNumerator : ℤ[X] := 2 * rectangleSquareFactor * rectangleQuarticFactor * polynomialOfCoefficients mixedCramerPNumeratorCoefficients
def mixedQScaleNumerator : ℤ[X] := rectangleSquareFactor * rectangleQuarticFactor * polynomialOfCoefficients mixedCramerQNumeratorCoefficients

def mixedScaledBSquare : ℤ[X] := mixedVelocityDenominator * mixedBScaleNumerator
def mixedScaledPSquare : ℤ[X] := mixedVelocityDenominator * mixedPScaleNumerator
def mixedScaledQSquare : ℤ[X] := mixedVelocityDenominator * mixedQScaleNumerator

private theorem rectangleMixedCramer_eq (e : ℤ[X] →+* ℂ) (x : Fin 3 → ℂ)
    (hx : (rectangleMixedMatrix.map e) *ᵥ x = fun i => e (rectangleMixedRight i)) (j : Fin 3) :
    e (rectangleMixedMatrix.cramer rectangleMixedRight j) = e rectangleMixedMatrix.det * x j := by
  let A := rectangleMixedMatrix.map e
  have hC : A.cramer (fun i => e (rectangleMixedRight i)) = A.det • x := by
    rw [← hx, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec_assoc, one_mulVec]
  rw [Matrix.cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol, ← Matrix.cramer_apply]
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact congrFun hC j

private theorem scale_cramerB (e : ℤ[X] →+* ℂ) :
    e mixedVelocityDenominator * e (rectangleMixedMatrix.cramer rectangleMixedRight 0) =
      e mixedBScaleNumerator * e rectangleMixedMatrix.det := by
  rw [rectangleMixedMatrix_cramerB_factor, rectangleMixedMatrix_det_factor]
  simp only [mixedVelocityDenominator, mixedBScaleNumerator, map_mul, map_pow, map_ofNat]
  ring

private theorem scale_cramerP (e : ℤ[X] →+* ℂ) :
    e mixedVelocityDenominator * e (rectangleMixedMatrix.cramer rectangleMixedRight 1) =
      e mixedPScaleNumerator * e rectangleMixedMatrix.det := by
  rw [rectangleMixedMatrix_cramerP_factor, rectangleMixedMatrix_det_factor]
  simp only [mixedVelocityDenominator, mixedPScaleNumerator, map_mul, map_pow, map_ofNat]
  ring

private theorem scale_cramerQ (e : ℤ[X] →+* ℂ) :
    e mixedVelocityDenominator * e (rectangleMixedMatrix.cramer rectangleMixedRight 2) =
      e mixedQScaleNumerator * e rectangleMixedMatrix.det := by
  rw [rectangleMixedMatrix_cramerQ_factor, rectangleMixedMatrix_det_factor]
  simp only [mixedVelocityDenominator, mixedQScaleNumerator, map_mul, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 2600000 in
/-- The mixed linear system is nonsingular at any physical solution.
Its three squared modes are integer polynomials after time rescaling. -/
theorem rationalRectangle_mixed_scaledSquares (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    let τ := e mixedVelocityDenominator
    let u := (t : ℂ)
    (e (polynomialOfCoefficients mixedSingularLeftCoefficients) ≠ 0) ∧ τ ≠ 0 ∧
      C₀ = (-(1 - u ^ 2) ^ 3 / (2 * u) ^ 3) * B ∧
      (τ * B) ^ 2 = e mixedScaledBSquare ∧ (τ * P) ^ 2 = e mixedScaledPSquare ∧ (τ * Q) ^ 2 = e mixedScaledQSquare := by
  intro e τ u
  let x : Fin 3 → ℂ := ![B ^ 2, P ^ 2, Q ^ 2]
  have hx : (rectangleMixedMatrix.map e) *ᵥ x = fun i => e (rectangleMixedRight i) :=
    rectangleMixedMatrix_mulVec t ht ht₁ B C₀ P Q hB hP hQ hTests
  have hCramerB : e (rectangleMixedMatrix.cramer rectangleMixedRight 0) = e rectangleMixedMatrix.det * B ^ 2 :=
    rectangleMixedCramer_eq e x hx 0
  have hCramerP : e (rectangleMixedMatrix.cramer rectangleMixedRight 1) = e rectangleMixedMatrix.det * P ^ 2 :=
    rectangleMixedCramer_eq e x hx 1
  have hCramerQ : e (rectangleMixedMatrix.cramer rectangleMixedRight 2) = e rectangleMixedMatrix.det * Q ^ 2 :=
    rectangleMixedCramer_eq e x hx 2
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hp : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hd : u ^ 2 + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have ha : 1 - u ^ 2 ≠ 0 := by rw [show 1 - u ^ 2 = -(u - 1) * (u + 1) by ring]; exact mul_ne_zero (neg_ne_zero.mpr hm) hp
  have hb : 2 * u ≠ 0 := mul_ne_zero (by norm_num) h₀
  have hX : e X = u := eval₂_X _ _
  have hDet : e rectangleMixedMatrix.det = 157286400 * u ^ 14 * (u - 1) ^ 5 * (u + 1) ^ 5 * (u ^ 2 + 1) ^ 9 *
      e (polynomialOfCoefficients mixedSingularLeftCoefficients) := by
    rw [rectangleMixedMatrix_det_factor]
    simp only [map_ofNat, map_mul, map_sub, map_add, map_one, map_pow, hX]
  have hFirst : e (rectangleMixedMatrix.cramer rectangleMixedRight 0) =
      25165824 * u ^ 19 * (u - 1) ^ 4 * (u + 1) ^ 4 * (u ^ 2 + 1) ^ 7 *
        e (polynomialOfCoefficients mixedSingularRightCoefficients) := by
    rw [rectangleMixedMatrix_cramerB_factor]
    simp only [map_ofNat, map_mul, map_sub, map_add, map_one, map_pow, hX]
  have hD : e (polynomialOfCoefficients mixedSingularLeftCoefficients) ≠ 0 := by
    intro h
    have he : e rectangleMixedMatrix.det = 0 := by rw [hDet, h, mul_zero]
    rw [he, zero_mul, hFirst] at hCramerB
    have hLeading : 25165824 * u ^ 19 * (u - 1) ^ 4 * (u + 1) ^ 4 * (u ^ 2 + 1) ^ 7 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 19 h₀))
        (pow_ne_zero 4 hm)) (pow_ne_zero 4 hp)) (pow_ne_zero 7 hd)
    exact mixedSingular_no_common_complex_root u h ((mul_eq_zero.mp hCramerB).resolve_left hLeading)
  have hDet₀ : e rectangleMixedMatrix.det ≠ 0 := by
    rw [hDet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 14 h₀))
      (pow_ne_zero 5 hm)) (pow_ne_zero 5 hp)) (pow_ne_zero 9 hd)) hD
  have hτ₀ : τ ≠ 0 := by
    simp only [τ, mixedVelocityDenominator, map_ofNat, map_mul, map_sub, map_add, map_one, map_pow, hX]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₀) hm) hp) (pow_ne_zero 7 hd)) hD
  obtain ⟨_, _, hLinear⟩ := rationalRectangle_inertia_rows t ht ht₁ B C₀ P Q hTests
  have hRatio := rectangle_mixed_ratio_of_linear_constraint (1 - u ^ 2) (2 * u) B C₀ ha hb
    ((mul_eq_zero.mp hLinear).resolve_left (mul_ne_zero hP hQ))
  have hSolve (v : ℂ) (q : ℤ[X]) (j : Fin 3)
      (hv : e (rectangleMixedMatrix.cramer rectangleMixedRight j) = e rectangleMixedMatrix.det * v ^ 2)
      (hScale : τ * e (rectangleMixedMatrix.cramer rectangleMixedRight j) = e q * e rectangleMixedMatrix.det) :
      (τ * v) ^ 2 = e (mixedVelocityDenominator * q) := by
    rw [hv] at hScale
    have h : τ * v ^ 2 = e q := by
      apply mul_right_cancel₀ hDet₀
      linear_combination hScale
    rw [map_mul, ← h]
    change (τ * v) ^ 2 = τ * (τ * v ^ 2)
    ring
  exact ⟨hD, hτ₀, hRatio, hSolve _ _ 0 hCramerB (scale_cramerB e),
    hSolve _ _ 1 hCramerP (scale_cramerP e), hSolve _ _ 2 hCramerQ (scale_cramerQ e)⟩

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
