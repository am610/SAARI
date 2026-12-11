import SaariVerification.RectangleZeroPZeroBParameter
import SaariVerification.RectangleZeroPZeroBCertificates
import SaariVerification.RectangleTwoSquareRecurrence

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

noncomputable section

def zeroPZeroBSixthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 25 * 16 ^ 6 / (1024 * 720)
def zeroPZeroBEighthScale : ℤ := (-16 * (Nat.factorial 11 : ℤ)) ^ 35 * 16 ^ 8 / (32768 * 40320)

def zeroPZeroBSixthFactor : ℤ[X] :=
  C zeroPZeroBSixthScale * X ^ 24 * (X - 1) ^ 52 * (X + 1) ^ 36 * (X ^ 2 + 1) ^ 24 * zeroPZeroBDeterminantFactor ^ 4

def zeroPZeroBEighthFactor : ℤ[X] :=
  C zeroPZeroBEighthScale * X ^ 33 * (X - 1) ^ 73 * (X + 1) ^ 49 * (X ^ 2 + 1) ^ 33 * zeroPZeroBDeterminantFactor ^ 5

def zeroPZeroBDeterminantAt (t : ℤ) : ℤ :=
  t ^ 8 + 2 * t ^ 7 + 8 * t ^ 6 + 18 * t ^ 5 + 38 * t ^ 4 + 18 * t ^ 3 + 8 * t ^ 2 + 2 * t + 1

def zeroPZeroBVelocityDenominatorAt (t : ℤ) : ℤ :=
  16 * t * (t - 1) ^ 7 * (t + 1) ^ 3 * (t ^ 2 + 1) * zeroPZeroBDeterminantAt t

def zeroPZeroBCSquareAt (t : ℤ) : ℤ :=
  zeroPZeroBVelocityDenominatorAt t *
    ((t ^ 2 + 1) ^ 2 * evaluateCoefficients (RingHom.id ℤ) t pZeroCriticalParameterCoefficients)

def zeroPZeroBQSquareAt (t : ℤ) : ℤ :=
  zeroPZeroBVelocityDenominatorAt t *
    (-((t - 1) ^ 2 * (t + 1) ^ 2 * evaluateCoefficients (RingHom.id ℤ) t zeroPZeroBQNumeratorCoefficients))

def zeroPZeroBExpectedSixthAt (t : ℤ) : ℤ :=
  zeroPZeroBSixthScale * t ^ 24 * (t - 1) ^ 52 * (t + 1) ^ 36 * (t ^ 2 + 1) ^ 24 *
    zeroPZeroBDeterminantAt t ^ 4 * evaluateCoefficients (RingHom.id ℤ) t zeroPZeroBLeftCoefficients

def zeroPZeroBExpectedEighthAt (t : ℤ) : ℤ :=
  zeroPZeroBEighthScale * t ^ 33 * (t - 1) ^ 73 * (t + 1) ^ 49 * (t ^ 2 + 1) ^ 33 *
    zeroPZeroBDeterminantAt t ^ 5 * evaluateCoefficients (RingHom.id ℤ) t zeroPZeroBRightCoefficients

private theorem eval_polynomialOfCoefficients (cs : List ℤ) (t : ℤ) :
    (polynomialOfCoefficients cs).eval t = evaluateCoefficients (RingHom.id ℤ) t cs :=
  eval₂_polynomialOfCoefficients _ _ _

private theorem zeroPZeroBDeterminant_eval (t : ℤ) : zeroPZeroBDeterminantFactor.eval t = zeroPZeroBDeterminantAt t := by
  simp [zeroPZeroBDeterminantFactor, zeroPZeroBDeterminantAt, eval_add, eval_mul, eval_pow]

theorem zeroPZeroBVelocityDenominator_eval (t : ℤ) : zeroPZeroBVelocityDenominator.eval t = zeroPZeroBVelocityDenominatorAt t := by
  simp [zeroPZeroBVelocityDenominator, zeroPZeroBVelocityDenominatorAt, eval_mul, eval_pow, eval_sub, eval_add,
    zeroPZeroBDeterminant_eval]

theorem zeroPZeroBCSquare_eval (t : ℤ) : zeroPZeroBScaledCSquare.eval t = zeroPZeroBCSquareAt t := by
  simp [zeroPZeroBScaledCSquare, zeroPZeroBCSquareAt, eval_mul, eval_pow, eval_add,
    zeroPZeroBVelocityDenominator_eval, eval_polynomialOfCoefficients]

theorem zeroPZeroBQSquare_eval (t : ℤ) : zeroPZeroBScaledQSquare.eval t = zeroPZeroBQSquareAt t := by
  simp [zeroPZeroBScaledQSquare, zeroPZeroBQSquareAt, eval_mul, eval_pow, eval_neg, eval_sub, eval_add,
    zeroPZeroBVelocityDenominator_eval, eval_polynomialOfCoefficients]

theorem zeroPZeroBExpectedSixth_eval (t : ℤ) :
    (zeroPZeroBSixthFactor * polynomialOfCoefficients zeroPZeroBLeftCoefficients).eval t = zeroPZeroBExpectedSixthAt t := by
  simp [zeroPZeroBSixthFactor, zeroPZeroBExpectedSixthAt, eval_mul, eval_pow, eval_sub, eval_add,
    zeroPZeroBDeterminant_eval, eval_polynomialOfCoefficients]

theorem zeroPZeroBExpectedEighth_eval (t : ℤ) :
    (zeroPZeroBEighthFactor * polynomialOfCoefficients zeroPZeroBRightCoefficients).eval t = zeroPZeroBExpectedEighthAt t := by
  simp [zeroPZeroBEighthFactor, zeroPZeroBExpectedEighthAt, eval_mul, eval_pow, eval_sub, eval_add,
    zeroPZeroBDeterminant_eval, eval_polynomialOfCoefficients]

private theorem factors_nonzero (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    e zeroPZeroBSixthFactor ≠ 0 ∧ e zeroPZeroBEighthFactor ≠ 0 := by
  intro e
  let u := (t : ℂ)
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hMinus : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hPlus : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hD : u ^ 2 + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have hT : e zeroPZeroBDeterminantFactor ≠ 0 := zeroPZeroBDeterminantFactor_ne_zero t ht
  have hSix : (zeroPZeroBSixthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hEight : (zeroPZeroBEighthScale : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
  have hX : e X = u := eval₂_X _ _
  have hCast (c : ℤ) : e (C c) = (c : ℂ) := eval₂_C _ _
  constructor
  · simp only [zeroPZeroBSixthFactor, map_mul, map_pow, map_sub, map_add, map_one, hX, hCast]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hSix (pow_ne_zero _ h₀)) (pow_ne_zero _ hMinus)) (pow_ne_zero _ hPlus)) (pow_ne_zero _ hD)) (pow_ne_zero _ hT)
  · simp only [zeroPZeroBEighthFactor, map_mul, map_pow, map_sub, map_add, map_one, hX, hCast]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hEight (pow_ne_zero _ h₀)) (pow_ne_zero _ hMinus)) (pow_ne_zero _ hPlus)) (pow_ne_zero _ hD)) (pow_ne_zero _ hT)

/-- Exact replay of the two stored remainder identities excludes the
chart with `B = P = 0` at every positive physical rectangle. -/
theorem zeroPZeroB_exclusion_of_remainder_identities
    (h₆ : integerTwoSquareRemainder zeroPZeroBScaledCSquare zeroPZeroBScaledQSquare zeroPZeroBVelocityDenominator 1 3 6 =
      twoSquareEmbed _ _ (zeroPZeroBSixthFactor * polynomialOfCoefficients zeroPZeroBLeftCoefficients))
    (h₈ : integerTwoSquareRemainder zeroPZeroBScaledCSquare zeroPZeroBScaledQSquare zeroPZeroBVelocityDenominator 1 3 8 =
      twoSquareEmbed _ _ (zeroPZeroBEighthFactor * polynomialOfCoefficients zeroPZeroBRightCoefficients))
    (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (C Q : ℂ)
    (hTests : ∀ n, 0 < n → n ≤ 10 → MvPolynomial.eval (![0, C, 0, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) : False := by
  have h₂₄ (n : ℕ) (hn : n = 2 ∨ n = 4) := hTests n (by omega) (by omega)
  obtain ⟨_, hC, hQ⟩ := rationalRectangle_zeroPZeroB_scaledSquares t ht ht₁ C Q h₂₄
  have hModes : twoVelocityModes 1 3 C Q = (![0, C, 0, Q] : Fin 4 → ℂ) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨g, hg, hZero⟩ := integerTwoSquareRemainder_vanishes _ _ _ t ht ht₁ 1 3 C Q hC.symm hQ.symm
    (by simpa only [hModes] using hTests)
  obtain ⟨hf₆, hf₈⟩ := factors_nonzero t ht ht₁
  have hMap p : g (twoSquareEmbed _ _ p) = eval₂RingHom (Int.castRingHom ℂ) (t : ℂ) p :=
    DFunLike.congr_fun hg p
  have h₆' := hZero 6 (by decide) (by decide)
  have h₈' := hZero 8 (by decide) (by decide)
  rw [h₆, hMap, map_mul] at h₆'
  rw [h₈, hMap, map_mul] at h₈'
  exact zeroPZeroB_no_common_complex_root _ ((mul_eq_zero.mp h₆').resolve_left hf₆)
    ((mul_eq_zero.mp h₈').resolve_left hf₈)

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
