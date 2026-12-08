import SaariVerification.RectangleMixedMatrix
import SaariVerification.RectangleRationalInertiaRows

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial Matrix MixedMatrix
open scoped Matrix

noncomputable section

/-- The rational half-side chart gives a common denominator for the three reciprocals. -/
theorem rationalRectangle_reciprocal_numerators (u : ℂ) (h₀ : u ≠ 0) (hm : u - 1 ≠ 0) (hp : u + 1 ≠ 0) (hd : u ^ 2 + 1 ≠ 0) :
    let l := 4 * u * (u - 1) * (u + 1) * (u ^ 2 + 1)
    l * (2 * (1 - u ^ 2))⁻¹ = -2 * u * (u ^ 2 + 1) ∧
      l * (2 * (2 * u))⁻¹ = (u - 1) * (u + 1) * (u ^ 2 + 1) ∧
      l * (2 * (1 + u ^ 2))⁻¹ = 2 * u * (u - 1) * (u + 1) := by
  intro l
  have hSide : 1 - u ^ 2 = -(u - 1) * (u + 1) := by ring
  have hA : 2 * (1 - u ^ 2) ≠ 0 := by
    rw [hSide]; exact mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.mpr hm) hp)
  have hB : 2 * (2 * u) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h₀)
  have hD : 2 * (1 + u ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (by rwa [add_comm])
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hA
    rw [mul_assoc, inv_mul_cancel₀ hA, mul_one]
    dsimp only [l]
    ring
  · apply mul_right_cancel₀ hB
    rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]
    dsimp only [l]
    ring
  · apply mul_right_cancel₀ hD
    rw [mul_assoc, inv_mul_cancel₀ hD, mul_one]
    dsimp only [l]
    ring

set_option maxHeartbeats 3000000 in
/-- In the mixed branch the physical tests satisfy the integer polynomial
linear system after specialization at the real rectangle parameter. -/
theorem rectangleMixedMatrix_mulVec (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (B C₀ P Q : ℂ)
    (hB : B ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hTests : ∀ n, 0 < n → n ≤ 7 → MvPolynomial.eval (![B, C₀, P, Q] : Fin 4 → ℂ)
      (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0) :
    let e := eval₂RingHom (Int.castRingHom ℂ) (t : ℂ)
    (rectangleMixedMatrix.map e) *ᵥ (![B ^ 2, P ^ 2, Q ^ 2] : Fin 3 → ℂ) = fun i => e (rectangleMixedRight i) := by
  intro e
  let u := (t : ℂ)
  let a₁ := 1 - u ^ 2
  let b₁ := 2 * u
  let d₁ := u ^ 2 + 1
  let l := 4 * u * (u - 1) * (u + 1) * d₁
  let s := b₁ ^ 3
  let ρ := -a₁ ^ 3 / s
  let h := (2 * a₁)⁻¹
  let k := (2 * b₁)⁻¹
  let g := (2 * (1 + u ^ 2))⁻¹
  have h₀ : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hm : u - 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (sub_ne_zero.mpr ht₁.ne)
  have hp : u + 1 ≠ 0 := by dsimp only [u]; exact_mod_cast (show t + 1 ≠ 0 by positivity)
  have hd : d₁ ≠ 0 := by dsimp only [d₁, u]; exact_mod_cast (show t ^ 2 + 1 ≠ 0 by positivity)
  have ha : a₁ ≠ 0 := by rw [show a₁ = -(u - 1) * (u + 1) by dsimp [a₁]; ring]; exact mul_ne_zero (neg_ne_zero.mpr hm) hp
  have hb : b₁ ≠ 0 := mul_ne_zero (by norm_num) h₀
  have hs : s ≠ 0 := pow_ne_zero 3 hb
  obtain ⟨h₂, h₄, h₅⟩ := rationalRectangle_inertia_rows t ht ht₁ B C₀ P Q hTests
  have hLinear : B * k ^ 3 + C₀ * h ^ 3 = 0 := (mul_eq_zero.mp h₅).resolve_left (mul_ne_zero hP hQ)
  have hRatio : C₀ = ρ * B := rectangle_mixed_ratio_of_linear_constraint a₁ b₁ B C₀ ha hb hLinear
  have hRho : s * ρ = -a₁ ^ 3 := by dsimp only [ρ]; rw [mul_comm, div_mul_cancel₀ _ hs]
  have hRhoSq : (a₁ ^ 3) ^ 2 = s ^ 2 * ρ ^ 2 := by rw [← mul_pow, hRho, neg_sq]
  have hRhoCube : a₁ ^ 3 = -(s * ρ) := by rw [hRho, neg_neg]
  have hX : e X = u := eval₂_X _ _
  have hL : e L = l := by simp only [L, d, l, d₁, map_mul, map_ofNat, map_sub, map_add, map_pow, map_one, hX]
  obtain ⟨hH, hK, hG⟩ := rationalRectangle_reciprocal_numerators u h₀ hm hp hd
  have hH' : e H = l * h := by
    rw [hH]
    simp only [H, d, map_mul, map_neg, map_ofNat, map_add, map_pow, map_one, hX]
  have hK' : e K = l * k := by
    rw [hK]
    simp only [K, d, map_mul, map_sub, map_add, map_pow, map_one, hX]
  have hG' : e G = l * g := by
    rw [hG]
    simp only [G, map_mul, map_ofNat, map_sub, map_add, map_pow, map_one, hX]
  have hA : e a = a₁ := by simp only [a, a₁, map_sub, map_one, map_pow, hX]
  have hB' : e b = b₁ := by simp only [b, b₁, map_mul, map_ofNat, hX]
  have hBeta : e β = s := by simp only [β, s, map_pow, hB']
  funext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]
    change e secondRowB * B ^ 2 + e secondRowMode * P ^ 2 + e secondRowMode * Q ^ 2 = e secondRight
    simp only [secondRowB, secondRowMode, secondRight, map_add, map_mul, map_ofNat, map_pow, hL, hH', hK', hG', hA, hB', hBeta]
    rw [hRhoSq]
    change b₁ ^ 2 * B ^ 2 + a₁ ^ 2 * C₀ ^ 2 + P ^ 2 + Q ^ 2 = (h + k + g) / 2 at h₂
    rw [hRatio] at h₂
    linear_combination 2 * l * s ^ 2 * h₂
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]
    change e fourthRowB * B ^ 2 + e fourthRowP * P ^ 2 + e fourthRowQ * Q ^ 2 = e fourthRight
    simp only [fourthRowB, fourthRowP, fourthRowQ, fourthRight, map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow,
      hL, hH', hK', hG', hA, hB', hBeta]
    rw [hRhoSq, hRhoCube]
    change b₁ ^ 2 * (12 * g ^ 5 * a₁ ^ 2 - g ^ 3 - k ^ 3) * B ^ 2 +
      24 * g ^ 5 * a₁ ^ 2 * b₁ ^ 2 * B * C₀ +
      a₁ ^ 2 * (12 * g ^ 5 * b₁ ^ 2 - g ^ 3 - h ^ 3) * C₀ ^ 2 + (2 * h ^ 3 - k ^ 3) * P ^ 2 +
      (2 * k ^ 3 - h ^ 3) * Q ^ 2 = -2 * (a₁ ^ 2 * (h ^ 3 + g ^ 3) ^ 2 + b₁ ^ 2 * (k ^ 3 + g ^ 3) ^ 2) at h₄
    rw [hRatio] at h₄
    linear_combination l ^ 6 * s ^ 2 * h₄
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply]
    change e mixedSeventhRowB * B ^ 2 + e mixedSeventhRowP * P ^ 2 + e mixedSeventhRowQ * Q ^ 2 = e (-mixedSeventhRowConstant)
    rw [map_neg]
    have hTest := hTests 7 (by decide) (by decide)
    rw [hRatio] at hTest
    have he := mixedSeventhRow_vanishes t ht ht₁ B P Q hB hP hQ hTest
    change e mixedSeventhRowConstant + e mixedSeventhRowB * B ^ 2 + e mixedSeventhRowP * P ^ 2 + e mixedSeventhRowQ * Q ^ 2 = 0 at he
    linear_combination he

end

end SaariVerification.NewtonianTrajectory.RectangleCertificate
