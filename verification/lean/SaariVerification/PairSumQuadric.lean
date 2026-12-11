import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import SaariVerification.Conic

/-!
If the three complementary partial potentials are constant, the pair
sums lie on a quadric. A rational chart with the first sum as its
parameter shows that the product of the three discriminants has
odd order along the section where the first sum vanishes.
-/
namespace SaariVerification

noncomputable section
open Polynomial

private theorem transcendental_ne_zero {F : Type*} [Field F] [Algebra ℂ F] {u : F}
    (hu : Transcendental ℂ u) : u ≠ 0 := by
  intro h
  apply (X_ne_zero (R := ℂ))
  apply (transcendental_iff_injective.mp hu)
  simpa only [aeval_X, map_zero] using h

private theorem transcendental_sub_div_ne_const {F : Type*} [Field F] [Algebra ℂ F] {u : F}
    (hu : Transcendental ℂ u) (a b c : ℂ) :
    u + algebraMap ℂ F a / u + algebraMap ℂ F b ≠ algebraMap ℂ F c := by
  intro h
  have he : u ^ 2 + algebraMap ℂ F (b - c) * u + algebraMap ℂ F a = 0 := by
    field_simp [transcendental_ne_zero hu] at h
    rw [map_sub]
    linear_combination h
  have hp : X ^ 2 + C (b - c) * X + C a = (0 : ℂ[X]) := by
    apply (transcendental_iff_injective.mp hu)
    simpa only [map_add, map_mul, map_pow, map_zero, aeval_X, aeval_C] using he
  have hc := congrArg (fun p : ℂ[X] => p.coeff 2) hp
  simp [coeff_add, coeff_X_pow, coeff_C_mul] at hc

/-- This rational chart has the two parameters (x) and
    ((y-c_2)+i(z-c_3)). The discriminant product is not a square in
    its rational function field. -/
theorem pairSumQuadric_discriminant_nonsquare {F : Type*} [Field F] [Algebra ℂ F]
    (U : F) (hU : Transcendental ℂ U) {c₁ c₂ c₃ I : ℝ} (hc₁ : c₁ ≠ 0) :
    let L := RatFunc F
    let C₂ : ℂ →+* L := (RatFunc.C : F →+* L).comp (algebraMap ℂ F)
    ∃ x y z : L,
      x = RatFunc.X ∧
      y - C₂ c₂ + C₂ Complex.I * (z - C₂ c₃) = RatFunc.C U ∧
      (x - C₂ c₁) ^ 2 + (y - C₂ c₂) ^ 2 + (z - C₂ c₃) ^ 2 =
        C₂ ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) ∧
      ¬ IsSquare (x * (x - 4 * C₂ c₁) *
        (y * (y - 4 * C₂ c₂)) * (z * (z - 4 * C₂ c₃))) := by
  let a : ℂ →+* F := algebraMap ℂ F
  let D : F[X] := C (a ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ)) -
    (X - C (a c₁)) ^ 2
  let B : F[X] := C U
  let W : F[X] := D * C U⁻¹
  let Y : F[X] := C (a c₂) + (B + W) * C (a (2 : ℂ)⁻¹)
  let Z : F[X] := C (a c₃) + (B - W) * C (a (2 * Complex.I)⁻¹)
  let m := algebraMap F[X] (RatFunc F)
  let C₂ : ℂ →+* RatFunc F := (RatFunc.C : F →+* RatFunc F).comp a
  let k : ℂ →+* F[X] := C.comp a
  have hm (v : ℂ) : m (k v) = C₂ v := RatFunc.algebraMap_C (a v)
  have hb : B * W = D := by
    change C U * (D * C U⁻¹) = D
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ (transcendental_ne_zero hU), map_one, mul_one]
  have hsum : Y - k c₂ + k Complex.I * (Z - k c₃) = B := by
    have h₁ : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ Complex.I_ne_zero, mul_one]
    have h₂ : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    have hk₁ : k Complex.I * k (2 * Complex.I)⁻¹ = k (2 : ℂ)⁻¹ := by rw [← map_mul, h₁]
    have hk₂ : k (2 : ℂ)⁻¹ + k (2 : ℂ)⁻¹ = 1 := by rw [← map_add, h₂, map_one]
    change k c₂ + (B + W) * k (2 : ℂ)⁻¹ - k c₂ +
      k Complex.I * (k c₃ + (B - W) * k (2 * Complex.I)⁻¹ - k c₃) = B
    linear_combination (B - W) * hk₁ + B * hk₂
  have hsq : (Y - k c₂) ^ 2 + (Z - k c₃) ^ 2 = D := by
    have h₁ : (2 * Complex.I : ℂ)⁻¹ ^ 2 = -((2 : ℂ)⁻¹ ^ 2) := by
      simp only [mul_inv, mul_pow, ← inv_pow, Complex.I_sq]
      norm_num
    have h₂ : ((2 : ℂ)⁻¹ ^ 2) * 4 = 1 := by norm_num
    have hk₁ : (k (2 * Complex.I)⁻¹) ^ 2 = -((k (2 : ℂ)⁻¹) ^ 2) := by
      rw [← map_pow, h₁, map_neg, map_pow]
    have hk₂ : (k (2 : ℂ)⁻¹) ^ 2 * 4 = 1 := by
      rw [← map_ofNat k 4, ← map_pow, ← map_mul, h₂, map_one]
    change (k c₂ + (B + W) * k (2 : ℂ)⁻¹ - k c₂) ^ 2 +
      (k c₃ + (B - W) * k (2 * Complex.I)⁻¹ - k c₃) ^ 2 = D
    linear_combination (B - W) ^ 2 * hk₁ + B * W * hk₂ + hb
  have hD (t : F) : D.eval t =
      a ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) - (t - a c₁) ^ 2 := by
    simp [D]
  let δ : ℂ := ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) - (c₁ : ℂ) ^ 2
  have hD₀ : D.eval 0 = a δ := by
    rw [hD, zero_sub, neg_sq, ← map_pow, ← map_sub]
  have hY (c : ℂ) : Y.eval 0 ≠ a c := by
    intro h
    have he : Y.eval 0 = a c₂ + (U + a δ * U⁻¹) * a (2 : ℂ)⁻¹ := by
      simp only [Y, B, W, eval_add, eval_mul, eval_C, hD₀]
    have h₂ : a ((2 : ℂ)⁻¹) = (2 : F)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    have hc : U + a δ / U + a (2 * c₂) = a (2 * c) := by
      rw [he, h₂] at h
      simp only [div_eq_mul_inv, map_mul, map_ofNat]
      have hne : (2 : F) ≠ 0 := by
        rw [← map_ofNat a 2]
        exact (map_ne_zero_iff a a.injective).mpr (by norm_num)
      have hinv : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ hne
      linear_combination 2 * h - (U + a δ * U⁻¹) * hinv
    exact transcendental_sub_div_ne_const hU δ (2 * c₂) (2 * c) hc
  have hZ (c : ℂ) : Z.eval 0 ≠ a c := by
    intro h
    have he : Z.eval 0 = a c₃ + (U - a δ * U⁻¹) * a (2 * Complex.I)⁻¹ := by
      simp only [Z, B, W, eval_add, eval_sub, eval_mul, eval_C, hD₀]
    have hinv : a (2 * Complex.I) * a (2 * Complex.I)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), map_one]
    have hc : U + a (-δ) / U + a (2 * Complex.I * c₃) = a (2 * Complex.I * c) := by
      rw [he] at h
      rw [map_mul a (2 * Complex.I) c₃, map_mul a (2 * Complex.I) c,
        map_neg, div_eq_mul_inv]
      linear_combination a (2 * Complex.I) * h - (U - a δ * U⁻¹) * hinv
    exact transcendental_sub_div_ne_const hU (-δ) (2 * Complex.I * c₃) (2 * Complex.I * c) hc
  let P := (X - 4 * k c₁) * (Y * (Y - 4 * k c₂)) * (Z * (Z - 4 * k c₃))
  have hP : P.eval 0 ≠ 0 := by
    have h₁ : a (c₁ : ℂ) ≠ 0 := by
      exact (map_ne_zero_iff a a.injective).mpr (Complex.ofReal_ne_zero.mpr hc₁)
    have hY₀ := hY 0
    have hY₄ := hY (4 * c₂)
    have hZ₀ := hZ 0
    have hZ₄ := hZ (4 * c₃)
    simp only [map_zero, map_mul, map_ofNat] at hY₀ hY₄ hZ₀ hZ₄
    have h₄ : (4 : F) ≠ 0 := by
      rw [← map_ofNat a 4]
      exact (map_ne_zero_iff a a.injective).mpr (by norm_num)
    simp [P, k, h₁, h₄, hY₀, hZ₀, sub_ne_zero.mpr hY₄, sub_ne_zero.mpr hZ₄]
  refine ⟨RatFunc.X, m Y, m Z, rfl, ?_, ?_, ?_⟩
  · simpa only [map_add, map_sub, map_mul, hm, B, RatFunc.algebraMap_C] using congrArg m hsum
  · have he : (X - k c₁) ^ 2 + (Y - k c₂) ^ 2 + (Z - k c₃) ^ 2 =
        k ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ) := by
      rw [add_assoc, hsq]
      change (X - C (a c₁)) ^ 2 +
        (C (a ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ)) - (X - C (a c₁)) ^ 2) = _
      change _ = C (a ((4 * I + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 : ℝ) : ℂ))
      ring
    simpa only [map_add, map_sub, map_pow, hm, RatFunc.algebraMap_X] using congrArg m he
  · have hn := simple_zero_nonsquare P (1 : F[X]) hP one_ne_zero
    rw [map_one, one_pow, div_one] at hn
    change ¬ IsSquare (m (X * P)) at hn
    simp only [P, map_mul, map_sub, map_ofNat, hm, RatFunc.algebraMap_X] at hn
    simpa only [mul_assoc] using hn

end
end SaariVerification
