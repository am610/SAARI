import Mathlib.Tactic

/-!
The four square-root classes in a biquadratic extension are independent.
-/
namespace SaariVerification

private theorem square_root_affine_zero {K F : Type*} [Field K] [Field F]
    (f : K →+* F) (a : K) (s : F) (ha : ¬IsSquare a) (hs : s ^ 2 = f a)
    (u v : K) (h : f u + f v * s = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv
    have hvF := (map_ne_zero_iff f f.injective).mpr hv
    have hRoot : s = f (-u / v) := by
      rw [map_div₀, map_neg]
      apply (eq_div_iff hvF).mpr
      linear_combination h
    apply ha
    apply (isSquare_iff_exists_sq a).mpr
    refine ⟨-u / v, f.injective ?_⟩
    rw [← hs, hRoot, map_pow]
  exact ⟨f.injective (by simpa only [hv, map_zero, zero_mul, add_zero] using h), hv⟩

/-- If the two radicands and their product are nonsquares, a
    relation in the four square-root classes has zero coefficients. -/
theorem biquadratic_coefficients_eq_zero {K F : Type*} [Field K] [CharZero K] [Field F]
    (f : K →+* F) (a b : K) (s t : F)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (hab : ¬IsSquare (a * b))
    (hs : s ^ 2 = f a) (ht : t ^ 2 = f b)
    (u v w x : K) (h : f u + f v * s + (f w + f x * s) * t = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ x = 0 := by
  by_cases hDen : f w + f x * s = 0
  · obtain ⟨hw, hx⟩ := square_root_affine_zero f a s ha hs w x hDen
    obtain ⟨hu, hv⟩ := square_root_affine_zero f a s ha hs u v (by rw [hDen, zero_mul, add_zero] at h; exact h)
    exact ⟨hu, hv, hw, hx⟩
  · exfalso
    let N := w ^ 2 - x ^ 2 * a
    have hN : N ≠ 0 := by
      intro hZero
      by_cases hx : x = 0
      · have hw : w = 0 := by
          simpa only [N, hx, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]
            using hZero
        exact hDen (by simp only [hw, hx, map_zero, zero_mul, add_zero])
      · apply ha
        apply (isSquare_iff_exists_sq a).mpr
        refine ⟨w / x, ?_⟩
        rw [div_pow, eq_div_iff (pow_ne_zero 2 hx)]
        dsimp only [N] at hZero
        linear_combination -hZero
    let p := (v * x * a - u * w) / N
    let q := (u * x - v * w) / N
    have hNorm : f N * t =
        f (v * x * a - u * w) + f (u * x - v * w) * s := by
      simp only [N, map_sub, map_mul, map_pow]
      linear_combination (f w - f x * s) * h + ((f x) ^ 2 * t + f v * f x) * hs
    have hForm : t = f p + f q * s := by
      apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hN)
      rw [hNorm]
      simp only [p, q, map_div₀]
      have hNZ := (map_ne_zero_iff f f.injective).mpr hN
      field_simp [hNZ]
    have hSquare : f (p ^ 2 + q ^ 2 * a - b) + f (2 * p * q) * s = 0 := by
      rw [hForm] at ht
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination ht - (f q) ^ 2 * hs
    obtain ⟨hConst, hMixed⟩ := square_root_affine_zero f a s ha hs _ _ hSquare
    have hTwo : (2 : K) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp hMixed with hp | hq
    · have hp' := (mul_eq_zero.mp hp).resolve_left hTwo
      apply hab
      apply (isSquare_iff_exists_sq (a * b)).mpr
      refine ⟨a * q, ?_⟩
      rw [hp', zero_pow (by decide : 2 ≠ 0), zero_add] at hConst
      linear_combination -a * hConst
    · apply hb
      apply (isSquare_iff_exists_sq b).mpr
      refine ⟨p, ?_⟩
      rw [hq, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hConst
      linear_combination -hConst

end SaariVerification
