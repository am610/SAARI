import SaariVerification.GramChart
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace SaariVerification

private theorem doubledGram_scale_shift {R : Type*} [CommRing R]
    (a b c d e f scale s : R) :
    doubledGram (scale * a) (scale * b + s) (scale * c) (scale * d + s) (scale * e) (scale * f + s) =
      scale ^ 3 * doubledGram a b c d e f + scale ^ 2 * (2 * (4 * c * e - (c + e - a) ^ 2)) * s := by
  unfold doubledGram
  ring

/-- The rank-two Gram equation has a transverse variation within the
fixed-inertia slice of the six squared-length coordinates. -/
theorem doubledGram_transverse_at_fixed_inertia {a b c d e f : ℝ}
    (hGram : doubledGram a b c d e f = 0) (hI : a + b + c + d + e + f ≠ 0)
    (hMinor : 0 < 4 * c * e - (c + e - a) ^ 2) :
    let I := a + b + c + d + e + f
    let scale : ℝ → ℝ := fun s => 1 - 3 / I * s
    (∀ s, scale s * a + (scale s * b + s) + scale s * c +
      (scale s * d + s) + scale s * e + (scale s * f + s) = I) ∧
    HasDerivAt (fun s => doubledGram (scale s * a) (scale s * b + s) (scale s * c)
      (scale s * d + s) (scale s * e) (scale s * f + s))
      (2 * (4 * c * e - (c + e - a) ^ 2)) 0 ∧
    0 < 2 * (4 * c * e - (c + e - a) ^ 2) := by
  intro I scale
  let v := 2 * (4 * c * e - (c + e - a) ^ 2)
  have hCoeff : 3 / I * I = (3 : ℝ) := div_mul_cancel₀ _ hI
  refine ⟨fun s => ?_, ?_, mul_pos (by norm_num) hMinor⟩
  · calc
      _ = I + (3 - 3 / I * I) * s := by dsimp only [scale, I]; ring
      _ = I := by rw [hCoeff, sub_self, zero_mul, add_zero]
  · have hScale : HasDerivAt scale (-(3 / I)) 0 := by
      simpa only [scale, id_eq, one_mul, mul_comm] using (((hasDerivAt_id (0 : ℝ)).mul_const (3 / I)).const_sub 1)
    have hDeriv := (((hScale.pow 2).mul_const v).mul (hasDerivAt_id (0 : ℝ)))
    have he : (fun s => doubledGram (scale s * a) (scale s * b + s) (scale s * c)
        (scale s * d + s) (scale s * e) (scale s * f + s)) = fun s => scale s ^ 2 * v * s := by
      funext s
      rw [doubledGram_scale_shift, hGram, mul_zero, zero_add]
    rw [he]
    simpa only [scale, id_eq, mul_zero, sub_zero, one_pow, one_mul, mul_one, zero_add] using hDeriv

end SaariVerification
