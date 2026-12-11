import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace SaariVerification

private theorem positive_triangle_force_real_zero
    (p q r rate x y z : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hRate : 0 ≤ rate)
    (hCenter : x + y + z = 0)
    (hx : rate * x = (y - x) * p + (z - x) * q)
    (hy : rate * y = (x - y) * p + (z - y) * r)
    (hz : rate * z = (x - z) * q + (y - z) * r) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hEnergy : rate * (x ^ 2 + y ^ 2 + z ^ 2) + p * (x - y) ^ 2 + q * (x - z) ^ 2 + r * (y - z) ^ 2 = 0 := by
    linear_combination x * hx + y * hy + z * hz
  have hK : 0 ≤ rate * (x ^ 2 + y ^ 2 + z ^ 2) := mul_nonneg hRate (by positivity)
  have hP : 0 ≤ p * (x - y) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
  have hQ : 0 ≤ q * (x - z) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have hR : 0 ≤ r * (y - z) ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have hXY : x = y := by
    have h : p * (x - y) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp h).resolve_left hp.ne'))
  have hXZ : x = z := by
    have h : q * (x - z) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp h).resolve_left hq.ne'))
  have hX : x = 0 := by linarith
  exact ⟨hX, hXY.symm.trans hX, hXZ.symm.trans hX⟩

/-- A complex centered triangle with positive real reciprocal-force
weights has no nonzero vector with a nonnegative real force multiplier. -/
theorem positive_triangle_force_nonnegative_multiplier_zero
    (p q r rate : ℝ) (x y z : ℂ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hRate : 0 ≤ rate)
    (hCenter : x + y + z = 0)
    (hx : (rate : ℂ) * x = (y - x) * (p : ℂ) + (z - x) * (q : ℂ))
    (hy : (rate : ℂ) * y = (x - y) * (p : ℂ) + (z - y) * (r : ℂ))
    (hz : (rate : ℂ) * z = (x - z) * (q : ℂ) + (y - z) * (r : ℂ)) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hReCenter := congrArg Complex.re hCenter
  have hImCenter := congrArg Complex.im hCenter
  have hRe := positive_triangle_force_real_zero p q r rate x.re y.re z.re hp hq hr hRate
    (by simpa only [Complex.add_re, Complex.zero_re] using hReCenter)
    (by simpa [Complex.mul_re, Complex.sub_re, Complex.add_re] using congrArg Complex.re hx)
    (by simpa [Complex.mul_re, Complex.sub_re, Complex.add_re] using congrArg Complex.re hy)
    (by simpa [Complex.mul_re, Complex.sub_re, Complex.add_re] using congrArg Complex.re hz)
  have hIm := positive_triangle_force_real_zero p q r rate x.im y.im z.im hp hq hr hRate
    (by simpa only [Complex.add_im, Complex.zero_im] using hImCenter)
    (by simpa [Complex.mul_im, Complex.sub_im, Complex.add_im] using congrArg Complex.im hx)
    (by simpa [Complex.mul_im, Complex.sub_im, Complex.add_im] using congrArg Complex.im hy)
    (by simpa [Complex.mul_im, Complex.sub_im, Complex.add_im] using congrArg Complex.im hz)
  exact ⟨Complex.ext hRe.1 hIm.1, Complex.ext hRe.2.1 hIm.2.1, Complex.ext hRe.2.2 hIm.2.2⟩

end SaariVerification
