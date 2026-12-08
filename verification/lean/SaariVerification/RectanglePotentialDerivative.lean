import Mathlib.Analysis.SpecialFunctions.Sqrt
import SaariVerification.Rectangles

namespace SaariVerification

/-- The normalized rectangle curve decreases in potential on the
short-to-long aspect-ratio interval. -/
theorem hasDerivAt_rectanglePotential {t : ℝ} (ht : 0 < t) :
    HasDerivAt rectanglePotential (2 * (t ^ 3 - 1) / (t ^ 2 * Real.sqrt (1 + t ^ 2))) t := by
  let s := Real.sqrt (1 + t ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hBase : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).const_add 1
  have hSqrt : HasDerivAt (fun z : ℝ => Real.sqrt (1 + z ^ 2)) ((1 / (2 * s)) * (2 * t)) t := by
    exact (Real.hasDerivAt_sqrt (show (1 + t ^ 2 : ℝ) ≠ 0 by positivity)).comp t hBase
  have hInv := (hasDerivAt_id t).inv ht.ne'
  have he := ((hSqrt.mul (hInv.const_add 1)).add_const 1).const_mul 2
  convert he using 1
  change 2 * (t ^ 3 - 1) / (t ^ 2 * s) =
    2 * (((1 / (2 * s)) * (2 * t)) * (1 + t⁻¹) + s * (-(1 : ℝ) / t ^ 2))
  have hs₂ : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hs.ne', ht.ne']
  linear_combination 4 * t ^ 3 * s * hs₂

/-- At a nonsquare rectangle there is a shape variation with nonzero
normalized potential differential. -/
theorem deriv_rectanglePotential_neg {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    deriv rectanglePotential t < 0 := by
  rw [(hasDerivAt_rectanglePotential ht).deriv]
  have hCubed : t ^ 3 < 1 := by
    simpa using pow_lt_pow_left₀ ht₁ ht.le (by decide : (3 : ℕ) ≠ 0)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hCubed)) (by positivity)

end SaariVerification
