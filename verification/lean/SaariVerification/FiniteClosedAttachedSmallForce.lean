import SaariVerification.LaurentSignedReciprocalDefect

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 7000000 in
/-- In the subcritical regime, the first square and force corrections
are determined by the first correction in the small circular component. -/
theorem closed_attached_small_force_correction (s h : ℤ) (hh : 0 < h) (hhs : h < s)
    (X Y r : K⸨X⸩) (x y β γ : K) (hβ : β ≠ 0) (hSq : X * Y = r ^ 2)
    (hLead : x * y = β ^ 2) (hY : LaurentTermAt Y (2 * s) y) (hr : LaurentTermAt r s β)
    (hX' : LaurentTermAt (X - HahnSeries.single 0 x) s ((X - HahnSeries.single 0 x).coeff s))
    (hY' : LaurentTermAt (Y - HahnSeries.single (2 * s) y) (2 * s + h) γ) :
    let g := HahnSeries.single s β
    LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + h) (x * γ) ∧
    LaurentTermAt (X * r⁻¹ ^ 3 - HahnSeries.single (-3 * s) (x * β⁻¹ ^ 3))
      (-3 * s + h) (-(3 / 2 : K) * γ * (x ^ 2 * β⁻¹ ^ 5)) := by
  intro g
  let c : K⸨X⸩ := HahnSeries.single 0 x
  let v : K⸨X⸩ := HahnSeries.single (2 * s) y
  have hg : LaurentTermAt g s β := LaurentTermAt.single s β
  have hc : LaurentTermAt c 0 x := LaurentTermAt.const x
  have hRef : g ^ 2 = c * v := by
    rw [pow_two]
    dsimp only [g, c, v]
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, two_mul, ← pow_two, hLead]
  have hGap : LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + h) (x * γ) := by
    rw [← hSq, hRef]
    have he : X * Y - c * v = (X - c) * Y + c * (Y - v) := by ring
    rw [he]
    simpa only [zero_add] using
      ((hX'.mul hY).earlier (by omega : 2 * s + h < s + 2 * s)).add
        (show LaurentTermAt (c * (Y - v)) (2 * s + h) (x * γ) by
          simpa only [zero_add] using hc.mul hY')
  have hCube := (laurent_signed_reciprocal_defect s h β (x * γ) hβ r g hr hg hGap).1
  have hConst : c * g⁻¹ ^ 3 = HahnSeries.single (-3 * s) (x * β⁻¹ ^ 3) := by
    dsimp only [c, g]
    rw [laurent_single_inv s β hβ, HahnSeries.single_pow, HahnSeries.single_mul_single, zero_add]
    congr 1
    norm_num [nsmul_eq_mul] <;> ring
  refine ⟨hGap, ?_⟩
  rw [← hConst]
  have he : X * r⁻¹ ^ 3 - c * g⁻¹ ^ 3 = (X - c) * r⁻¹ ^ 3 + c * (r⁻¹ ^ 3 - g⁻¹ ^ 3) := by ring
  rw [he]
  have hA := (hX'.mul (hr.inv hβ).cube).earlier (by omega : -3 * s + h < s + 3 * -s)
  have hB : LaurentTermAt (c * (r⁻¹ ^ 3 - g⁻¹ ^ 3)) (-3 * s + h)
      (x * (-(3 / 2 : K) * β⁻¹ ^ 5 * (x * γ))) := by
    simpa only [zero_add] using hc.mul hCube
  convert hA.add hB using 1
  ring

end

end SaariVerification
