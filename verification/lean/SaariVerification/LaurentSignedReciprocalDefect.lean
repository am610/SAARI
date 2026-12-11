import SaariVerification.InfinityLaurentNewtonForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

variable {K : Type*} [Field K]

/-- A monomial has its specified coefficient at its sole possible degree. -/
theorem LaurentTermAt.single (s : ℤ) (β : K) :
    LaurentTermAt (HahnSeries.single s β) s β := by
  have h : ∀ j < s, (HahnSeries.single s β : K⸨X⸩).coeff j = 0 :=
    fun _ hj => HahnSeries.coeff_single_of_ne (ne_of_lt hj)
  simpa only [HahnSeries.coeff_single_same] using LaurentTermAt.of_coeffs h

/-- The inverse of a nonzero monomial has opposite degree and inverse coefficient. -/
theorem laurent_single_inv (s : ℤ) (β : K) (hβ : β ≠ 0) :
    (HahnSeries.single s β : K⸨X⸩)⁻¹ = HahnSeries.single (-s) β⁻¹ := by
  have h := (LaurentTermAt.single s β).ne_zero hβ
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel₀ h, HahnSeries.single_mul_single, add_neg_cancel,
    mul_inv_cancel₀ hβ, HahnSeries.single_zero_one]

variable [CharZero K]

set_option maxHeartbeats 6500000 in
/-- Comparing signed roots with a common leading term gives the
linear inverse-cube correction and the quadratic reciprocal remainder. -/
theorem laurent_signed_reciprocal_defect (s h : ℤ) (β z : K) (hβ : β ≠ 0)
    (r g : K⸨X⸩) (hr : LaurentTermAt r s β) (hg : LaurentTermAt g s β)
    (hz : LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + h) z) :
    LaurentTermAt (r⁻¹ ^ 3 - g⁻¹ ^ 3) (-3 * s + h) (-(3 / 2 : K) * β⁻¹ ^ 5 * z) ∧
    LaurentTermAt (r⁻¹ - g⁻¹ + (2 : K⸨X⸩)⁻¹ * g⁻¹ ^ 3 * (r ^ 2 - g ^ 2))
      (-s + 2 * h) ((3 / 8 : K) * β⁻¹ ^ 5 * z ^ 2) := by
  let L := K⸨X⸩
  have hTwoK : (2 : K) ≠ 0 := two_ne_zero
  have hβ₂ : β + β ≠ 0 := by rw [← two_mul]; exact mul_ne_zero hTwoK hβ
  have hr₀ := hr.ne_zero hβ
  have hg₀ := hg.ne_zero hβ
  have hsum := (hr.add hg).inv hβ₂
  have hsum₀ := (hr.add hg).ne_zero hβ₂
  have hProd : LaurentTermAt (r * g) (2 * s) (β * β) := by
    simpa only [two_mul] using hr.mul hg
  have hTri := (hr.sq.add hProd).add hg.sq
  have hI := (((hz.mul hTri).mul hsum).mul (hr.inv hβ).cube).mul (hg.inv hβ).cube
  have he : -((r ^ 2 - g ^ 2) * (r ^ 2 + r * g + g ^ 2) * (r + g)⁻¹ * r⁻¹ ^ 3 * g⁻¹ ^ 3) =
      r⁻¹ ^ 3 - g⁻¹ ^ 3 := by
    field_simp [hr₀, hg₀, hsum₀] <;> ring
  have hOne : LaurentTermAt (1 : L) 0 1 := by
    simpa only [HahnSeries.single_zero_one] using LaurentTermAt.single (K := K) 0 1
  have hTwo : LaurentTermAt (2 : L) 0 (2 : K) := by
    simpa only [one_add_one_eq_two] using hOne.add hOne
  have hQuad := (((((hz.sq.mul (hr.add (hg.add hg))).mul (hTwo.inv hTwoK)).mul (hr.inv hβ)).mul
    (hg.inv hβ).cube).mul hsum.sq)
  have hTwoL := hTwo.ne_zero hTwoK
  have hQ : (r ^ 2 - g ^ 2) ^ 2 * (r + (g + g)) * (2 : L)⁻¹ * r⁻¹ * g⁻¹ ^ 3 * ((r + g)⁻¹) ^ 2 =
      r⁻¹ - g⁻¹ + (2 : L)⁻¹ * g⁻¹ ^ 3 * (r ^ 2 - g ^ 2) := by
    field_simp [hr₀, hg₀, hsum₀, hTwoL] <;> ring
  refine ⟨?_, ?_⟩
  · have hNeg := hI.neg
    rw [he] at hNeg
    convert hNeg using 1
    · omega
    · rw [← two_mul β]
      field_simp [hβ] <;> ring
  · rw [hQ] at hQuad
    convert hQuad using 1
    · omega
    · rw [← two_mul β]
      field_simp [hβ] <;> ring

set_option maxHeartbeats 6000000 in
/-- At the first degree of a squared defect, the reciprocal
correction is linear in that defect. -/
theorem laurent_signed_reciprocal_first_term (s j : ℤ) (hj : 0 < j)
    (β δ : K) (hβ : β ≠ 0) (r g : K⸨X⸩) (hr : LaurentTermAt r s β) (hg : LaurentTermAt g s β)
    (hGap : LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + j) δ) :
    LaurentTermAt (r⁻¹ - g⁻¹) (-s + j) (-(1 / 2 : K) * β⁻¹ ^ 3 * δ) := by
  have hQ := (laurent_signed_reciprocal_defect s j β δ hβ r g hr hg hGap).2.earlier
    (show -s + j < -s + 2 * j by omega)
  have hOne : LaurentTermAt (1 : K⸨X⸩) 0 1 := by
    simpa only [HahnSeries.single_zero_one] using LaurentTermAt.const (1 : K)
  have hTwo : LaurentTermAt (2 : K⸨X⸩) 0 (2 : K) := by
    simpa only [one_add_one_eq_two] using hOne.add hOne
  have hL : LaurentTermAt ((2 : K⸨X⸩)⁻¹ * g⁻¹ ^ 3 * (r ^ 2 - g ^ 2)) (-s + j)
      ((2 : K)⁻¹ * β⁻¹ ^ 3 * δ) := by
    convert ((hTwo.inv two_ne_zero).mul (hg.inv hβ).cube).mul hGap using 1
    omega
  have h := hQ.sub hL
  rw [add_sub_cancel_right, zero_sub] at h
  simpa only [one_div, neg_mul] using h

set_option maxHeartbeats 7000000 in
/-- The second reciprocal coefficient has a linear part in the full
squared defect and a quadratic part in its first coefficient. -/
theorem laurent_signed_reciprocal_second_coeff (s h : ℤ) (hh : 0 < h)
    (β z : K) (hβ : β ≠ 0) (r : K⸨X⸩) (hr : LaurentTermAt r s β) :
    let g := HahnSeries.single s β
    LaurentTermAt (r ^ 2 - g ^ 2) (2 * s + h) z →
    (r⁻¹).coeff (-s + 2 * h) = -(1 / 2 : K) * β⁻¹ ^ 3 * (r ^ 2 - g ^ 2).coeff (2 * s + 2 * h) +
      (3 / 8 : K) * β⁻¹ ^ 5 * z ^ 2 := by
  intro g hZ
  have hg : LaurentTermAt g s β := LaurentTermAt.single s β
  have hQ := (laurent_signed_reciprocal_defect s h β z hβ r g hr hg hZ).2.coeff
  have hgInv : g⁻¹ = HahnSeries.single (-s) β⁻¹ := laurent_single_inv s β hβ
  have hTwo : (2 : K⸨X⸩)⁻¹ = HahnSeries.single 0 ((2 : K)⁻¹) := by
    have h : (HahnSeries.single 0 (2 : K) : K⸨X⸩) = 2 := by
      rw [← HahnSeries.C_apply, map_ofNat]
    simpa only [h, neg_zero] using laurent_single_inv (K := K) 0 (2 : K) two_ne_zero
  have hLin : (2 : K⸨X⸩)⁻¹ * g⁻¹ ^ 3 = HahnSeries.single (-3 * s) ((2 : K)⁻¹ * β⁻¹ ^ 3) := by
    rw [hgInv, hTwo, HahnSeries.single_pow, HahnSeries.single_mul_single, zero_add]
    congr 1
    norm_num [nsmul_eq_mul] <;> ring
  have hIndex : -s + 2 * h = (2 * s + 2 * h) + (-3 * s) := by omega
  have hLC : ((2 : K⸨X⸩)⁻¹ * g⁻¹ ^ 3 * (r ^ 2 - g ^ 2)).coeff (-s + 2 * h) =
      (2 : K)⁻¹ * β⁻¹ ^ 3 * (r ^ 2 - g ^ 2).coeff (2 * s + 2 * h) := by
    rw [hLin, hIndex, HahnSeries.coeff_single_mul_add]
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, hLC, hgInv,
    HahnSeries.coeff_single_of_ne (show -s + 2 * h ≠ -s by omega), sub_zero] at hQ
  rw [one_div]
  linear_combination hQ

end

end SaariVerification
