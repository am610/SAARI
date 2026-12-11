import SaariVerification.PowerSeriesFirstInverseCube
import SaariVerification.PowerSeriesInverseSquareRecurrence

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries

/-- The second signed reciprocal coefficient in terms of the first
two corrections to the squared signed length. -/
theorem powerSeries_reciprocal_second_coeff_of_square {K : Type*} [Field K] [CharZero K]
    (u : K⟦X⟧ˣ) :
    let s := (u : K⟦X⟧) ^ 2
    let β := constantCoeff K (u : K⟦X⟧)
    coeff K 2 (↑u⁻¹ : K⟦X⟧) = -(1 / 2 : K) * β⁻¹ ^ 3 * coeff K 2 s +
      (3 / 8 : K) * β⁻¹ ^ 5 * (coeff K 1 s) ^ 2 := by
  intro s β
  let r := (↑u⁻¹ : K⟦X⟧)
  have hβ : β ≠ 0 := (u.map (constantCoeff K).toMonoidHom).ne_zero
  have hs : s * r ^ 2 = 1 := signed_unit_mul_inverse_square u s rfl
  have hS₀ : coeff K 0 s = β ^ 2 := by
    dsimp only [s, β]
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  have hR₀ : coeff K 0 r = β⁻¹ := by
    dsimp only [r, β]
    rw [coeff_zero_eq_constantCoeff_apply, map_units_inv]
  have hR₁ : coeff K 1 r = -(1 / 2 : K) * β⁻¹ ^ 3 * coeff K 1 s :=
    (powerSeries_reciprocal_first_positive_coeff_of_square u 1 (by decide) (fun j hj hj' => by omega)).2
  have h := powerSeries_inverse_square_root_coeff s r hs 1
  change coeff K 2 r = inverseSquareRootNextCoeff (fun i => coeff K i s) (fun i => coeff K i r) 1 at h
  rw [h]
  simp only [inverseSquareRootNextCoeff, Finset.sum_range_one, zero_add, Nat.sub_zero,
    powerSeriesConvolutionCoeff, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub, hS₀, hR₀, hR₁]
  have hd : 2 * β ^ 2 * β⁻¹ = 2 * β := by
    rw [pow_two, ← mul_assoc (2 : K) β β, mul_assoc (2 * β) β β⁻¹, mul_inv_cancel₀ hβ, mul_one]
  rw [hd]
  apply (div_eq_iff (mul_ne_zero two_ne_zero hβ)).mpr
  field_simp [hβ]
  ring_nf
  rw [inv_pow]
  field_simp [hβ] <;> ring

end

end SaariVerification
