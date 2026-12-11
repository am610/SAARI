import SaariVerification.PowerSeriesFirstPositiveCoeff

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

set_option maxHeartbeats 3300000 in
/-- A gap in a signed square gives a gap in its inverse cube. The first
correction has the expected inverse-three-halves coefficient. -/
theorem powerSeries_inverse_cube_first_positive_coeff {K : Type*} [Field K] [CharZero K]
    (u : K⟦X⟧ˣ) (n : ℕ) (hn : 0 < n)
    (hSquare : ∀ j, 0 < j → j < n → coeff K j ((u : K⟦X⟧) ^ 2) = 0) :
    let β := constantCoeff K (u : K⟦X⟧)
    let v := (↑u⁻¹ : K⟦X⟧) ^ 3
    (∀ j, 0 < j → j < n → coeff K j v = 0) ∧
    coeff K n v = -(3 / 2 : K) * β⁻¹ ^ 5 * coeff K n ((u : K⟦X⟧) ^ 2) := by
  intro β v
  let S := (u : K⟦X⟧) ^ 2
  let R := S ^ 3
  have hβ : β ≠ 0 := (u.map (constantCoeff K).toMonoidHom).ne_zero
  have hv₀ : coeff K 0 v = β⁻¹ ^ 3 := by
    change coeff K 0 ((↑u⁻¹ : K⟦X⟧) ^ 3) = _
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_units_inv]
  have hS₀ : coeff K 0 S = β ^ 2 := by
    change coeff K 0 ((u : K⟦X⟧) ^ 2) = _
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  have hSS₀ : coeff K 0 (S * S) = β ^ 4 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hS₀]
    ring
  have hSS := powerSeries_mul_first_positive_coeff S S n hn hSquare hSquare
  have hSSS := powerSeries_mul_first_positive_coeff (S * S) S n hn hSS.1 hSquare
  have hRRep : R = (S * S) * S := by dsimp only [R]; rw [pow_succ, pow_two]
  have hRGap : ∀ j, 0 < j → j < n → coeff K j R = 0 := by rw [hRRep]; exact hSSS.1
  have hR₀ : coeff K 0 R = β ^ 6 := by
    rw [hRRep, coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hSS₀, hS₀]
    ring
  have hRn : coeff K n R = 3 * β ^ 4 * coeff K n S := by
    rw [hRRep, hSSS.2, hSS.2, hSS₀, hS₀]
    ring
  have hEquation : v ^ 2 * R = 1 := by
    dsimp only [v, R, S]
    rw [← pow_mul, ← pow_mul]
    change (↑u⁻¹ : K⟦X⟧) ^ 6 * (u : K⟦X⟧) ^ 6 = 1
    rw [← mul_pow, Units.inv_mul, one_pow]
  have hNonzero : (2 : K) * β⁻¹ ^ 3 * β ^ 6 ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero hβ))) (pow_ne_zero _ hβ)
  have hVGap : ∀ j, 0 < j → j < n → coeff K j v = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hjn
      have hV (i : ℕ) (hi : 0 < i) (hij : i < j) : coeff K i v = 0 := ih i hij hi (hij.trans hjn)
      have hVV := powerSeries_mul_first_positive_coeff v v j hj hV hV
      have hVVGap : ∀ i, 0 < i → i < j → coeff K i (v ^ 2) = 0 := by rw [pow_two]; exact hVV.1
      have he := (powerSeries_mul_first_positive_coeff (v ^ 2) R j hj hVVGap
        (fun i hi hij => hRGap i hi (hij.trans hjn))).2
      rw [hEquation, coeff_one, if_neg hj.ne', hRGap j hj hjn, mul_zero, zero_add,
        pow_two, hVV.2, hv₀, hR₀] at he
      have hLead : (2 * β⁻¹ ^ 3 * β ^ 6) * coeff K j v = 0 := by linear_combination -he
      exact (mul_eq_zero.mp hLead).resolve_left hNonzero
  have hVV := powerSeries_mul_first_positive_coeff v v n hn hVGap hVGap
  have hVVGap : ∀ i, 0 < i → i < n → coeff K i (v ^ 2) = 0 := by rw [pow_two]; exact hVV.1
  have hVV₀ : coeff K 0 (v ^ 2) = (β⁻¹ ^ 3) ^ 2 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, hv₀]
  have hVVL : coeff K n (v ^ 2) = β⁻¹ ^ 3 * coeff K n v + coeff K n v * β⁻¹ ^ 3 := by
    rw [pow_two, hVV.2, hv₀]
  have he := (powerSeries_mul_first_positive_coeff (v ^ 2) R n hn hVVGap hRGap).2
  rw [hEquation, coeff_one, if_neg hn.ne', hVV₀, hRn, hVVL, hR₀] at he
  refine ⟨hVGap, mul_left_cancel₀ hNonzero ?_⟩
  change (2 * β⁻¹ ^ 3 * β ^ 6) * coeff K n v = _
  calc
    _ = -((β⁻¹ ^ 3) ^ 2 * (3 * β ^ 4 * coeff K n S)) := by linear_combination -he
    _ = _ := by field_simp [hβ] <;> ring

set_option maxHeartbeats 2600000 in
/-- The first reciprocal correction comes from multiplying the signed
square by its inverse cube. -/
theorem powerSeries_reciprocal_first_positive_coeff_of_square {K : Type*} [Field K] [CharZero K]
    (u : K⟦X⟧ˣ) (n : ℕ) (hn : 0 < n)
    (hSquare : ∀ j, 0 < j → j < n → coeff K j ((u : K⟦X⟧) ^ 2) = 0) :
    let β := constantCoeff K (u : K⟦X⟧)
    (∀ j, 0 < j → j < n → coeff K j (↑u⁻¹ : K⟦X⟧) = 0) ∧
    coeff K n (↑u⁻¹ : K⟦X⟧) = -(1 / 2 : K) * β⁻¹ ^ 3 * coeff K n ((u : K⟦X⟧) ^ 2) := by
  intro β
  let s := (u : K⟦X⟧) ^ 2
  let v := (↑u⁻¹ : K⟦X⟧) ^ 3
  have hβ : β ≠ 0 := (u.map (constantCoeff K).toMonoidHom).ne_zero
  have he : s * v = (↑u⁻¹ : K⟦X⟧) := by
    dsimp only [s, v]
    rw [pow_succ (↑u⁻¹ : K⟦X⟧) 2, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  obtain ⟨hv, hvn⟩ := powerSeries_inverse_cube_first_positive_coeff u n hn hSquare
  have hProd := powerSeries_mul_first_positive_coeff s v n hn hSquare hv
  have hS₀ : coeff K 0 s = β ^ 2 := by
    change coeff K 0 ((u : K⟦X⟧) ^ 2) = _
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  have hV₀ : coeff K 0 v = β⁻¹ ^ 3 := by
    change coeff K 0 ((↑u⁻¹ : K⟦X⟧) ^ 3) = _
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, map_units_inv]
  refine ⟨fun j hj hjn => he ▸ hProd.1 j hj hjn, ?_⟩
  rw [← he, hProd.2, hS₀, hV₀, hvn]
  change β ^ 2 * (-(3 / 2 : K) * β⁻¹ ^ 5 * coeff K n s) + coeff K n s * β⁻¹ ^ 3 = _
  field_simp [hβ] <;> ring

end

end SaariVerification
