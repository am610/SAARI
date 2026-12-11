import SaariVerification.PowerSeriesLocalCoefficients

namespace SaariVerification

open PowerSeries
open scoped PowerSeries BigOperators

/-- At a degree outside the supported multiples, only the endpoint
terms in the product can contribute if earlier coefficients are supported. -/
theorem powerSeries_coeff_product_endpoints_of_nonmultiple {K : Type*} [Field K]
    (n j : ℕ) (hj : ¬ n ∣ j) (f g : K⟦X⟧)
    (hf : ∀ i < j, ¬ n ∣ i → coeff K i f = 0)
    (hg : ∀ i < j, ¬ n ∣ i → coeff K i g = 0) :
    coeff K j (f * g) = constantCoeff K f * coeff K j g +
      coeff K j f * constantCoeff K g := by
  have hJ : j ≠ 0 := fun h => hj (h.symm ▸ dvd_zero n)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  change coeff K (m + 1) (f * g) = constantCoeff K f * coeff K (m + 1) g +
    coeff K (m + 1) f * constantCoeff K g
  rw [powerSeries_coeff_product_endpoints, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply]
  have hZero : (∑ i ∈ Finset.range m, coeff K (i + 1) f * coeff K (m - i) g) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h : i < m := Finset.mem_range.mp hi
    by_cases hA : n ∣ i + 1
    · have hB : ¬ n ∣ m - i := by
        intro hB
        have he : i + 1 + (m - i) = m + 1 := by omega
        have hD := dvd_add hA hB
        rw [he] at hD
        exact hj hD
      rw [hg (m - i) (by omega) hB, mul_zero]
    · rw [hf (i + 1) (by omega) hA, zero_mul]
  rw [hZero, add_zero]

/-- The product stays supported at multiples through the current
degree when both factors have zero current coefficient. -/
theorem powerSeries_coeff_mul_eq_zero_of_nonmultiple {K : Type*} [Field K]
    (n j : ℕ) (hj : ¬ n ∣ j) (f g : K⟦X⟧)
    (hf : ∀ i ≤ j, ¬ n ∣ i → coeff K i f = 0)
    (hg : ∀ i ≤ j, ¬ n ∣ i → coeff K i g = 0) :
    coeff K j (f * g) = 0 := by
  rw [powerSeries_coeff_product_endpoints_of_nonmultiple n j hj f g
      (fun i hi => hf i hi.le) (fun i hi => hg i hi.le),
    hf j le_rfl hj, hg j le_rfl hj, zero_mul, mul_zero, zero_add]

/-- Multiplication by a monomial at a supported degree preserves
coefficient vanishing outside the supported multiples. -/
theorem powerSeries_coeff_monomial_shift_eq_zero_of_nonmultiple {K : Type*} [Field K]
    (n d j : ℕ) (hd : n ∣ d) (hj : ¬ n ∣ j) (f : K⟦X⟧)
    (hf : ∀ i ≤ j, ¬ n ∣ i → coeff K i f = 0) :
    coeff K j ((PowerSeries.X : K⟦X⟧) ^ d * f) = 0 := by
  by_cases h : d ≤ j
  · have hq : ¬ n ∣ j - d := by
      intro hq
      exact hj (Nat.sub_add_cancel h ▸ dvd_add hq hd)
    have he := coeff_X_pow_mul f d (j - d)
    rw [Nat.sub_add_cancel h] at he
    exact he.trans (hf _ (Nat.sub_le _ _) hq)
  · rw [coeff_X_pow_mul', if_neg h]

/-- A square-root coefficient at a nonmultiple is zero if the square
has zero coefficient and the unit root has supported lower degrees. -/
theorem powerSeries_unit_square_coeff_zero_of_nonmultiple {K : Type*}
    [Field K] [CharZero K] (n j : ℕ) (hj : ¬ n ∣ j) (u : K⟦X⟧ˣ)
    (hU : ∀ i < j, ¬ n ∣ i → coeff K i (u : K⟦X⟧) = 0)
    (hSq : coeff K j ((u : K⟦X⟧) ^ 2) = 0) :
    coeff K j (u : K⟦X⟧) = 0 := by
  let a := constantCoeff K (u : K⟦X⟧)
  have ha : a ≠ 0 := (u.map (constantCoeff K).toMonoidHom).ne_zero
  rw [pow_two, powerSeries_coeff_product_endpoints_of_nonmultiple n j hj
    (u : K⟦X⟧) (u : K⟦X⟧) hU hU] at hSq
  have h : 2 * a * coeff K j (u : K⟦X⟧) = 0 := by
    change a * coeff K j (u : K⟦X⟧) + coeff K j (u : K⟦X⟧) * a = 0 at hSq
    linear_combination hSq
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha)

/-- A unit's reciprocal inherits the vanishing of the current
nonmultiple coefficient from the unit and the lower reciprocal coefficients. -/
theorem powerSeries_unit_inv_coeff_zero_of_nonmultiple {K : Type*} [Field K]
    (n j : ℕ) (hj : ¬ n ∣ j) (u : K⟦X⟧ˣ)
    (hU : ∀ i ≤ j, ¬ n ∣ i → coeff K i (u : K⟦X⟧) = 0)
    (hInv : ∀ i < j, ¬ n ∣ i → coeff K i (↑u⁻¹ : K⟦X⟧) = 0) :
    coeff K j (↑u⁻¹ : K⟦X⟧) = 0 := by
  have hJ : j ≠ 0 := fun h => hj (h.symm ▸ dvd_zero n)
  have he := powerSeries_coeff_product_endpoints_of_nonmultiple n j hj (u : K⟦X⟧)
    (↑u⁻¹ : K⟦X⟧) (fun i hi => hU i hi.le) hInv
  rw [Units.mul_inv, coeff_one, if_neg hJ, hU j le_rfl hj, zero_mul, add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (u.map (constantCoeff K).toMonoidHom).ne_zero

/-- At the first unsupported degree the inverse cube has the
linearized coefficient of the signed inverse three-halves power. -/
theorem powerSeries_inverse_cube_coeff_of_nonmultiple {K : Type*} [Field K] [CharZero K]
    (n j : ℕ) (hj : ¬ n ∣ j) (u : K⟦X⟧ˣ)
    (hU : ∀ i < j, ¬ n ∣ i → coeff K i (u : K⟦X⟧) = 0)
    (hInv : ∀ i < j, ¬ n ∣ i → coeff K i (↑u⁻¹ : K⟦X⟧) = 0) :
    let β := constantCoeff K (u : K⟦X⟧)
    coeff K j ((↑u⁻¹ : K⟦X⟧) ^ 3) =
      -(3 / 2 : K) * β⁻¹ ^ 5 * coeff K j ((u : K⟦X⟧) ^ 2) := by
  intro β
  let v := (↑u⁻¹ : K⟦X⟧)
  have hβ : β ≠ 0 := (u.map (constantCoeff K).toMonoidHom).ne_zero
  have hj₀ : j ≠ 0 := fun h => hj (h.symm ▸ dvd_zero n)
  have hv : constantCoeff K v = β⁻¹ := by
    change constantCoeff K (↑u⁻¹ : K⟦X⟧) = _
    rw [map_units_inv]
  have hv₂ (i : ℕ) (hi : i < j) (hn : ¬ n ∣ i) : coeff K i (v * v) = 0 :=
    powerSeries_coeff_mul_eq_zero_of_nonmultiple n i hn v v
      (fun k hk => hInv k (hk.trans_lt hi)) (fun k hk => hInv k (hk.trans_lt hi))
  have hInv₁ := powerSeries_coeff_product_endpoints_of_nonmultiple n j hj (u : K⟦X⟧) v hU hInv
  have hProd : (u : K⟦X⟧) * v = 1 := Units.mul_inv u
  rw [hProd, coeff_one, if_neg hj₀, hv] at hInv₁
  have hSq := powerSeries_coeff_product_endpoints_of_nonmultiple n j hj (u : K⟦X⟧) (u : K⟦X⟧) hU hU
  rw [show ((u : K⟦X⟧) ^ 2) = (u : K⟦X⟧) * u from pow_two _]
  change coeff K j (v ^ 3) = _
  rw [pow_succ v 2, pow_two, powerSeries_coeff_product_endpoints_of_nonmultiple n j hj (v * v) v hv₂ hInv,
    map_mul, hv, powerSeries_coeff_product_endpoints_of_nonmultiple n j hj v v hInv hInv, hv, hSq]
  change 0 = β * coeff K j v + coeff K j (u : K⟦X⟧) * β⁻¹ at hInv₁
  have he : coeff K j v = -(coeff K j (u : K⟦X⟧)) * β⁻¹ ^ 2 := by
    have h : β * coeff K j v = -(coeff K j (u : K⟦X⟧) * β⁻¹) := by
      linear_combination -hInv₁
    calc
      _ = β⁻¹ * (β * coeff K j v) := by rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
      _ = _ := by rw [h]; ring
  rw [he]
  change _ = -(3 / 2 : K) * β⁻¹ ^ 5 *
    (β * coeff K j (u : K⟦X⟧) + coeff K j (u : K⟦X⟧) * β)
  have hReduce : β⁻¹ ^ 5 * β = β⁻¹ ^ 4 := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, pow_one, mul_assoc, inv_mul_cancel₀ hβ, mul_one]
  have hSum : β * coeff K j (u : K⟦X⟧) + coeff K j (u : K⟦X⟧) * β =
      β * (2 * coeff K j (u : K⟦X⟧)) := by ring
  rw [hSum, mul_assoc (-(3 / 2 : K)), ← mul_assoc (β⁻¹ ^ 5), hReduce]
  ring

end SaariVerification
