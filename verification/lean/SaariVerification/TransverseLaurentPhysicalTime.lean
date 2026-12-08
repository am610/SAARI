import SaariVerification.LaurentPowerSeriesLeading
import SaariVerification.TransverseTaylorLaurent

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxHeartbeats 2200000 in
/-- The physical-time derivation at a finite transverse place admits
a formal time primitive with a unit times the prescribed parameter power. -/
theorem exists_transverse_laurent_physical_time {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (hN : 0 < N) (c : K⟦X⟧ˣ) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) (0 : Derivation k K K)
    ∃ v : K⟦X⟧ˣ,
      PowerSeries.constantCoeff K (v : K⟦X⟧) = (PowerSeries.constantCoeff K (c : K⟦X⟧))⁻¹ / (N : K) ∧
      D (↑((PowerSeries.X : K⟦X⟧) ^ N * (v : K⟦X⟧)) : K⸨X⸩) = 1 := by
  intro t D
  let a : K⟦X⟧ := ↑c⁻¹
  let v := PowerSeries.mk (fun n : ℕ => PowerSeries.coeff K n a / ((n + N : ℕ) : K))
  let ρ := PowerSeries.constantCoeff K
  have hv : ρ v = (ρ (c : K⟦X⟧))⁻¹ / (N : K) := by
    change (PowerSeries.coeff K 0 a) / ((0 + N : ℕ) : K) = _
    rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun w : K => w / (N : K)) (map_units_inv ρ c)
  have hvUnit : IsUnit v := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hv, isUnit_iff_ne_zero]
    exact div_ne_zero (inv_ne_zero (c.map ρ.toMonoidHom).ne_zero) (Nat.cast_ne_zero.mpr hN.ne')
  let E := laurentEulerWithCoefficients (0 : Derivation k K K)
  let T := (PowerSeries.X : K⟦X⟧) ^ N * v
  let A := (PowerSeries.X : K⟦X⟧) ^ N * a
  have hE : E (T : K⸨X⸩) = (A : K⸨X⸩) := by
    apply HahnSeries.ext
    funext j
    change (E (T : K⸨X⸩)).coeff j = (A : K⸨X⸩).coeff j
    rw [laurentEulerWithCoefficients_coeff, Derivation.zero_apply, add_zero]
    cases j with
    | ofNat j =>
      change ((j : ℤ) : K) * (T : K⸨X⸩).coeff (j : ℤ) = (A : K⸨X⸩).coeff (j : ℤ)
      rw [Int.cast_natCast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries]
      change (j : K) * PowerSeries.coeff K j ((PowerSeries.X : K⟦X⟧) ^ N * v) =
        PowerSeries.coeff K j ((PowerSeries.X : K⟦X⟧) ^ N * a)
      rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      by_cases hNj : N ≤ j
      · rw [if_pos hNj, if_pos hNj]
        change (j : K) * (PowerSeries.coeff K (j - N) (PowerSeries.mk fun n : ℕ =>
          PowerSeries.coeff K n a / ((n + N : ℕ) : K))) = PowerSeries.coeff K (j - N) a
        have he := Nat.sub_add_cancel hNj
        have hj : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (hN.trans_le hNj).ne'
        rw [PowerSeries.coeff_mk, he]
        field_simp
      · rw [if_neg hNj, if_neg hNj, mul_zero]
    | negSucc j =>
      have hj : Int.negSucc j < 0 := Int.negSucc_lt_zero j
      rw [HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries T)),
        HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries A)), mul_zero]
  refine ⟨hvUnit.unit, ?_, ?_⟩
  · rw [hvUnit.unit_spec]
    exact hv
  · rw [hvUnit.unit_spec]
    change (t ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)) * E (T : K⸨X⸩) = 1
    rw [hE]
    have hA : (A : K⸨X⸩) = t ^ N * (a : K⸨X⸩) := by
      change (↑((PowerSeries.X : K⟦X⟧) ^ N * a) : K⸨X⸩) = _
      rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X]
    have hInv : (↑(c : K⟦X⟧) : K⸨X⸩) * (a : K⸨X⸩) = 1 := by
      let i := HahnSeries.ofPowerSeries ℤ K
      change i (c : K⟦X⟧) * i (↑c⁻¹ : K⟦X⟧) = 1
      rw [← map_mul, Units.mul_inv, map_one]
    have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    rw [hA, mul_mul_mul_comm, hInv, mul_one, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ ht)]

end

end SaariVerification
