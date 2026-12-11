import SaariVerification.MonomialTimeRegularizedForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

/-- A Laurent series whose negative coefficients vanish is represented
by a power series with the same constant coefficient. -/
theorem exists_powerSeries_of_no_negative_laurent_coeff {K : Type*} [Field K]
    (v : K⸨X⸩) (hv : ∀ i < 0, v.coeff i = 0) :
    ∃ p : K⟦X⟧, (p : K⸨X⸩) = v ∧ PowerSeries.constantCoeff K p = v.coeff 0 := by
  let p : K⟦X⟧ := PowerSeries.mk (fun j => v.coeff (j : ℤ))
  have hp : (p : K⸨X⸩) = v := by
    apply HahnSeries.ext
    funext j
    cases j with
    | ofNat j =>
      change (p : K⸨X⸩).coeff (j : ℤ) = v.coeff (j : ℤ)
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact PowerSeries.coeff_mk _ _
    | negSucc j =>
      rw [hv _ (Int.negSucc_lt_zero j)]
      exact HahnSeries.coeff_eq_zero_of_lt_order
        ((Int.negSucc_lt_zero j).trans_le (laurent_order_nonnegative_of_powerSeries p))
  exact ⟨p, hp, PowerSeries.constantCoeff_mk⟩

set_option maxRecDepth 3200 in
set_option maxHeartbeats 6700000 in
/-- Regular acceleration of a regular position gives a regular
velocity, and its residue comes from the physical-time coefficient. -/
theorem exists_monomial_time_regular_velocity {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (x F : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    f F = D (D (f x)) →
    ∃ v : K⟦X⟧, f v = D (f x) ∧ PowerSeries.constantCoeff K v = a * (N : K) * PowerSeries.coeff K N x := by
  intro f t D hF
  have hScaled : f F = t ^ (0 : ℕ) * D (D (f x)) := by rw [pow_zero, one_mul, hF]
  have hVel (j : ℤ) :
      (D (f x)).coeff (j - (N : ℤ)) = a * (j : K) * (f x).coeff j :=
    monomial_time_laurent_velocity_coeff (k := k) (N : ℤ) a (f x) j
  have hSupport (i : ℤ) (hi : i < 0) : (D (f x)).coeff i = 0 := by
    let j := i + (N : ℤ)
    have h := hVel j
    have hIdx : j - (N : ℤ) = i := by dsimp only [j]; omega
    rw [hIdx] at h
    rcases lt_trichotomy j 0 with hNeg | hZero | hPos
    · rw [h, HahnSeries.coeff_eq_zero_of_lt_order (hNeg.trans_le (laurent_order_nonnegative_of_powerSeries x)), mul_zero]
    · rw [h, hZero, Int.cast_zero, mul_zero, zero_mul]
    · let d := j.toNat
      have hd : (d : ℤ) = j := Int.toNat_of_nonneg hPos.le
      have hd₀ : 0 < d := by omega
      have hdN : d < N := by dsimp only [j] at hd; omega
      have he := (monomial_time_regularized_force_coefficients (k := k) N 0 d a ha x F hScaled).1
        hd₀ hdN.ne (by omega)
      rw [h, ← hd]
      change a * ((d : ℤ) : K) * (x : K⸨X⸩).coeff (d : ℤ) = 0
      rw [LaurentSeries.coeff_coe_powerSeries, he, mul_zero]
  obtain ⟨v, hv, h0⟩ := exists_powerSeries_of_no_negative_laurent_coeff (D (f x)) hSupport
  have h := hVel (N : ℤ)
  rw [sub_self, Int.cast_natCast] at h
  change (D (f x)).coeff 0 = a * (N : K) * (x : K⸨X⸩).coeff (N : ℤ) at h
  rw [LaurentSeries.coeff_coe_powerSeries] at h
  exact ⟨v, hv, h0.trans h⟩

set_option maxHeartbeats 4200000 in
/-- A position with the physical-time factor has regular velocity
whose constant coefficient is its leading physical-time derivative. -/
theorem exists_monomial_time_velocity_of_factored_position {k K : Type*}
    [Field k] [Field K] [Algebra k K] (N : ℕ) (a : K) (x : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∃ v : K⟦X⟧, f v = D (f (PowerSeries.X ^ N * x)) ∧
      PowerSeries.constantCoeff K v = a * (N : K) * PowerSeries.constantCoeff K x := by
  intro f t D
  let s := f (PowerSeries.X ^ N * x)
  have hVel (j : ℤ) : (D s).coeff j = a * ((j + (N : ℤ) : ℤ) : K) * (f x).coeff j := by
    have h := monomial_time_laurent_velocity_coeff (k := k) (N : ℤ) a s (j + (N : ℤ))
    change (D s).coeff (j + (N : ℤ) - (N : ℤ)) = _ at h
    rw [add_sub_cancel_right] at h
    have hShift : s.coeff (j + (N : ℤ)) = (f x).coeff j := laurent_coeff_of_monomial_mul_powerSeries N j x
    exact h.trans (by rw [hShift])
  have hNeg (j : ℤ) (hj : j < 0) : (D s).coeff j = 0 := by
    rw [hVel, HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries x)), mul_zero]
  obtain ⟨v, hv, h₀⟩ := exists_powerSeries_of_no_negative_laurent_coeff (D s) hNeg
  have h := hVel 0
  rw [zero_add, Int.cast_natCast] at h
  change (D s).coeff 0 = a * (N : K) * (x : K⸨X⸩).coeff (0 : ℕ) at h
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact ⟨v, hv, h₀.trans h⟩

/-- The compensating time monomial turns any regular-position
velocity into a power series with zero constant coefficient. -/
theorem exists_monomial_time_scaled_velocity {k K : Type*}
    [Field k] [Field K] [Algebra k K] (N : ℕ) (a : K) (x : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∃ v : K⟦X⟧, f v = t ^ N * D (f x) ∧ PowerSeries.constantCoeff K v = 0 := by
  intro f t D
  let v := PowerSeries.C K a * PowerSeries.X * PowerSeries.derivative K x
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hZ : f PowerSeries.X = t := PowerSeries.coe_X
  have hC : f (PowerSeries.C K a) = HahnSeries.C a := HahnSeries.ofPowerSeries_C (Γ := ℤ) a
  refine ⟨v, ?_, ?_⟩
  · change f (PowerSeries.C K a * PowerSeries.X * PowerSeries.derivative K x) = _
    have hp : t ^ N * t ^ (-(N : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ ht)]
    rw [map_mul f, map_mul f, hC, hZ, scaledLaurentEuler_apply, laurentEuler_of_powerSeries (k := k)]
    calc
      _ = (t ^ N * t ^ (-(N : ℤ))) * (HahnSeries.C a * t * f (PowerSeries.derivative K x)) := by
        rw [hp, one_mul]
      _ = _ := by ring
  · simp only [v, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]

end

end SaariVerification
