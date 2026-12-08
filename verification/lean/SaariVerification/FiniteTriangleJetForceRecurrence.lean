import SaariVerification.MonomialTimeCoefficientRecurrence

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

set_option maxRecDepth 3600 in
set_option maxHeartbeats 6500000 in
/-- At time order two, the body force contributes to position one
degree later, and the regular exterior force has the indicated shift. -/
theorem finite_triangle_inner_jet_force_recurrence {k K : Type*}
    [Field k] [Field K] [Algebra k K] (b d : ℕ) (hbd : b + d = 3)
    (a : K) (p F G : K⟦X⟧) :
    let z := (PowerSeries.X : K⟦X⟧)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    D (D (f (z ^ d * p))) = (t ^ b)⁻¹ * f F + f G →
    ∀ j : ℕ, 0 < j →
      a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - 2) * coeff K j p =
        coeff K (j - 1) F + (if b + 1 ≤ j then coeff K (j - (b + 1)) G else 0) := by
  intro z f t D hF j hj
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : f z = t := PowerSeries.coe_X
  have hExact : f (F + z ^ b * G) = t ^ b * D (D (f (z ^ d * p))) := by
    rw [map_add f, map_mul f, map_pow f, hz, hF, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
  have h : a ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - 2) * coeff K j p =
      if 1 ≤ j then coeff K (j - 1) (F + z ^ b * G) else 0 :=
    monomial_time_acceleration_coefficient_recurrence (k := k) 2 b d 1 j (by omega) a p _ hExact
  have hj' : 1 ≤ j := hj
  rw [h, if_pos hj', map_add]
  change coeff K (j - 1) F + coeff K (j - 1) ((PowerSeries.X : K⟦X⟧) ^ b * G) = _
  rw [coeff_X_pow_mul']
  have he : b ≤ j - 1 ↔ b + 1 ≤ j := by omega
  simp only [he, Nat.sub_sub, Nat.add_comm 1 b]

set_option maxRecDepth 3200 in
set_option maxHeartbeats 6000000 in
/-- A regular exterior force contributes to its center position four
degrees later, with the constant and velocity coefficients free. -/
theorem finite_triangle_outer_jet_force_recurrence {k K : Type*}
    [Field k] [Field K] [Algebra k K] (a : K) (w G : K⟦X⟧) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    D (D (f w)) = f G →
    ∀ j : ℕ, a ^ 2 * (j : K) * ((j : K) - 2) * coeff K j w =
      if 4 ≤ j then coeff K (j - 4) G else 0 := by
  intro f t D hG j
  have h : f G = t ^ 0 * D (D (f ((PowerSeries.X : K⟦X⟧) ^ 0 * w))) := by
    rw [pow_zero, pow_zero, one_mul, one_mul, hG]
  have he : a ^ 2 * ((j : K) + ((0 : ℕ) : K)) * ((j : K) + ((0 : ℕ) : K) - 2) * coeff K j w =
      if 4 ≤ j then coeff K (j - 4) G else 0 :=
    monomial_time_acceleration_coefficient_recurrence (k := k) 2 0 0 4 j (by decide) a w G h
  simpa only [Nat.cast_zero, add_zero] using he

end

end SaariVerification
