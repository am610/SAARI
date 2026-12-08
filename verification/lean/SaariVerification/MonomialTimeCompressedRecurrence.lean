import SaariVerification.MonomialTimeCoefficientRecurrence
import SaariVerification.PowerSeriesCompress

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

set_option maxRecDepth 3600 in
set_option maxHeartbeats 8000000 in
/-- Compressing the monomial-time recurrence replaces the time order
`2*n` by `2` and multiplies the Euler scale by `n`. -/
theorem monomial_time_compressed_acceleration_recurrence {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (b d δ : ℕ) (hδ : b + d + δ = 4) (a : K)
    (x F : supportedPowerSeries K n) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let z := (PowerSeries.X : K⟦X⟧)
    let N := 2 * n
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let g := powerSeriesCompress n hn
    f F.1 = t ^ (n * b) * D (D (f (z ^ (n * d) * x.1))) →
    ∀ j : ℕ, (a * (n : K)) ^ 2 * ((j : K) + (d : K)) * ((j : K) + (d : K) - 2) * coeff K j (g x) =
      if δ ≤ j then coeff K (j - δ) (g F) else 0 := by
  intro f t z N D g hF j
  have hScaled : n * b + n * d + n * δ = 2 * N := by
    rw [← Nat.mul_add, ← Nat.mul_add, hδ]
    dsimp only [N]
    omega
  have h : a ^ 2 * (((n * j : ℕ) : K) + ((n * d : ℕ) : K)) *
      (((n * j : ℕ) : K) + ((n * d : ℕ) : K) - (N : K)) * coeff K (n * j) x.1 =
      if n * δ ≤ n * j then coeff K (n * j - n * δ) F.1 else 0 :=
    monomial_time_acceleration_coefficient_recurrence (k := k) N (n * b) (n * d) (n * δ)
      (n * j) hScaled a x.1 F.1 hF
  have hG (v : supportedPowerSeries K n) (i : ℕ) : coeff K i (g v) = coeff K (n * i) v.1 :=
    coeff_powerSeriesCompress n hn i v
  have hIff : n * δ ≤ n * j ↔ δ ≤ j := Nat.mul_le_mul_left_iff hn
  simp only [hIff, ← Nat.mul_sub_left_distrib, ← hG F, ← hG x] at h
  rw [← h]
  dsimp only [N]
  push_cast
  ring

end

end SaariVerification
