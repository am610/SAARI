import SaariVerification.FiniteTrueTripleForce
import SaariVerification.MonomialTimeCoefficientRecurrence

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 12500000 in
/-- The regular exterior force determines the exterior position
coefficients, six degrees later in the cube-root chart. -/
theorem CenteredTrueTriple.exterior_jet_equations {k K : Type*}
    [Field k] [CharZero k] [Field K] [Algebra k K] (a : K) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S),
      let G (w : A) (x : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ *
        (∑ i, (4 * w - (PowerSeries.X : A) ^ (2 * P.m) * x i) * (↑(P.e i)⁻¹ : A) ^ 3))
      ∀ j : ℕ,
        (a ^ 2 * (j : K) * ((j : K) - 3) * coeff K j P.wPlus =
          if 6 ≤ j then coeff K (j - 6) (G P.wPlus P.x) else 0) ∧
        (a ^ 2 * (j : K) * ((j : K) - 3) * coeff K j P.wMinus =
          if 6 ≤ j then coeff K (j - 6) (G P.wMinus P.y) else 0) := by
  intro A t D S P G j
  let f := HahnSeries.ofPowerSeries ℤ K
  obtain ⟨hFP, hFM, _, _⟩ := CenteredTrueTriple.force_equations a 3 I J U S P
  have hRec (w F : A) (h : D (D (f w)) = f F) :
      a ^ 2 * (j : K) * ((j : K) - 3) * coeff K j w = if 6 ≤ j then coeff K (j - 6) F else 0 := by
    have h' : f F = t ^ (0 : ℕ) * D (D (f ((PowerSeries.X : A) ^ (0 : ℕ) * w))) := by
      simpa only [pow_zero, one_mul] using h.symm
    simpa only [Nat.cast_zero, Nat.cast_ofNat, add_zero] using
      monomial_time_acceleration_coefficient_recurrence (k := k) 3 0 0 6 j (by decide) a w F h'
  exact ⟨hRec P.wPlus _ hFP, hRec P.wMinus _ hFM⟩

set_option maxRecDepth 4300 in
set_option maxHeartbeats 12600000 in
/-- Apart from the linear physical-time term, the exterior position
has no correction below degree six. At degree six its coefficient
is the limiting signed exterior force. -/
theorem CenteredTrueTriple.exterior_coefficients_through_six {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] (a : K) (ha : a ^ 2 = 3 / 2) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S),
      let ρ := constantCoeff K
      let σ := ∑ i, (ρ (P.e i : A))⁻¹ ^ 3
      (∀ j : ℕ, 0 < j → j < 6 → j ≠ 3 → coeff K j P.wPlus = 0 ∧ coeff K j P.wMinus = 0) ∧
        coeff K 6 P.wPlus = -(4 / 81 : K) * ρ P.wPlus * σ ∧
        coeff K 6 P.wMinus = -(4 / 81 : K) * ρ P.wMinus * σ := by
  intro A t D S P ρ σ
  have hRec := CenteredTrueTriple.exterior_jet_equations a I J U S P
  refine ⟨fun j hj h6 h3 => ?_, ?_⟩
  · obtain ⟨hP, hM⟩ := hRec j
    rw [if_neg (not_le.mpr h6), ha] at hP hM
    have hNZ : (3 / 2 : K) * (j : K) * ((j : K) - 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hj.ne'))
        (sub_ne_zero.mpr (Nat.cast_injective.ne (by simpa only [Nat.cast_ofNat] using h3)))
    exact ⟨(mul_eq_zero.mp hP).resolve_left hNZ, (mul_eq_zero.mp hM).resolve_left hNZ⟩
  let G (w : A) (x : Fin 3 → A) := -(algebraMap k A (3 : k)⁻¹ *
    (∑ i, (4 * w - (PowerSeries.X : A) ^ (2 * P.m) * x i) * (↑(P.e i)⁻¹ : A) ^ 3))
  have hZ : ρ (PowerSeries.X : A) = 0 := constantCoeff_X
  have hm : 2 * P.m ≠ 0 := by have := P.positive_order; omega
  have hScalar (v : k) : ρ (algebraMap k A v) = algebraMap k K v := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  have hG (w : A) (x : Fin 3 → A) : ρ (G w x) = -(4 / 3 : K) * ρ w * σ := by
    simp only [G, map_neg ρ, map_mul ρ, map_sum ρ, map_sub ρ, map_pow ρ, map_ofNat ρ, hZ, zero_pow hm,
      zero_mul, sub_zero, map_units_inv, hScalar, map_inv₀, map_ofNat, ← Finset.mul_sum, σ]
    ring
  have hSix (w : A) (x : Fin 3 → A)
      (he : a ^ 2 * (6 : K) * ((6 : K) - 3) * coeff K 6 w = coeff K (6 - 6) (G w x)) :
      coeff K 6 w = -(4 / 81 : K) * ρ w * σ := by
    rw [show (6 - 6 : ℕ) = 0 by decide, coeff_zero_eq_constantCoeff_apply, hG, ha] at he
    linear_combination he / 27
  have h₀ := (hRec 6).1
  have h₁ := (hRec 6).2
  simp only [if_pos (le_refl 6), Nat.cast_ofNat] at h₀ h₁
  exact ⟨hSix P.wPlus P.x h₀, hSix P.wMinus P.y h₁⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
