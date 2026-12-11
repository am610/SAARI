import SaariVerification.FiniteTrueTripleFreeParallel
import SaariVerification.FiniteTrueTripleConservedSeries
import SaariVerification.FiniteTrueTripleExteriorJets

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

private theorem powerSeries_coeff_six_of_exterior_gaps {K : Type*} [Field K] (p q : K⟦X⟧)
    (h : ∀ j : ℕ, 0 < j → j < 6 → j ≠ 3 → coeff K j p = 0 ∧ coeff K j q = 0) :
    coeff K 6 (p * q) = constantCoeff K p * coeff K 6 q +
      coeff K 3 p * coeff K 3 q + coeff K 6 p * constantCoeff K q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero,
    coeff_zero_eq_constantCoeff_apply, (h 1 (by decide) (by decide) (by decide)).1,
    (h 2 (by decide) (by decide) (by decide)).1, (h 4 (by decide) (by decide) (by decide)).1,
    (h 5 (by decide) (by decide) (by decide)).1, zero_mul, zero_add, add_zero]

set_option maxRecDepth 4400 in
set_option maxHeartbeats 13800000 in
/-- The first nontrivial inertia coefficient determines the
second divided parallel mode from the exterior velocity and signs. -/
theorem CenteredTrueTriple.sixth_inertia_equation {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ^ 2 = 3 / 2) (I J U : k) (hI : algebraMap k K I = 3 / 4) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      ρ (P.u 0 : A) = 1 → (∀ i, ρ (P.x i) = ρ (P.y i)) →
      2 * (∑ i, ρ (P.x i) * coeff K 2 (P.x i)) + 12 * coeff K 3 P.wPlus * coeff K 3 P.wMinus -
        (2 / 27 : K) * (∑ i, (ρ (P.e i : A))⁻¹ ^ 3) = 0 := by
  intro A t ρ D S P hm hU0 hXY
  let σ := ∑ i, (ρ (P.e i : A))⁻¹ ^ 3
  obtain ⟨hLow, hP, hQ⟩ := CenteredTrueTriple.exterior_coefficients_through_six a ha I J U S P
  obtain ⟨hFirst, hSecond⟩ := CenteredTrueTriple.first_parallel_coefficients a ha I J U S P hm hU0 hXY
  obtain ⟨hMoment, _⟩ := P.conserved_series
  obtain ⟨_, hLead, _⟩ := P.leading_conserved_values
  change (3 / 4 : K) * (4 * ρ P.wPlus) * (4 * ρ P.wMinus) = algebraMap k K I at hLead
  rw [hI] at hLead
  have hProd : ρ P.wPlus * ρ P.wMinus = (1 / 16 : K) := by linear_combination hLead / 12
  have hInner (i : Fin 3) : coeff K 2 (P.x i * P.y i) = 2 * (ρ (P.x i) * coeff K 2 (P.x i)) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero,
      (hFirst i).1, (hFirst i).2, zero_mul, zero_add, add_zero, coeff_zero_eq_constantCoeff_apply,
      ← hSecond i]
    change ρ (P.x i) * coeff K 2 (P.x i) + coeff K 2 (P.x i) * ρ (P.y i) = _
    rw [← hXY i]
    ring
  have hM := congrArg (coeff K 6) hMoment
  change coeff K 6 (12 * (P.wPlus * P.wMinus) +
    (PowerSeries.X : A) ^ (4 * P.m) * (∑ i, P.x i * P.y i)) = coeff K 6 (algebraMap k A I) at hM
  rw [hm, Nat.mul_one, map_add, show (12 : A) = C K 12 from (map_ofNat (C K) 12).symm,
    coeff_C_mul, coeff_X_pow_mul', if_pos (by decide : 4 ≤ 6),
    show (6 - 4 : ℕ) = 2 by decide, map_sum, PowerSeries.algebraMap_apply, coeff_C,
    if_neg (by decide : (6 : ℕ) ≠ 0)] at hM
  simp only [hInner, ← Finset.mul_sum] at hM
  rw [powerSeries_coeff_six_of_exterior_gaps P.wPlus P.wMinus hLow, hP, hQ] at hM
  change 12 * (ρ P.wPlus * (-(4 / 81 : K) * ρ P.wMinus * σ) +
    coeff K 3 P.wPlus * coeff K 3 P.wMinus + (-(4 / 81 : K) * ρ P.wPlus * σ) * ρ P.wMinus) + _ = 0 at hM
  change _ + _ - (2 / 27 : K) * σ = 0
  linear_combination hM + (32 / 27 : K) * σ * hProd

end

end SaariVerification.FiniteLaurentNewtonianSystem
