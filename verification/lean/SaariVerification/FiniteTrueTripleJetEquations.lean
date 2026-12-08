import SaariVerification.FiniteTrueTripleForce
import SaariVerification.MonomialTimeCoefficientRecurrence

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 7300000 in
/-- In the true-triple coefficient recurrence the internal force
has a term at the same degree as the unknown divided position. -/
theorem CenteredTrueTriple.inner_jet_equations {k K : Type*}
    [Field k] [CharZero k] [Field K] [Algebra k K] (a : K) (N : ℕ) (I J U : k) :
    let A := K⟦X⟧
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let z := (PowerSeries.X : A)
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), 3 * P.m = N →
      let cPlus (i : Fin 3) := 4 * P.wPlus - z ^ (2 * P.m) * P.x i
      let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ (2 * P.m) * P.y i
      let mul (j : ℕ) := a ^ 2 * ((j : K) + 2 * (P.m : K)) * ((j : K) - (P.m : K))
      (∀ i j, mul j * coeff K j (P.x i) = coeff K j (triangleLiftedForce P.u P.x i) +
        (if 4 * P.m ≤ j then coeff K (j - 4 * P.m) (triangleCenteredExteriorForce (k := k) P.e cPlus i) else 0)) ∧
      (∀ i j, mul j * coeff K j (P.y i) = coeff K j (triangleLiftedForce P.u P.y i) +
        (if 4 * P.m ≤ j then coeff K (j - 4 * P.m) (triangleCenteredExteriorForce (k := k) P.e cMinus i) else 0)) := by
  intro A t z D S P hN cPlus cMinus mul
  let f := HahnSeries.ofPowerSeries ℤ K
  obtain ⟨_, _, hPlus, hMinus⟩ := CenteredTrueTriple.force_equations a N I J U S P
  have hOrder : 4 * P.m + 2 * P.m + 0 = 2 * N := by omega
  have hCoeff (V : Fin 3 → A) (c : Fin 3 → A)
      (h : ∀ i,
        f (triangleLiftedForce P.u V i + z ^ (4 * P.m) *
          triangleCenteredExteriorForce (k := k) P.e c i) =
          t ^ (4 * P.m) * D (D (f (z ^ (2 * P.m) * V i)))) (i : Fin 3) (j : ℕ) :
      mul j * coeff K j (V i) = coeff K j (triangleLiftedForce P.u V i) +
        (if 4 * P.m ≤ j then coeff K (j - 4 * P.m) (triangleCenteredExteriorForce (k := k) P.e c i) else 0) := by
    have hRec := monomial_time_acceleration_coefficient_recurrence (k := k) N (4 * P.m) (2 * P.m)
      0 j hOrder a (V i) _ (h i)
    dsimp only [z] at hRec
    simp only [zero_le, if_true, Nat.sub_zero, map_add, coeff_X_pow_mul'] at hRec
    have hN' : (N : K) = 3 * (P.m : K) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : K)) hN.symm
    rw [hN', Nat.cast_mul, Nat.cast_ofNat] at hRec
    dsimp only [mul]
    linear_combination hRec
  exact ⟨hCoeff P.x cPlus hPlus, hCoeff P.y cMinus hMinus⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
