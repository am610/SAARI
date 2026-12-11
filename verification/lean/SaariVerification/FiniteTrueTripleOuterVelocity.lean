import SaariVerification.FiniteTrueTripleForce
import SaariVerification.FourCenteredChiralPairing
import SaariVerification.MonomialTimeRegularVelocity
import SaariVerification.MonomialTimeVelocityTerms

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 13900000 in
/-- In the cube-root chart the inner position-velocity pairings start
at positive degree, so the outside velocities carry all the limiting
angular momentum. -/
theorem CenteredTrueTriple.outer_velocity_coefficients {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ≠ 0) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTrueTriple S), P.m = 1 →
      let ρ := constantCoeff K
      (12 * ρ P.wPlus * (a * 3 * coeff K 3 P.wMinus) = algebraMap k K J / 2) ∧
      (12 * ρ P.wMinus * (a * 3 * coeff K 3 P.wPlus) = -(algebraMap k K J) / 2) := by
  intro t D S P hm ρ
  let A := K⟦X⟧
  let L := K⸨X⸩
  let f := HahnSeries.ofPowerSeries ℤ K
  let z := (PowerSeries.X : A)
  let X (i : Fin 3) := f (z ^ 2 * P.x i)
  let Y (i : Fin 3) := f (z ^ 2 * P.y i)
  let p := f P.wPlus
  let q := f P.wMinus
  let x₁ := Fin.cons (α := fun _ => L) (3 * p) (fun i => X i - p)
  let y₁ := Fin.cons (α := fun _ => L) (3 * q) (fun i => Y i - q)
  have hC (v : Fin 3 → A) (hv : ∑ i, v i = 0) : (∑ i, f (z ^ 2 * v i)) = 0 := by
    rw [← map_sum, ← Finset.mul_sum, hv, mul_zero, map_zero]
  have hx : ∑ i, X i = 0 := hC P.x P.centered_x
  have hy : ∑ i, Y i = 0 := hC P.y P.centered_y
  have hSX (i : Fin 4) : f (S.x i) = x₁ i := by
    rw [P.position_x, hm]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * P.wPlus) = 3 * p
      rw [map_mul f, map_ofNat f]
    · change f (z ^ 2 * P.x j - P.wPlus) = X j - p
      rw [map_sub f]
  have hSY (i : Fin 4) : f (S.y i) = y₁ i := by
    rw [P.position_y, hm]
    refine Fin.cases ?_ (fun j => ?_) i
    · change f (3 * P.wMinus) = 3 * q
      rw [map_mul f, map_ofNat f]
    · change f (z ^ 2 * P.y j - P.wMinus) = Y j - q
      rw [map_sub f]
  have hMoment := S.moment
  have hAngular := S.angular
  change (∑ i, f (S.x i) * f (S.y i)) = _ at hMoment
  change (∑ i, (f (S.x i) * D (f (S.y i)) - D (f (S.x i)) * f (S.y i))) = _ at hAngular
  simp only [hSX, hSY] at hMoment hAngular
  obtain ⟨hPlus, hMinus⟩ := four_centered_chiral_pairings D X Y p q I J hx hy hMoment hAngular
  obtain ⟨hFP, hFQ, _, _⟩ := CenteredTrueTriple.force_equations a 3 I J U S P
  obtain ⟨vp, hvp, hvp₀⟩ := exists_monomial_time_regular_velocity (k := k) 3 a ha P.wPlus _ hFP.symm
  obtain ⟨vq, hvq, hvq₀⟩ := exists_monomial_time_regular_velocity (k := k) 3 a ha P.wMinus _ hFQ.symm
  have hp (j : ℕ) (v : A) : LaurentTermAt (f (z ^ j * v)) (j : ℤ) (ρ v) := by
    have he := laurent_zpow_mul_powerSeries_coeff (K := K) (j : ℤ) v
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f, map_pow f, hz, ← zpow_natCast]
    exact ⟨(LaurentTermAt.of_coeffs he.1).lower, he.2⟩
  have hReg (v : A) : LaurentTermAt (f v) 0 (ρ v) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero] using hp 0 v
  have hP₀ : LaurentTermAt p 0 (ρ P.wPlus) := hReg _
  have hQ₀ : LaurentTermAt q 0 (ρ P.wMinus) := hReg _
  have hVP : LaurentTermAt (D p) 0 (a * 3 * coeff K 3 P.wPlus) := by
    have he : f vp = D p := hvp
    rw [← he]
    have hValue : ρ vp = a * 3 * coeff K 3 P.wPlus := by simpa only [Nat.cast_ofNat] using hvp₀
    rw [← hValue]
    exact hReg vp
  have hVQ : LaurentTermAt (D q) 0 (a * 3 * coeff K 3 P.wMinus) := by
    have he : f vq = D q := hvq
    rw [← he]
    have hValue : ρ vq = a * 3 * coeff K 3 P.wMinus := by simpa only [Nat.cast_ofNat] using hvq₀
    rw [← hValue]
    exact hReg vq
  have hXP (i : Fin 3) : LaurentTermAt (X i) 2 (ρ (P.x i)) := hp 2 (P.x i)
  have hYP (i : Fin 3) : LaurentTermAt (Y i) 2 (ρ (P.y i)) := hp 2 (P.y i)
  have hXPair (i : Fin 3) : LaurentTermAt (X i * D (Y i)) 0 0 := by
    exact ((hXP i).mul ((hYP i).monomial_time_velocity (k := k) 3 a)).earlier (by omega)
  have hYPair (i : Fin 3) : LaurentTermAt (D (X i) * Y i) 0 0 := by
    exact (((hXP i).monomial_time_velocity (k := k) 3 a).mul (hYP i)).earlier (by omega)
  have hSumP : LaurentTermAt (∑ i, X i * D (Y i)) 0 0 := by
    simpa only [Finset.sum_const_zero] using LaurentTermAt.finset_sum Finset.univ (fun i _ => hXPair i)
  have hSumM : LaurentTermAt (∑ i, D (X i) * Y i) 0 0 := by
    simpa only [Finset.sum_const_zero] using LaurentTermAt.finset_sum Finset.univ (fun i _ => hYPair i)
  have hNat (n : ℕ) : LaurentTermAt (n : L) 0 (n : K) := by
    simpa only [← HahnSeries.C_apply, map_natCast] using LaurentTermAt.const (n : K)
  have hCoefP := (hNat 2 |>.mul (((hNat 12).mul (hP₀.mul hVQ)).add hSumP)).coeff
  have hCoefM := (hNat 2 |>.mul (((hNat 12).mul (hVP.mul hQ₀)).add hSumM)).coeff
  change 2 * (12 * (p * D q) + ∑ i, X i * D (Y i)) = _ at hPlus
  change 2 * (12 * (D p * q) + ∑ i, D (X i) * Y i) = _ at hMinus
  norm_num only [Nat.cast_ofNat, zero_add, add_zero] at hCoefP hCoefM
  rw [hPlus] at hCoefP
  rw [hMinus] at hCoefM
  have hScalar : (algebraMap k L J).coeff 0 = algebraMap k K J := by
    simp only [L, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same]
  rw [hScalar] at hCoefP
  rw [HahnSeries.coeff_neg, hScalar] at hCoefM
  exact ⟨by linear_combination -hCoefP / 2, by linear_combination -hCoefM / 2⟩

end

end SaariVerification.FiniteLaurentNewtonianSystem
