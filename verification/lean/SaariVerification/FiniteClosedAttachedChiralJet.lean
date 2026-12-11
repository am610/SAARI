import SaariVerification.MonomialTimeVelocityTerms

namespace SaariVerification

noncomputable section

open scoped LaurentSeries BigOperators

set_option maxRecDepth 4600 in
set_option maxHeartbeats 16800000 in
/-- At the critical orders, constant chiral momentum suppresses all
early coefficients of the large inner column. Its first possible
correction pairs with the leading small column at the same degree
as the first exterior chiral correction. -/
theorem closed_attached_critical_chiral_jet {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s d : ℤ) (hd : 0 < d) (hInner : 3 * d = s) (hTime : 2 * N = 3 * s)
    (a : K) (ha : a ≠ 0) (X Y : Fin 3 → K⸨X⸩) (x y : Fin 3 → K)
    (hX : ∀ i, LaurentTermAt (X i) 0 (x i))
    (hY : ∀ i, LaurentTermAt (Y i) (2 * s) (y i))
    (hSum : ∑ i, X i = 0) (hy : y 1 ≠ y 2)
    (hIncident : ∀ j, 0 < j → j < 2 * d → (X 0).coeff j = 0)
    (G : K⸨X⸩) (η ν : K)
    (hG : LaurentTermAt (G - HahnSeries.single 0 (G.coeff 0)) (N - d) ν) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    G + ∑ i, Y i * D (X i) = HahnSeries.single 0 η →
    (∀ i, LaurentTermAt (X i - HahnSeries.single 0 (x i)) (2 * d) ((X i).coeff (2 * d))) ∧
    a * ((2 * d : ℤ) : K) * (∑ i, y i * (X i).coeff (2 * d)) = -ν := by
  intro t D hChiral
  let Z (i : Fin 3) := X i - HahnSeries.single 0 (x i)
  have hDiff (i : Fin 3) : D (Z i) = D (X i) := by
    dsimp only [Z]
    rw [map_sub D, monomial_time_derivative_single_zero (k := k) N a (x i), sub_zero]
  have hLow (j : ℤ) (hj : 0 < j) (hEarlier : ∀ l, 0 < l → l < j → ∀ i, (X i).coeff l = 0)
      (i : Fin 3) : LaurentTermAt (Z i) j ((X i).coeff j) := by
    have hZero (l : ℤ) (hl : l < j) : (Z i).coeff l = 0 := by
      dsimp only [Z]
      rw [HahnSeries.coeff_sub]
      rcases lt_trichotomy l 0 with hn | hz | hp
      · rw [HahnSeries.coeff_single_of_ne hn.ne, (hX i |>.earlier hn).coeff, sub_zero]
      · rw [hz, HahnSeries.coeff_single_same, (hX i).coeff, sub_self]
      · rw [HahnSeries.coeff_single_of_ne hp.ne', hEarlier l hp hl i, sub_zero]
    refine ⟨(LaurentTermAt.of_coeffs hZero).lower, ?_⟩
    dsimp only [Z]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hj.ne', sub_zero]
  have hPair (j : ℤ) (hZ : ∀ i, LaurentTermAt (Z i) j ((X i).coeff j)) :
      LaurentTermAt (∑ i, Y i * D (X i)) (2 * s + j - N)
        (a * (j : K) * (∑ i, y i * (X i).coeff j)) := by
    have hp (i : Fin 3) : LaurentTermAt (Y i * D (X i)) (2 * s + j - N)
        (a * (j : K) * (y i * (X i).coeff j)) := by
      have h := (hZ i).monomial_time_velocity (k := k) N a
      change LaurentTermAt (D (Z i)) (j - N) _ at h
      rw [hDiff] at h
      convert (hY i).mul h using 1
      · omega
      · ring
    rw [Finset.mul_sum]
    exact LaurentTermAt.finset_sum Finset.univ (fun i _ => hp i)
  have hCoeff (j : ℤ) (hj : 0 < j) (hZ : ∀ i, LaurentTermAt (Z i) j ((X i).coeff j)) :
      (G - HahnSeries.single 0 (G.coeff 0)).coeff (2 * s + j - N) +
      a * (j : K) * (∑ i, y i * (X i).coeff j) = 0 := by
    have h := congrArg (fun p : K⸨X⸩ => p.coeff (2 * s + j - N)) hChiral
    change (G + ∑ i, Y i * D (X i)).coeff (2 * s + j - N) =
      (HahnSeries.single 0 η : K⸨X⸩).coeff (2 * s + j - N) at h
    have hn : 2 * s + j - N ≠ 0 := by omega
    rw [HahnSeries.coeff_add, (hPair j hZ).coeff, HahnSeries.coeff_single_of_ne hn] at h
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hn, sub_zero]
    exact h
  have hCentered (j : ℤ) : (X 0).coeff j + (X 1).coeff j + (X 2).coeff j = 0 := by
    have h := congrArg (fun p : K⸨X⸩ => p.coeff j) hSum
    simpa only [Fin.sum_univ_three, HahnSeries.coeff_add, HahnSeries.coeff_zero] using h
  have hEarly (n : ℕ) (hn : 0 < n) (hdn : (n : ℤ) < 2 * d) : ∀ i, (X i).coeff (n : ℤ) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
      have hEarlier (l : ℤ) (hl : 0 < l) (hln : l < (n : ℤ)) (i : Fin 3) : (X i).coeff l = 0 := by
        have he : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl.le
        have h : (X i).coeff (l.toNat : ℤ) = 0 := ih l.toNat (by omega) (by omega) (by omega) i
        rwa [he] at h
      have h1 := hCoeff (n : ℤ) hn' (hLow _ hn' hEarlier)
      have hG0 := (hG.earlier (show 2 * s + (n : ℤ) - N < N - d by omega)).coeff
      rw [hG0, zero_add] at h1
      have hPairZero := (mul_eq_zero.mp h1).resolve_left
        (mul_ne_zero ha (Int.cast_ne_zero.mpr hn'.ne'))
      have h0 := hIncident (n : ℤ) hn' hdn
      have h2 : (X 2).coeff (n : ℤ) = -((X 1).coeff (n : ℤ)) := by
        have h := hCentered (n : ℤ)
        rw [h0, zero_add] at h
        exact eq_neg_of_add_eq_zero_right h
      rw [Fin.sum_univ_three, h0, mul_zero, zero_add, h2] at hPairZero
      have hZero : (y 1 - y 2) * (X 1).coeff (n : ℤ) = 0 := by linear_combination hPairZero
      have h1' := (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hy)
      rw [h1', neg_zero] at h2
      intro i
      fin_cases i
      · exact h0
      · exact h1'
      · exact h2
  have hZ := hLow (2 * d) (by omega) (fun l hl hld => by
    have he : (l.toNat : ℤ) = l := Int.toNat_of_nonneg hl.le
    simpa only [he] using hEarly l.toNat (by omega) (by omega))
  refine ⟨hZ, ?_⟩
  have h := hCoeff (2 * d) (by omega) hZ
  rw [show 2 * s + 2 * d - N = N - d by omega, hG.coeff] at h
  linear_combination h

end

end SaariVerification
