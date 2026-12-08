import SaariVerification.FiniteTriangleCenteredInvariants
import SaariVerification.MonomialTimeRegularVelocity

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3900 in
set_option maxHeartbeats 13300000 in
/-- The first regular exterior velocities are determined by angular
momentum, inertia, and the leading centered triangle pairing. -/
theorem finite_transverse_triangle_outer_velocity {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (x y : Fin 3 → K⟦X⟧) (wPlus wMinus FPlus FMinus : K⟦X⟧)
    (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0) (I J : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let X := Fin.cons (α := fun _ => L) (3 * f wPlus) (fun i => f (x i) - f wPlus)
    let Y := Fin.cons (α := fun _ => L) (3 * f wMinus) (fun i => f (z ^ N * y i) - f wMinus)
    (∑ i, X i * Y i) = algebraMap k L I →
    (∑ i, (X i * D (Y i) - D (X i) * Y i)) = algebraMap k L J →
    f FPlus = D (D (f wPlus)) → f FMinus = D (D (f wMinus)) →
    ∃ vPlus vMinus : A, f vPlus = D (f wPlus) ∧ f vMinus = D (f wMinus) ∧
      ρ vPlus = a * (N : K) * PowerSeries.coeff K N wPlus ∧
      ρ vMinus = a * (N : K) * PowerSeries.coeff K N wMinus ∧
      12 * ρ wMinus * ρ vPlus = -(algebraMap k K J) / 2 ∧
      12 * ρ wPlus * ρ vMinus = algebraMap k K J / 2 - a * (N : K) * (∑ i, ρ (x i) * ρ (y i)) := by
  intro A L z f t ρ D X Y hI hJ hAccP hAccM
  letI : Module k L := Algebra.toModule
  let m : L := algebraMap k L J
  let U := ∑ i, X i * D (Y i)
  let V := ∑ i, D (X i) * Y i
  have hDiff : U - V = m := by
    rw [Finset.sum_sub_distrib] at hJ
    exact hJ
  have hSum : U + V = 0 := by
    have h := congrArg D hI
    rw [D.map_algebraMap, map_sum] at h
    change (∑ i, D (X i * Y i)) = 0 at h
    simp only [D.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h
    have hSwap : (∑ i, Y i * D (X i)) = V := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hSwap] at h
    exact h
  have hTwo : (2 : L) ≠ 0 := by
    let c : K →+* L := HahnSeries.C
    rw [← map_ofNat c 2, ← map_zero c]
    exact fun h => two_ne_zero (HahnSeries.C_injective h)
  have hU : U = m / 2 := by
    apply (eq_div_iff hTwo).mpr
    linear_combination hDiff + hSum
  have hV : V = -m / 2 := by
    apply (eq_div_iff hTwo).mpr
    linear_combination hSum - hDiff
  obtain ⟨vPlus, hVP, hVP₀⟩ := exists_monomial_time_regular_velocity (k := k) N a ha wPlus FPlus hAccP
  obtain ⟨vMinus, hVM, hVM₀⟩ := exists_monomial_time_regular_velocity (k := k) N a ha wMinus FMinus hAccM
  have hScaledX (i : Fin 3) := exists_monomial_time_scaled_velocity (k := k) N a (x i)
  have hExactY (i : Fin 3) := exists_monomial_time_velocity_of_factored_position (k := k) N a (y i)
  choose dX hDX hDX₀ using hScaledX
  choose dY hDY hDY₀ using hExactY
  have hDXρ (i : Fin 3) : ρ (dX i) = 0 := hDX₀ i
  have hDYρ (i : Fin 3) : ρ (dY i) = a * (N : K) * ρ (y i) := hDY₀ i
  let X₁ : Fin 3 → L := f ∘ x
  let Y₁ (i : Fin 3) := f (z ^ N * y i)
  have hX₁ : ∑ i, X₁ i = 0 := by simpa only [map_sum, map_zero] using congrArg f hX
  have hY₁ : ∑ i, Y₁ i = 0 := by
    have h : (∑ i, z ^ N * y i) = 0 := by rw [← Finset.mul_sum, hY, mul_zero]
    simpa only [map_sum, map_zero] using congrArg f h
  have hDZero (S : Fin 3 → L) (hS : ∑ i, S i = 0) : ∑ i, (D ∘ S) i = 0 := by
    change (∑ i, D (S i)) = 0
    rw [← map_sum D, hS, map_zero]
  have hDX' : D ∘ X =
      Fin.cons (α := fun _ => L) (3 * D (f wPlus)) (fun i => D (X₁ i) - D (f wPlus)) :=
    derivation_four_centered_column D X₁ (f wPlus)
  have hDY' : D ∘ Y =
      Fin.cons (α := fun _ => L) (3 * D (f wMinus)) (fun i => D (Y₁ i) - D (f wMinus)) :=
    derivation_four_centered_column D Y₁ (f wMinus)
  have hUpper : U = 12 * (f wPlus * D (f wMinus)) + ∑ i, X₁ i * D (Y₁ i) := by
    change (∑ i, X i * (D ∘ Y) i) = _
    rw [hDY']
    exact four_centered_pairing X₁ (D ∘ Y₁) (f wPlus) (D (f wMinus)) hX₁ (hDZero Y₁ hY₁)
  have hLower : V = 12 * (D (f wPlus) * f wMinus) + ∑ i, D (X₁ i) * Y₁ i := by
    change (∑ i, (D ∘ X) i * Y i) = _
    rw [hDX']
    exact four_centered_pairing (D ∘ X₁) Y₁ (D (f wPlus)) (f wMinus) (hDZero X₁ hX₁) hY₁
  have hYProduct (i : Fin 3) : X₁ i * D (Y₁ i) = f (x i * dY i) := by
    change f (x i) * D (f (z ^ N * y i)) = _
    have h : f (dY i) = D (f (z ^ N * y i)) := hDY i
    rw [map_mul f (x i) (dY i), h]
  have hXProduct (i : Fin 3) : D (X₁ i) * Y₁ i = f (dX i * y i) := by
    change D (f (x i)) * f (z ^ N * y i) = _
    have hz : f z = t := PowerSeries.coe_X
    rw [map_mul f (z ^ N) (y i), map_pow f z, hz, map_mul f (dX i), hDX]
    ring
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hAbove : 12 * (wPlus * vMinus) + (∑ i, x i * dY i) = algebraMap k A (J / 2) := by
    apply hf
    rw [map_add f, map_mul f, map_mul f wPlus vMinus, map_ofNat f, hVM, map_sum f]
    simp_rw [← hYProduct]
    rw [← hUpper, hU]
    change m / 2 = algebraMap k L (J / 2)
    rw [map_div₀, map_ofNat]
  have hBelow : 12 * (vPlus * wMinus) + (∑ i, dX i * y i) = algebraMap k A (-J / 2) := by
    apply hf
    rw [map_add f, map_mul f, map_mul f vPlus wMinus, map_ofNat f, hVP, map_sum f]
    simp_rw [← hXProduct]
    rw [← hLower, hV]
    change -m / 2 = algebraMap k L (-J / 2)
    rw [map_div₀, map_neg, map_ofNat]
  have hGround (c : k) : ρ (algebraMap k A c) = algebraMap k K c := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  refine ⟨vPlus, vMinus, hVP, hVM, hVP₀, hVM₀, ?_, ?_⟩
  · have h := congrArg ρ hBelow
    simp only [map_add, map_mul, map_sum, map_ofNat, hDXρ, zero_mul, Finset.sum_const_zero,
      add_zero, hGround, map_div₀, map_neg] at h
    linear_combination h
  · have h := congrArg ρ hAbove
    simp only [map_add, map_mul, map_sum, map_ofNat, hDYρ, hGround, map_div₀] at h
    have hScale : (∑ i, ρ (x i) * (a * (N : K) * ρ (y i))) =
        a * (N : K) * (∑ i, ρ (x i) * ρ (y i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hScale] at h
    linear_combination h

end

end SaariVerification
