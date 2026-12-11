import SaariVerification.FiniteAlternatingPathOrders
import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3800 in
set_option maxHeartbeats 10800000 in
/-- A finite transverse alternating path cannot have its middle length
among the longest vanishing orders. The two end accelerations would
force equal orders, and their leading coefficients conflict with the potential. -/
theorem finite_transverse_path_middle_order_lt_max {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s : ℕ) (hs : 0 < s) (a : K) (ha : a ≠ 0)
    (n : Fin 3 → ℕ) (u : Fin 3 → K⟦X⟧ˣ) (hPositive : ∀ i, 0 < n i) (hMax : ∀ i, n i ≤ s)
    (x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (y 0)) (hLarge₁ : IsUnit (x 1)) (hLarge₂ : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let R (i : Fin 3) := z ^ (n i) * (u i : A)
    let W (i : Fin 3) := (f (R i))⁻¹ ^ 3
    (∀ i, x i * y i = R i ^ 2) →
    (∑ i, (f (R i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = alternatingPathRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = alternatingPathRelativeForce (f ∘ y) W i + f (extY i)) →
    n 1 < s := by
  intro A L z f t D R W hSquare hPotential hFX hFY
  by_contra! hMiddle
  have hM : n 1 = s := le_antisymm (hMax 1) hMiddle
  let ρ := PowerSeries.constantCoeff K
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : Irreducible z := PowerSeries.X_irreducible
  have hzt : g z = t := PowerSeries.coe_X
  have hzρ : ρ z = 0 := PowerSeries.constantCoeff_X
  have hCases := alternating_path_maximal_orders f hf hz s hs n u hMax ⟨1, hM⟩ hPotential
  have hOneEnd : n 0 = s ∨ n 2 = s := by
    rcases hCases with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.2.2.1
    · exact Or.inl h.1
  let b := IsLocalRing.ResidueField A
  let e : b ≃+* K := PowerSeries.residueFieldOfPowerSeries
  have he (p : A) : e (IsLocalRing.residue A p) = ρ p := rfl
  let β (i : Fin 3) := ρ (u i : A)
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  let κ (i : Fin 3) := (β i)⁻¹ ^ 3
  have hκ (i : Fin 3) : κ i ≠ 0 := pow_ne_zero 3 (inv_ne_zero (hβ i))
  obtain ⟨v₀, hx₀, hProd₀⟩ := path_small_factor (z := z) (s := n 0)
    (y 0) (x 0) hLarge₀ (u 0) ((mul_comm _ _).trans (hSquare 0))
  obtain ⟨v₁, hy₁, hProd₁⟩ := path_small_factor (z := z) (s := n 1)
    (x 1) (y 1) hLarge₁ (u 1) (hSquare 1)
  obtain ⟨v₂, hx₂, hProd₂⟩ := path_small_factor (z := z) (s := n 2)
    (y 2) (x 2) hLarge₂ (u 2) ((mul_comm _ _).trans (hSquare 2))
  let w := alternatingPathScaledWeight z s n u
  let force (p ext : Fin 3 → A) (i : Fin 3) := alternatingPathRelativeForce p w i + z ^ (3 * s) * ext i
  have hScaled (p ext : Fin 3 → A)
      (hForce : ∀ i, D (D (f (p i))) = alternatingPathRelativeForce (f ∘ p) W i + f (ext i))
      (i : Fin 3) : f (force p ext i) = t ^ (3 * s) * D (D (f (p i))) := by
    simpa only [hzt] using
      alternating_path_scaled_relative_accelerations g D (hzt.symm ▸ ht) s n u hMax p ext hForce i
  have hRes (i : Fin 3) (hi : n i = s) : ρ (w i) = κ i := by
    change ρ (z ^ (3 * (s - n i)) * (↑(u i)⁻¹ : A) ^ 3) = _
    rw [hi, Nat.sub_self, mul_zero, pow_zero, one_mul, map_pow, map_units_inv]
  have hExt (q : A) : ρ (z ^ (3 * s) * q) = 0 := by
    rw [map_mul, map_pow, hzρ, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hEndResidue (i : Fin 3) (v : Aˣ) (h : x i = z ^ (2 * n i) * (v : A)) (hi : 0 < n i) :
      ρ (x i) = 0 := by rw [h, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * n i ≠ 0), zero_mul]
  have hF₀ (h : 0 < n 0) : ρ (force x extX 0) = -ρ (x 1) * κ 1 := by
    change ρ (-2 * x 0 * w 0 - x 1 * w 1 + z ^ (3 * s) * extX 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, hEndResidue 0 v₀ hx₀ h,
      mul_zero, zero_mul, neg_zero, zero_sub, hRes 1 hM, hExt, add_zero, neg_mul]
  have hF₂ (h : 0 < n 2) : ρ (force x extX 2) = ρ (x 1) * κ 1 := by
    change ρ (x 1 * w 1 - 2 * x 2 * w 2 + z ^ (3 * s) * extX 2) = _
    simp only [map_add, map_sub, map_mul, map_ofNat, hEndResidue 2 v₂ hx₂ h,
      mul_zero, zero_mul, sub_zero, hRes 1 hM, hExt, add_zero]
  have hCoeff (m : ℕ) (v : Aˣ) (j : ℤ) :
      (f (z ^ m * (v : A))).coeff (j + (m : ℤ)) = (f (v : A)).coeff j := by
    rw [map_mul f, map_pow f, show f z = t from hzt, ← zpow_natCast,
      ← RatFunc.single_zpow (m : ℤ), HahnSeries.coeff_single_mul_add, one_mul]
  have hLead (m : ℕ) (v : Aˣ) :
      (f (z ^ m * (v : A))).coeff (m : ℤ) = ρ (v : A) := by
    have h := hCoeff m v 0
    rw [zero_add] at h
    exact h.trans ((LaurentSeries.coeff_coe_powerSeries (v : A) 0).trans
      (PowerSeries.coeff_zero_eq_constantCoeff_apply (v : A)))
  have hZero (m : ℕ) (v : Aˣ) (j : ℤ) (hj : j < (m : ℤ)) :
      (f (z ^ m * (v : A))).coeff j = 0 := by
    have h := hCoeff m v (j - (m : ℤ))
    rw [sub_add_cancel] at h
    exact h.trans (HahnSeries.coeff_eq_zero_of_lt_order
      ((show j - (m : ℤ) < 0 by omega).trans_le (laurent_order_nonnegative_of_powerSeries (v : A))))
  have hAt (p ext : Fin 3 → A) (i : Fin 3) (j : ℤ)
      (hF : f (force p ext i) = t ^ (3 * s) * D (D (f (p i)))) :=
    monomial_time_scaled_acceleration_coeff (k := k) N (3 * s) j a (p i) (force p ext i) hF
  have hNonzero : ρ (x 1) ≠ 0 := (hLarge₁.map ρ).ne_zero
  have hLower (i : Fin 3) (v : Aˣ) (hi : x i = z ^ (2 * s) * (v : A))
      (hF : ρ (force x extX i) ≠ 0) : 5 * s ≤ 2 * N := by
    apply le_of_not_gt
    intro hT
    let j := 2 * (N : ℤ) - 3 * (s : ℤ)
    have h := (hAt x extX i j (hScaled x extX hFX i)).2 (by dsimp only [j]; push_cast; ring)
    rw [hi, hZero (2 * s) v j (by dsimp only [j]; omega), mul_zero] at h
    exact hF h.symm
  have hT : 5 * s ≤ 2 * N := by
    rcases hOneEnd with h | h
    · exact hLower 0 v₀ (by rwa [h] at hx₀) (by rw [hF₀ (h.symm ▸ hs)]; exact mul_ne_zero (neg_ne_zero.mpr hNonzero) (hκ 1))
    · exact hLower 2 v₂ (by rwa [h] at hx₂) (by rw [hF₂ (h.symm ▸ hs)]; exact mul_ne_zero hNonzero (hκ 1))
  have hEarly (i : Fin 3) (v : Aˣ) (hi : x i = z ^ (2 * n i) * (v : A))
      (hn : 0 < n i) (hOrd : 2 * n i + 3 * s < 2 * N) : False := by
    have h := (hAt x extX i ((2 * n i : ℕ) : ℤ) (hScaled x extX hFX i)).1 (by exact_mod_cast hOrd)
    rw [hi, hLead, Int.cast_natCast] at h
    have hv : ρ (v : A) ≠ 0 := (v.map ρ.toMonoidHom).ne_zero
    have hni : ((2 * n i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : ((2 * n i : ℕ) : K) - (N : K) = 0 :=
      ((mul_eq_zero.mp h).resolve_right hv |> mul_eq_zero.mp).resolve_left
        (mul_ne_zero (pow_ne_zero 2 ha) hni)
    have hEq : 2 * n i = N := Nat.cast_injective (sub_eq_zero.mp heq)
    have := hMax i
    omega
  have hBoth : n 0 = s ∧ n 2 = s := by
    rcases hCases with h | h | h | h
    · exact ⟨h.1, h.2.2.1⟩
    · exact (hEarly 2 v₂ hx₂ (hPositive 2) (by omega)).elim
    · exact (hEarly 0 v₀ hx₀ (hPositive 0) (by omega)).elim
    · exact (h.2.1.ne hM).elim
  have hTime : 5 * s = 2 * N := by
    apply le_antisymm hT
    apply le_of_not_gt
    intro hn
    exact hEarly 0 v₀ hx₀ (hBoth.1.symm ▸ hs) (by omega)
  have hCancel : (β 0)⁻¹ + (β 1)⁻¹ + (β 2)⁻¹ = 0 := by
    rcases hCases with h | h | h | h
    · simpa only [map_add, map_inv₀, map_zero, he, β] using congrArg e h.2.2.2
    · exact (h.2.2.1.ne hBoth.2).elim
    · exact (h.1.ne hBoth.1).elim
    · exact (h.2.1.ne hM).elim
  let scale := a ^ 2 * ((2 * s : ℕ) : K) * (((2 * s : ℕ) : K) - (N : K))
  have hScale : scale ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha)
    (Nat.cast_ne_zero.mpr (by omega))) (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega)))
  have hForce₁ : ρ (force y extY 1) = -ρ (y 0) * κ 0 + ρ (y 2) * κ 2 := by
    have hy : ρ (y 1) = 0 := by
      rw [hy₁, hM, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * s ≠ 0), zero_mul]
    change ρ (-y 0 * w 0 - 2 * y 1 * w 1 + y 2 * w 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, hy, mul_zero, zero_mul,
      sub_zero, hRes 0 hBoth.1, hRes 2 hBoth.2, hExt, add_zero]
  have hAtLead (p ext : Fin 3 → A) (i : Fin 3) (v : Aˣ)
      (hP : p i = z ^ (2 * s) * (v : A))
      (hF : f (force p ext i) = t ^ (3 * s) * D (D (f (p i)))) :
      scale * ρ (v : A) = ρ (force p ext i) := by
    have h := (hAt p ext i ((2 * s : ℕ) : ℤ) hF).2 (by exact_mod_cast (show 2 * s + 3 * s = 2 * N by omega))
    rw [hP, hLead, Int.cast_natCast] at h
    exact h
  have h₀ := (hAtLead x extX 0 v₀ (by rwa [hBoth.1] at hx₀) (hScaled x extX hFX 0)).trans
    (hF₀ (hBoth.1.symm ▸ hs))
  have h₁ := (hAtLead y extY 1 v₁ (by rwa [hM] at hy₁) (hScaled y extY hFY 1)).trans hForce₁
  have h₂ := (hAtLead x extX 2 v₂ (by rwa [hBoth.2] at hx₂) (hScaled x extX hFX 2)).trans
    (hF₂ (hBoth.2.symm ▸ hs))
  have hPair (g : A) (v : Aˣ) (i : Fin 3) (h : g * (v : A) = (u i : A) ^ 2) :
      ρ g * ρ (v : A) = β i ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ h
  have hEq : scale * (β 1 ^ 2 * κ 1) = scale * (β 0 ^ 2 * κ 0 + β 2 ^ 2 * κ 2) := by
    rw [← hPair _ _ _ hProd₁, ← hPair _ _ _ hProd₀, ← hPair _ _ _ hProd₂]
    linear_combination (ρ (x 1) * κ 1) * h₁ - (ρ (y 0) * κ 0) * h₀ - (ρ (y 2) * κ 2) * h₂
  have hInv (i : Fin 3) : β i ^ 2 * κ i = (β i)⁻¹ := by
    dsimp only [κ]
    field_simp [hβ i]
    ring
  rw [hInv, hInv, hInv] at hEq
  have hBad : 2 * (β 1)⁻¹ = 0 := by linear_combination mul_left_cancel₀ hScale hEq + hCancel
  exact (mul_ne_zero (by norm_num) (inv_ne_zero (hβ 1))) hBad

end

end SaariVerification
