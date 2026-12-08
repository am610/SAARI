import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.MonomialTimeScaledAcceleration

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 10600000 in
/-- With maximal end orders and a varying exterior distance, the
finite transverse path has time order twice the end length order
and middle length order half the end order. -/
theorem finite_transverse_path_critical_orders {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s m : ℕ) (hm : 0 < m) (hms : m < s) (a : K) (ha : a ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (y 0)) (hLarge₁ : IsUnit (x 1)) (hLarge₂ : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 3 → ℕ := ![s, m, s]
    let R (i : Fin 3) := z ^ (n i) * (u i : A)
    let W (i : Fin 3) := (f (R i))⁻¹ ^ 3
    ρ (u 2 : A) = -ρ (u 0 : A) →
    ρ (y 0) + ρ (y 2) ≠ 0 →
    (∀ i, x i * y i = R i ^ 2) →
    (∀ i, D (D (f (x i))) = alternatingPathRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = alternatingPathRelativeForce (f ∘ y) W i + f (extY i)) →
    N = 2 * s ∧ 2 * m = s := by
  intro A L z f t ρ D n R W hOpp hVary hSq hFX hFY
  have hs : 0 < s := hm.trans hms
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : g z = t := PowerSeries.coe_X
  have hz₀ : ρ z = 0 := PowerSeries.constantCoeff_X
  let β (i : Fin 3) := ρ (u i : A)
  let κ (i : Fin 3) := (β i)⁻¹ ^ 3
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hκ (i : Fin 3) : κ i ≠ 0 := pow_ne_zero 3 (inv_ne_zero (hβ i))
  have hκ₂ : κ 2 = -κ 0 := by
    change (ρ (u 2 : A))⁻¹ ^ 3 = -(ρ (u 0 : A))⁻¹ ^ 3
    rw [hOpp, inv_neg]
    ring
  obtain ⟨v₀, hx₀, hb₀⟩ := path_small_factor (z := z) (s := s)
    (y 0) (x 0) hLarge₀ (u 0) ((mul_comm _ _).trans (hSq 0))
  obtain ⟨v₁, hy₁, hb₁⟩ := path_small_factor (z := z) (s := m)
    (x 1) (y 1) hLarge₁ (u 1) (hSq 1)
  obtain ⟨v₂, hx₂, hb₂⟩ := path_small_factor (z := z) (s := s)
    (y 2) (x 2) hLarge₂ (u 2) ((mul_comm _ _).trans (hSq 2))
  let w := alternatingPathScaledWeight z s n u
  let force (p ext : Fin 3 → A) (i : Fin 3) := alternatingPathRelativeForce p w i + z ^ (3 * s) * ext i
  have hMax (i : Fin 3) : n i ≤ s := by fin_cases i; exacts [le_rfl, hms.le, le_rfl]
  have hScaled (p ext : Fin 3 → A)
      (hForce : ∀ i, D (D (f (p i))) = alternatingPathRelativeForce (f ∘ p) W i + f (ext i))
      (i : Fin 3) : f (force p ext i) = t ^ (3 * s) * D (D (f (p i))) := by
    simpa only [hz] using
      alternating_path_scaled_relative_accelerations g D (hz.symm ▸ ht) s n u hMax p ext hForce i
  have hw₀ : w 0 = (↑(u 0)⁻¹ : A) ^ 3 := by
    change z ^ (3 * (s - s)) * (↑(u 0)⁻¹ : A) ^ 3 = _
    rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
  have hw₂ : w 2 = (↑(u 2)⁻¹ : A) ^ 3 := by
    change z ^ (3 * (s - s)) * (↑(u 2)⁻¹ : A) ^ 3 = _
    rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
  have hRes₀ : ρ (w 0) = κ 0 := by rw [hw₀, map_pow, map_units_inv]
  have hRes₂ : ρ (w 2) = κ 2 := by rw [hw₂, map_pow, map_units_inv]
  have hRes₁ : ρ (w 1) = 0 := by
    change ρ (z ^ (3 * (s - m)) * (↑(u 1)⁻¹ : A) ^ 3) = 0
    rw [map_mul, map_pow, hz₀, zero_pow (by omega : 3 * (s - m) ≠ 0), zero_mul]
  have hExt (r : A) : ρ (z ^ (3 * s) * r) = 0 := by
    rw [map_mul, map_pow, hz₀, zero_pow (by omega : 3 * s ≠ 0), zero_mul]
  have hF₀ : ρ (force y extY 0) = -2 * ρ (y 0) * κ 0 := by
    change ρ (-2 * y 0 * w 0 - y 1 * w 1 + z ^ (3 * s) * extY 0) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat,
      hRes₀, hRes₁, hExt, mul_zero, sub_zero, add_zero]
  have hTime := monomial_time_scaled_acceleration_order_lt (k := k) N (3 * s) a (y 0)
    (force y extY 0) (hScaled y extY hFY 0)
    (by rw [hF₀]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num))
      (hLarge₀.map ρ).ne_zero) (hκ 0))
  have hLeadSum : ρ ((v₀ : A) + (v₂ : A)) ≠ 0 := by
    have h₀ : ρ (y 0) * ρ (v₀ : A) = β 0 ^ 2 := by simpa only [map_mul, map_pow] using congrArg ρ hb₀
    have h₂ : ρ (y 2) * ρ (v₂ : A) = β 0 ^ 2 := by
      simpa only [map_mul, map_pow, hOpp, neg_sq, β] using congrArg ρ hb₂
    intro h
    rw [map_add] at h
    have hProd : (ρ (y 0) + ρ (y 2)) * ρ (v₀ : A) = 0 := by
      linear_combination h₀ - h₂ + ρ (y 2) * h
    exact (mul_ne_zero hVary (v₀.map ρ.toMonoidHom).ne_zero) hProd
  have hScaleShift (i : Fin 3) (v : Aˣ) (hi : n i = s) (hx : x i = z ^ (2 * s) * (v : A)) :
      t ^ s * (f (x i) * W i) = f ((v : A) * w i) := by
    have hW : f (w i) = t ^ (3 * s) * W i := by
      simpa only [show f z = t from hz] using
        map_alternating_path_scaled_weight f (show f z ≠ 0 from hz.symm ▸ ht) s n u i hi.le
    rw [hx, map_mul f, map_pow f, show f z = t from hz, map_mul f, hW,
      show t ^ (3 * s) = t ^ s * t ^ (2 * s) by rw [← pow_add]; congr 1; omega]
    ring
  let FSum := -2 * (v₀ : A) * w 0 - 2 * (v₂ : A) * w 2 + z ^ s * (extX 0 + extX 2)
  have hSum : f FSum = t ^ s * D (D (f (x 0 + x 2))) := by
    rw [map_add f (x 0), map_add D, map_add D, hFX 0, hFX 2]
    change f FSum = t ^ s *
      ((-2 * f (x 0) * W 0 - f (x 1) * W 1 + f (extX 0)) +
        (f (x 1) * W 1 - 2 * f (x 2) * W 2 + f (extX 2)))
    have h₀ := hScaleShift 0 v₀ rfl hx₀
    have h₂ := hScaleShift 2 v₂ rfl hx₂
    simp only [map_mul f, FSum, map_add f, map_sub f, map_pow f, map_neg f, map_ofNat f,
      show f z = t from hz] at h₀ h₂ ⊢
    linear_combination 2 * h₀ + 2 * h₂
  have hXSum : x 0 + x 2 = z ^ (2 * s) * ((v₀ : A) + (v₂ : A)) := by rw [hx₀, hx₂, mul_add]
  have hN : N = 2 * s := by
    have h := (monomial_time_scaled_acceleration_coeff (k := k) N s ((2 * s : ℕ) : ℤ) a
      (x 0 + x 2) FSum hSum).1 (by exact_mod_cast (show 2 * s + s < 2 * N by omega))
    rw [hXSum, (laurent_coeffs_of_monomial_mul_powerSeries (2 * s) ((v₀ : A) + (v₂ : A))).2,
      Int.cast_natCast] at h
    have hZero : ((2 * s : ℕ) : K) - (N : K) = 0 :=
      ((mul_eq_zero.mp h).resolve_right hLeadSum |> mul_eq_zero.mp).resolve_left
        (mul_ne_zero (pow_ne_zero 2 ha) (Nat.cast_ne_zero.mpr (by omega)))
    have he : 2 * s = N := Nat.cast_injective (sub_eq_zero.mp hZero)
    exact he.symm
  have hF₁ : ρ (force y extY 1) = -(ρ (y 0) + ρ (y 2)) * κ 0 := by
    change ρ (-y 0 * w 0 - 2 * y 1 * w 1 + y 2 * w 2 + z ^ (3 * s) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat,
      hRes₀, hRes₁, hRes₂, hκ₂, hExt, mul_zero, sub_zero, add_zero]
    ring
  have hFR : ρ (force y extY 1) ≠ 0 := hF₁.trans_ne (mul_ne_zero (neg_ne_zero.mpr hVary) (hκ 0))
  refine ⟨hN, le_antisymm ?_ ?_⟩
  · apply le_of_not_gt
    intro hgt
    have h := (monomial_time_scaled_acceleration_coeff (k := k) N (3 * s) (s : ℤ) a (y 1)
      (force y extY 1) (hScaled y extY hFY 1)).2 (by omega)
    rw [hy₁, (laurent_coeffs_of_monomial_mul_powerSeries (2 * m) (v₁ : A)).1 _ (by omega),
      mul_zero] at h
    exact hFR h.symm
  · apply le_of_not_gt
    intro hlt
    have h := (monomial_time_scaled_acceleration_coeff (k := k) N (3 * s) ((2 * m : ℕ) : ℤ) a (y 1)
      (force y extY 1) (hScaled y extY hFY 1)).1 (by omega)
    rw [hy₁, (laurent_coeffs_of_monomial_mul_powerSeries (2 * m) (v₁ : A)).2, Int.cast_natCast] at h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha)
      (Nat.cast_ne_zero.mpr (by omega))) (sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))))
      (v₁.map ρ.toMonoidHom).ne_zero) h

end

end SaariVerification
