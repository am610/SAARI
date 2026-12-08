import SaariVerification.FiniteAlternatingPathCritical
import SaariVerification.FiniteTransversePathCriticalCorrection
import SaariVerification.FiniteTransversePathCriticalPotential

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 14900000 in
/-- The exact relative Laurent equations and potential exclude the
critical finite transverse alternating path. -/
theorem finite_transverse_path_critical_newtonian_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y extX extY : Fin 3 → K⟦X⟧)
    (hLarge₀ : IsUnit (y 0)) (hLarge₁ : IsUnit (x 1)) (hLarge₂ : IsUnit (y 2)) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-((4 * m : ℕ) : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 3 → ℕ := ![2 * m, m, 2 * m]
    let R (i : Fin 3) := z ^ n i * (u i : A)
    let W (i : Fin 3) := (f (R i))⁻¹ ^ 3
    ρ (u 2 : A) = -ρ (u 0 : A) →
    (∀ i, x i * y i = R i ^ 2) →
    (∑ i, (f (R i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = alternatingPathRelativeForce (f ∘ x) W i + f (extX i)) →
    (∀ i, D (D (f (y i))) = alternatingPathRelativeForce (f ∘ y) W i + f (extY i)) →
    False := by
  intro A L z f t ρ D n R W hOpp hSq hPotential hFX hFY
  let β (i : Fin 3) := ρ (u i : A)
  let κ (i : Fin 3) := (β i)⁻¹ ^ 3
  let V (i : Fin 3) := (↑(u i)⁻¹ : A) ^ 3
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hz : g z = t := PowerSeries.coe_X
  have hz' : f z = t := hz
  have hz₀ : ρ z = 0 := PowerSeries.constantCoeff_X
  obtain ⟨v₀, hx₀, hb₀⟩ := path_small_factor (z := z) (s := 2 * m)
    (y 0) (x 0) hLarge₀ (u 0) ((mul_comm _ _).trans (hSq 0))
  obtain ⟨v₁, hy₁, hb₁⟩ := path_small_factor (z := z) (s := m)
    (x 1) (y 1) hLarge₁ (u 1) (hSq 1)
  obtain ⟨v₂, hx₂, hb₂⟩ := path_small_factor (z := z) (s := 2 * m)
    (y 2) (x 2) hLarge₂ (u 2) ((mul_comm _ _).trans (hSq 2))
  have hW (i : Fin 3) : f (V i) = t ^ (3 * n i) * W i := by
    have h : alternatingPathScaledWeight z (n i) n u i = V i := by
      change z ^ (3 * (n i - n i)) * (↑(u i)⁻¹ : A) ^ 3 = _
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
    simpa only [h, hz'] using map_alternating_path_scaled_weight f
      (show f z ≠ 0 from hz' ▸ ht) (n i) n u i le_rfl
  have hW₁ : f (V 1) = t ^ (3 * m) * W 1 := hW 1
  have hSelf (i : Fin 3) (v : Aˣ) (hi : n i = 2 * m)
      (h : x i = z ^ (2 * (2 * m)) * (v : A)) :
      f (z ^ m * (v : A) * V i) = t ^ (3 * m) * (f (x i) * W i) := by
    rw [h, map_mul f (z ^ m * (v : A)) (V i), hW, hi,
      map_mul f (z ^ m) (v : A), map_pow f z m,
      map_mul f (z ^ (2 * (2 * m))) (v : A), map_pow f z (2 * (2 * m)), hz']
    have hPow : t ^ m * t ^ (3 * (2 * m)) = t ^ (3 * m) * t ^ (2 * (2 * m)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    linear_combination (f (v : A) * W i) * hPow
  let F₀ := -2 * (z ^ m * (v₀ : A) * V 0) - x 1 * V 1 + z ^ (3 * m) * extX 0
  let F₂ := x 1 * V 1 - 2 * (z ^ m * (v₂ : A) * V 2) + z ^ (3 * m) * extX 2
  have hForce₀ : f F₀ = t ^ (3 * m) * D (D (f (x 0))) := by
    rw [hFX 0]
    change f F₀ = t ^ (3 * m) * (-2 * f (x 0) * W 0 - f (x 1) * W 1 + f (extX 0))
    have h := hSelf 0 v₀ rfl hx₀
    simp only [F₀, map_mul f, map_add f, map_sub f, map_ofNat f, map_neg f, map_pow f,
      hz', hW₁] at h ⊢
    linear_combination -2 * h
  have hForce₂ : f F₂ = t ^ (3 * m) * D (D (f (x 2))) := by
    rw [hFX 2]
    change f F₂ = t ^ (3 * m) * (f (x 1) * W 1 - 2 * f (x 2) * W 2 + f (extX 2))
    have h := hSelf 2 v₂ rfl hx₂
    simp only [F₂, map_mul f, map_add f, map_sub f, map_ofNat f, map_pow f, hz', hW₁] at h ⊢
    linear_combination -2 * h
  have hVρ (i : Fin 3) : ρ (V i) = κ i := by
    simp only [V, κ, β, map_pow, map_units_inv]
  have hFρ₀ : ρ F₀ = -ρ (x 1) * κ 1 := by
    simp only [F₀, map_add, map_mul, map_sub, map_neg, map_ofNat, map_pow, hz₀, hVρ,
      zero_pow hm.ne', zero_pow (by omega : 3 * m ≠ 0), mul_zero, zero_mul, neg_zero,
      zero_sub, add_zero, neg_mul]
  have hFρ₂ : ρ F₂ = ρ (x 1) * κ 1 := by
    simp only [F₂, map_add, map_mul, map_sub, map_ofNat, map_pow, hz₀, hVρ,
      zero_pow hm.ne', zero_pow (by omega : 3 * m ≠ 0), mul_zero, zero_mul, sub_zero, add_zero]
  let w := alternatingPathScaledWeight z (2 * m) n u
  let force (i : Fin 3) := alternatingPathRelativeForce y w i + z ^ (3 * (2 * m)) * extY i
  have hMax (i : Fin 3) : n i ≤ 2 * m := by
    fin_cases i
    · exact le_rfl
    · exact show m ≤ 2 * m by omega
    · exact le_rfl
  have hLargeForce (i : Fin 3) : f (force i) = t ^ (6 * m) * D (D (f (y i))) := by
    have h := alternating_path_scaled_relative_accelerations g D (hz.symm ▸ ht)
      (2 * m) n u hMax y extY hFY i
    change f (force i) = g z ^ (3 * (2 * m)) * D (D (f (y i))) at h
    rw [hz, show 3 * (2 * m) = 6 * m by omega] at h
    exact h
  have hMiddleR : ρ (force 1) = -(ρ (y 0) + ρ (y 2)) * κ 0 := by
    have hw (i : Fin 3) (hi : n i = 2 * m) : ρ (w i) = κ i := by
      change ρ (z ^ (3 * (2 * m - n i)) * V i) = _
      rw [hi, Nat.sub_self, mul_zero, pow_zero, one_mul, hVρ]
    have hw₁ : ρ (w 1) = 0 := by
      change ρ (z ^ (3 * (2 * m - m)) * V 1) = _
      rw [map_mul, map_pow, hz₀, zero_pow (by omega : 3 * (2 * m - m) ≠ 0), zero_mul]
    have hκ : κ 2 = -κ 0 := by
      change (ρ (u 2 : A))⁻¹ ^ 3 = -(ρ (u 0 : A))⁻¹ ^ 3
      rw [hOpp, inv_neg]
      ring
    change ρ (-y 0 * w 0 - 2 * y 1 * w 1 + y 2 * w 2 + z ^ (3 * (2 * m)) * extY 1) = _
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_pow, hz₀,
      zero_pow (by omega : 3 * (2 * m) ≠ 0), hw 0 rfl, hw 2 rfl, hw₁, hκ,
      zero_mul, mul_zero, add_zero, sub_zero]
    ring
  let c := PowerSeries.coeff K
  let C := a ^ 2 * (m : K) ^ 2
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))
  have hBelow (d q : A) (s j : ℕ) (h : f q = t ^ s * D (D (f d)))
      (hj : 0 < j) (hN : j ≠ 4 * m) (hLt : j + s < 2 * (4 * m)) : c j d = 0 := by
    have hEq := (monomial_time_scaled_acceleration_coeff (k := k) (4 * m) s (j : ℤ) a d q h).1 (by exact_mod_cast hLt)
    simp only [Int.cast_natCast, LaurentSeries.coeff_coe_powerSeries] at hEq
    exact (mul_eq_zero.mp hEq).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Nat.cast_ne_zero.mpr hj.ne'))
        (sub_ne_zero.mpr (Nat.cast_injective.ne hN)))
  have hBoundary (d q : A) (s j : ℕ) (h : f q = t ^ s * D (D (f d)))
      (hj : j + s = 2 * (4 * m)) :
      a ^ 2 * (j : K) * ((j : K) - ((4 * m : ℕ) : K)) * c j d = ρ q := by
    simpa only [Int.cast_natCast, LaurentSeries.coeff_coe_powerSeries] using
      (monomial_time_scaled_acceleration_coeff (k := k) (4 * m) s (j : ℤ) a d q h).2 (by exact_mod_cast hj)
  have hSmallCoeff (d : A) (v : Aˣ) (h : d = z ^ (2 * (2 * m)) * (v : A)) (j : ℕ) :
      c (j + 4 * m) d = c j (v : A) := by
    rw [h, show 2 * (2 * m) = 4 * m by omega]
    exact PowerSeries.coeff_X_pow_mul (v : A) (4 * m) j
  have hEndGap (d F : A) (v : Aˣ) (h : d = z ^ (2 * (2 * m)) * (v : A))
      (hF : f F = t ^ (3 * m) * D (D (f d))) (j : ℕ) (hj : 0 < j) (hjm : j < m) : c j (v : A) = 0 := by
    rw [← hSmallCoeff d v h j]
    exact hBelow d F (3 * m) (j + 4 * m) hF (by omega) (by omega) (by omega)
  have hEndLead (d F : A) (v : Aˣ) (h : d = z ^ (2 * (2 * m)) * (v : A))
      (hF : f F = t ^ (3 * m) * D (D (f d))) : 5 * C * c m (v : A) = ρ F := by
    have hEq := hBoundary d F (3 * m) (m + 4 * m) hF (by omega)
    rw [hSmallCoeff d v h m] at hEq
    dsimp only [C]
    push_cast at hEq
    linear_combination hEq
  have hMidLead : -4 * C * ρ (v₁ : A) = ρ (force 1) := by
    have h := hBoundary (y 1) (force 1) (6 * m) (2 * m) (hLargeForce 1) (by omega)
    have hLead : c (2 * m) (y 1) = ρ (v₁ : A) := by
      rw [hy₁]
      simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
        PowerSeries.coeff_X_pow_mul (v₁ : A) (2 * m) 0
    rw [hLead] at h
    dsimp only [C]
    push_cast at h
    linear_combination h
  let X : Fin 3 → A := ![y 0, x 1, y 2]
  let Y : Fin 3 → A := ![(v₀ : A), (v₁ : A), (v₂ : A)]
  have hProducts (i : Fin 3) : (u i : A) ^ 2 = X i * Y i := by
    fin_cases i
    · exact hb₀.symm
    · exact hb₁.symm
    · exact hb₂.symm
  have hXGap (i : Fin 3) (hi : i ≠ 1) (j : ℕ) (hj : 0 < j) (hjm : j < m) : c j (X i) = 0 := by
    fin_cases i
    · exact hBelow (y 0) (force 0) (6 * m) j (hLargeForce 0) hj (by omega) (by omega)
    · exact (hi rfl).elim
    · exact hBelow (y 2) (force 2) (6 * m) j (hLargeForce 2) hj (by omega) (by omega)
  have hYGap (i : Fin 3) (hi : i ≠ 1) (j : ℕ) (hj : 0 < j) (hjm : j < m) : c j (Y i) = 0 := by
    fin_cases i
    · exact hEndGap (x 0) F₀ v₀ hx₀ hForce₀ j hj hjm
    · exact (hi rfl).elim
    · exact hEndGap (x 2) F₂ v₂ hx₂ hForce₂ j hj hjm
  exact finite_transverse_path_critical_correction_false m hm C hC u X Y hProducts hXGap hYGap
    hOpp (hBelow (y 0) (force 0) (6 * m) m (hLargeForce 0) hm (by omega) (by omega))
    (hBelow (y 2) (force 2) (6 * m) m (hLargeForce 2) hm (by omega) (by omega))
    ((hEndLead (x 0) F₀ v₀ hx₀ hForce₀).trans hFρ₀)
    ((hEndLead (x 2) F₂ v₂ hx₂ hForce₂).trans hFρ₂)
    (hMidLead.trans hMiddleR) (finite_transverse_path_critical_potential_coeff m hm u hPotential)

end

end SaariVerification
