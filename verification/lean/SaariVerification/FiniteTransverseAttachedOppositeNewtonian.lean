import SaariVerification.FiniteTransverseAttachedCriticalCorrection
import SaariVerification.FiniteTransverseAttachedIncidentScaledForce
import SaariVerification.FiniteTransverseAttachedPlusScaledForce
import SaariVerification.FiniteTransverseMixedPotential
import SaariVerification.MonomialTimeRegularizedForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 3800 in
set_option maxHeartbeats 14900000 in
/-- Exact Laurent forces exclude the critical attached triangle with
maximal opposite and attachment lengths. -/
theorem finite_transverse_attached_opposite_newtonian_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (vA : K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let ρ := PowerSeries.constantCoeff K
    let D := scaledLaurentEuler (t ^ (-((4 * m : ℕ) : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 4 → ℕ := ![m, m, 2 * m, 2 * m]
    let R (i : Fin 4) := z ^ n i * (u i : A)
    let X : Fin 3 → A := ![x 0, x 1, x 1 - x 0]
    ρ (x 0) ≠ ρ (x 1) →
    y 0 = z ^ (2 * n 0) * (v 0 : A) →
    y 1 = z ^ (2 * n 1) * (v 1 : A) →
    y 1 - y 0 = z ^ (2 * n 2) * (v 2 : A) →
    x 2 = z ^ (2 * n 3) * (vA : A) →
    (∀ i : Fin 3, (u i.castSucc : A) ^ 2 = X i * (v i : A)) →
    (u 3 : A) ^ 2 = y 2 * (vA : A) →
    (∑ i, (f (R i))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = attachedTriangleRelativeForce (f ∘ x)
      (fun j => (f (R j))⁻¹ ^ 3) i + f (extX i)) →
    (∀ i, D (D (f (y i))) = attachedTriangleRelativeForce (f ∘ y)
      (fun j => (f (R j))⁻¹ ^ 3) i + f (extY i)) →
    False := by
  intro A L z f t ρ D n R X hDistinct hy₀ hy₁ hy₂ hx₂ hSq hAttach hPotential hFX hFY
  let c := PowerSeries.coeff K
  let C := a ^ 2 * (m : K) ^ 2
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))
  have hMax (i : Fin 4) : n i ≤ 2 * m := by
    fin_cases i
    · exact show m ≤ 2 * m by omega
    · exact show m ≤ 2 * m by omega
    · exact le_rfl
    · exact le_rfl
  have hLt (i : Fin 3) : n i.castSucc < 3 * n 3 := (hMax i.castSucc).trans_lt
    (show 2 * m < 3 * n 3 by change 2 * m < 3 * (2 * m); omega)
  obtain ⟨F, hMinus⟩ := finite_transverse_attached_incident_minus_scaled_force
    D n hLt u v y extY hy₀ hy₁ hy₂ hFY
  obtain ⟨G, hPlus, hPlusResidue⟩ := finite_transverse_attached_plus_scaled_force
    D m hm n rfl rfl (by change 2 * m < 3 * m; omega) u vA x extX hx₂ hFX
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hz : g z = t := PowerSeries.coe_X
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let w := attachedTriangleScaledWeight z (2 * m) n u
  let E (p ext : Fin 3 → A) (i : Fin 3) :=
    attachedTriangleRelativeForce p w i + z ^ (3 * (2 * m)) * ext i
  have hLarge (p ext : Fin 3 → A)
      (h : ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p)
        (fun j => (f (R j))⁻¹ ^ 3) i + f (ext i))
      (i : Fin 3) : f (E p ext i) = t ^ (6 * m) * D (D (f (p i))) := by
    have hs := attached_triangle_scaled_accelerations g D (hz.symm ▸ ht) (2 * m) n hMax u p ext h i
    change f (E p ext i) = g z ^ (3 * (2 * m)) * D (D (f (p i))) at hs
    rw [hz, show 3 * (2 * m) = 6 * m by omega] at hs
    exact hs
  let small (i : Fin 3) := z ^ (2 * m - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  let H := small 0 - small 1 - 2 * small 2 + z ^ (2 * m) * (extY 1 - extY 0)
  have hOpposite : f H = t ^ (2 * m) * D (D (f (y 1 - y 0))) := by
    simpa only [hz] using attached_triangle_opposite_small_acceleration_scaled
      g D (hz.symm ▸ ht) (2 * m) n u v y extY (fun i => hMax i.castSucc) hy₀ hy₁ hy₂ hFY
  have hLead (p : A) (v₀ : Aˣ) (h : p = z ^ (2 * m) * (v₀ : A)) : c (2 * m) p = ρ (v₀ : A) := by
    rw [h]
    simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] using PowerSeries.coeff_X_pow_mul (v₀ : A) (2 * m) 0
  have hSame : ρ (v 1 : A) = ρ (v 0 : A) := by
    have h : c (2 * m) (y 1 - y 0) = 0 := by
      change PowerSeries.coeff K (2 * m) (y 1 - y 0) = 0
      rw [← LaurentSeries.coeff_coe_powerSeries, hy₂]
      exact (laurent_coeffs_of_monomial_mul_powerSeries (2 * (2 * m)) (v 2 : A)).1 _ (by omega)
    rw [map_sub, hLead (y 1) (v 1) hy₁, hLead (y 0) (v 0) hy₀] at h
    exact sub_eq_zero.mp h
  let P : Fin 2 → A := ![x 1 - x 0, y 2]
  let Q : Fin 2 → A := ![(v 2 : A), (vA : A)]
  have hProducts (i : Fin 2) : (u (Fin.natAdd 2 i) : A) ^ 2 = P i * Q i := by
    fin_cases i
    · exact hSq 2
    · exact hAttach
  have hPGap (i : Fin 2) (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : c j (P i) = 0 := by
    have hGap (p ext : Fin 3 → A)
        (h : ∀ i, D (D (f (p i))) = attachedTriangleRelativeForce (f ∘ p)
          (fun j => (f (R j))⁻¹ ^ 3) i + f (ext i)) (i : Fin 3) : c j (p i) = 0 :=
      (monomial_time_regularized_force_coefficients (k := k) (4 * m) (6 * m) j a ha
        (p i) (E p ext i) (hLarge p ext h i)).1 hj (by omega) (by omega)
    fin_cases i
    · change c j (x 1 - x 0) = 0
      rw [map_sub, hGap x extX hFX 1, hGap x extX hFX 0, sub_self]
    · exact hGap y extY hFY 2
  have hShift (p : A) (v₀ : Aˣ) (h : p = z ^ (2 * (2 * m)) * (v₀ : A)) (j : ℕ) :
      c (j + 4 * m) p = c j (v₀ : A) := by
    rw [h, show 2 * (2 * m) = 4 * m by omega]
    exact PowerSeries.coeff_X_pow_mul (v₀ : A) (4 * m) j
  have hQ₀ (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : c j (Q 0) = 0 := by
    change c j (v 2 : A) = 0
    rw [← hShift (y 1 - y 0) (v 2) hy₂ j]
    exact (monomial_time_regularized_force_coefficients (k := k) (4 * m) (2 * m) (j + 4 * m)
      a ha (y 1 - y 0) H hOpposite).1 (by omega) (by omega) (by omega)
  have hQ₁ (j : ℕ) (hj : 0 < j) (hj' : j < m) : c j (Q 1) = 0 := by
    change c j (vA : A) = 0
    rw [← hShift (x 2) vA hx₂ j]
    exact (monomial_time_regularized_force_coefficients (k := k) (4 * m) (3 * m) (j + 4 * m)
      a ha (x 2) G hPlus).1 (by omega) (by omega) (by omega)
  have hQGap (i : Fin 2) (j : ℕ) (hj : 0 < j) (hj' : j < m) : c j (Q i) = 0 := by
    fin_cases i
    · exact hQ₀ j hj hj'.le
    · exact hQ₁ j hj hj'
  have hLeadMinus : -4 * C * ρ (v 0 : A) = -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
    have hF : f (F 0) = t ^ (6 * m) * D (D (f (y 0))) := by
      have h := (hMinus 0).1
      change f (F 0) = t ^ (3 * (2 * m)) * D (D (f (y 0))) at h
      rwa [show 3 * (2 * m) = 6 * m by omega] at h
    have h := (monomial_time_regularized_force_coefficients (k := k) (4 * m) (6 * m) (2 * m)
      a ha (y 0) (F 0) hF).2 (by omega)
    rw [hLead (y 0) (v 0) hy₀, (hMinus 0).2] at h
    dsimp only [C]
    push_cast at h
    linear_combination h
  have hLeadPlus : 5 * C * c m (Q 1) =
      -(ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3) := by
    have h := (monomial_time_regularized_force_coefficients (k := k) (4 * m) (3 * m) (m + 4 * m)
      a ha (x 2) G hPlus).2 (by omega)
    rw [hShift (x 2) vA hx₂ m, hPlusResidue] at h
    change 5 * C * c m (vA : A) = _
    dsimp only [C]
    push_cast at h
    linear_combination h
  have hB₀ : ρ (u 0 : A) ^ 2 = ρ (x 0) * ρ (v 0 : A) := by
    simpa only [map_pow, map_mul] using congrArg ρ (hSq 0)
  have hB₁ : ρ (u 1 : A) ^ 2 = ρ (x 1) * ρ (v 0 : A) := by
    have h : ρ (u 1 : A) ^ 2 = ρ (x 1) * ρ (v 1 : A) := by
      simpa only [map_pow, map_mul] using congrArg ρ (hSq 1)
    rwa [hSame] at h
  have hPot : c m (↑(u 2)⁻¹ : A) + c m (↑(u 3)⁻¹ : A) +
      ((ρ (u 0 : A))⁻¹ + (ρ (u 1 : A))⁻¹) = 0 := by
    have hOrder (i : Fin 4) : n i = 2 * m ∨ n i = m := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h := finite_transverse_mixed_order_potential_coeff m hm n u hOrder hPotential
    rw [Fin.sum_univ_four] at h
    have hN₀ : n 0 ≠ 2 * m := by change m ≠ 2 * m; omega
    have hN₁ : n 1 ≠ 2 * m := hN₀
    rw [if_neg hN₀, if_neg hN₁, if_pos (show n 2 = 2 * m from rfl), if_pos (show n 3 = 2 * m from rfl)] at h
    linear_combination h
  exact finite_transverse_attached_opposite_correction_false m hm C hC u P Q
    (ρ (x 0)) (ρ (x 1)) (ρ (v 0 : A)) hDistinct hProducts
    (fun i j hj hj' => hPGap i j hj hj'.le) hQGap (fun i => hPGap i m hm le_rfl)
    (hQ₀ m hm le_rfl) hB₀ hB₁ hLeadMinus hLeadPlus hPot

end

end SaariVerification
