import SaariVerification.FiniteTransverseAttachedCriticalCorrection
import SaariVerification.FiniteTransverseAttachedIncidentScaledForce
import SaariVerification.FiniteTransverseAttachedPlusScaledForce
import SaariVerification.FiniteTransverseMixedPotential
import SaariVerification.MonomialTimeRegularizedForce

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4200 in
set_option maxHeartbeats 13800000 in
/-- Exact Laurent dynamics and regular potential exclude a uniform
triangle with the critical weaker attachment order. -/
theorem finite_transverse_attached_uniform_newtonian_false {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (u : Fin 4 → K⟦X⟧ˣ) (v : Fin 3 → K⟦X⟧ˣ) (vA : K⟦X⟧ˣ)
    (x y extX extY : Fin 3 → K⟦X⟧) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let z := (PowerSeries.X : A)
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : L := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-((4 * m : ℕ) : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let n : Fin 4 → ℕ := ![2 * m, 2 * m, 2 * m, m]
    let R (i : Fin 4) := z ^ n i * (u i : A)
    let X : Fin 3 → A := ![x 0, x 1, x 1 - x 0]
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
  intro A L z f t D n R X hy₀ hy₁ hy₂ hx₂ hSq hAttach hPotential hFX hFY
  let ρ := PowerSeries.constantCoeff K
  let c := PowerSeries.coeff K
  let C := a ^ 2 * (m : K) ^ 2
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))
  have hMax (i : Fin 4) : n i ≤ 2 * m := by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact show m ≤ 2 * m by omega
  have hLt (i : Fin 3) : n i.castSucc < 3 * n 3 := by
    fin_cases i <;> change 2 * m < 3 * m <;> omega
  obtain ⟨F, hMinus⟩ := finite_transverse_attached_incident_minus_scaled_force
    D n hLt u v y extY hy₀ hy₁ hy₂ hFY
  obtain ⟨G, hPlus, hPlusResidue⟩ := finite_transverse_attached_plus_scaled_force
    D (2 * m) (by omega) n rfl rfl (by change m < 3 * (2 * m); omega) u vA x extX hx₂ hFX
  let g : A →ₐ[k] L := { toRingHom := f, commutes' := fun _ => rfl }
  have hz : g z = t := PowerSeries.coe_X
  have ht : t ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  let w := attachedTriangleScaledWeight z (2 * m) n u
  let E (i : Fin 3) := attachedTriangleRelativeForce x w i + z ^ (3 * (2 * m)) * extX i
  have hLarge (i : Fin 3) : f (E i) = t ^ (6 * m) * D (D (f (x i))) := by
    have h := attached_triangle_scaled_accelerations g D (hz.symm ▸ ht) (2 * m) n hMax u x extX hFX i
    change f (E i) = g z ^ (3 * (2 * m)) * D (D (f (x i))) at h
    rw [hz, show 3 * (2 * m) = 6 * m by omega] at h
    exact h
  let small (i : Fin 3) := z ^ (2 * m - n i.castSucc) * (v i : A) * (↑(u i.castSucc)⁻¹ : A) ^ 3
  let H := small 0 - small 1 - 2 * small 2 + z ^ (2 * m) * (extY 1 - extY 0)
  have hOpposite : f H = t ^ (2 * m) * D (D (f (y 1 - y 0))) := by
    simpa only [hz] using attached_triangle_opposite_small_acceleration_scaled
      g D (hz.symm ▸ ht) (2 * m) n u v y extY (fun i => hMax i.castSucc) hy₀ hy₁ hy₂ hFY
  have hLargeGap (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) (i : Fin 3) : c j (x i) = 0 :=
    (monomial_time_regularized_force_coefficients (k := k) (4 * m) (6 * m) j a ha
      (x i) (E i) (hLarge i)).1 hj (by omega) (by omega)
  have hXGap (i : Fin 3) (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : c j (X i) = 0 := by
    fin_cases i
    · exact hLargeGap j hj hj' 0
    · exact hLargeGap j hj hj' 1
    · change c j (x 1 - x 0) = 0
      rw [map_sub, hLargeGap j hj hj' 1, hLargeGap j hj hj' 0, sub_self]
  have hOne (p : A) (v₀ : Aˣ) (h : p = z ^ (2 * (2 * m)) * (v₀ : A)) (j : ℕ) :
      c (j + 4 * m) p = c j (v₀ : A) := by
    rw [h, show 2 * (2 * m) = 4 * m by omega]
    exact PowerSeries.coeff_X_pow_mul (v₀ : A) (4 * m) j
  let Y (i : Fin 3) : A := v i
  have hY₀ (j : ℕ) (hj : 0 < j) (hj' : j < m) : c j (Y 0) = 0 := by
    change c j (v 0 : A) = 0
    rw [← hOne (y 0) (v 0) hy₀ j]
    exact (monomial_time_regularized_force_coefficients (k := k) (4 * m) (3 * m) (j + 4 * m)
      a ha (y 0) (F 0) (hMinus 0).1).1 (by omega) (by omega) (by omega)
  have hY₁ (j : ℕ) (hj : 0 < j) (hj' : j < m) : c j (Y 1) = 0 := by
    change c j (v 1 : A) = 0
    rw [← hOne (y 1) (v 1) hy₁ j]
    exact (monomial_time_regularized_force_coefficients (k := k) (4 * m) (3 * m) (j + 4 * m)
      a ha (y 1) (F 1) (hMinus 1).1).1 (by omega) (by omega) (by omega)
  have hY₂ (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : c j (Y 2) = 0 := by
    change c j (v 2 : A) = 0
    rw [← hOne (y 1 - y 0) (v 2) hy₂ j]
    exact (monomial_time_regularized_force_coefficients (k := k) (4 * m) (2 * m) (j + 4 * m)
      a ha (y 1 - y 0) H hOpposite).1 (by omega) (by omega) (by omega)
  have hYGap (i : Fin 3) (j : ℕ) (hj : 0 < j) (hj' : j < m) : c j (Y i) = 0 := by
    fin_cases i
    · exact hY₀ j hj hj'
    · exact hY₁ j hj hj'
    · exact hY₂ j hj hj'.le
  have hLeadMinus (i : Fin 2) :
      5 * C * c m (Y i.castSucc) = -ρ (y 2) * (ρ (u 3 : A))⁻¹ ^ 3 := by
    have hy (i : Fin 2) : y i.castSucc = z ^ (2 * (2 * m)) * (v i.castSucc : A) := by
      fin_cases i
      · exact hy₀
      · exact hy₁
    have h := (monomial_time_regularized_force_coefficients (k := k) (4 * m) (3 * m) (m + 4 * m)
      a ha (y i.castSucc) (F i) (hMinus i).1).2 (by omega)
    rw [hOne (y i.castSucc) (v i.castSucc) (hy i) m, (hMinus i).2] at h
    dsimp only [C, Y]
    push_cast at h
    linear_combination h
  have hLeadPlus : -4 * C * ρ (vA : A) =
      -(ρ (x 0) * (ρ (u 0 : A))⁻¹ ^ 3 + ρ (x 1) * (ρ (u 1 : A))⁻¹ ^ 3) := by
    have hScale : f G = t ^ (6 * m) * D (D (f (x 2))) := by
      simpa only [← Nat.mul_assoc, show 3 * 2 = 6 from rfl] using hPlus
    have h := (monomial_time_regularized_force_coefficients (k := k) (4 * m) (6 * m) (2 * m)
      a ha (x 2) G hScale).2 (by omega)
    have hCoeff : c (2 * m) (x 2) = ρ (vA : A) := by
      rw [hx₂]
      simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
        PowerSeries.coeff_X_pow_mul (vA : A) (2 * m) 0
    rw [hCoeff, hPlusResidue] at h
    dsimp only [C]
    push_cast at h
    linear_combination h
  have hPot : (∑ i : Fin 3, c m (↑(u i.castSucc)⁻¹ : A)) + (ρ (u 3 : A))⁻¹ = 0 := by
    have hOrder (i : Fin 4) : n i = 2 * m ∨ n i = m := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h := finite_transverse_mixed_order_potential_coeff m hm n u hOrder hPotential
    rw [Fin.sum_univ_four] at h
    have hN₃ : n 3 ≠ 2 * m := by change m ≠ 2 * m; omega
    rw [if_pos (show n 0 = 2 * m from rfl), if_pos (show n 1 = 2 * m from rfl),
      if_pos (show n 2 = 2 * m from rfl), if_neg hN₃] at h
    exact (by simpa only [Fin.sum_univ_three] using h)
  exact finite_transverse_attached_uniform_correction_false m hm C hC u X Y (ρ (y 2)) (ρ (vA : A))
    hSq (fun i j hj hj' => hXGap i j hj hj'.le) hYGap (fun i => hXGap i m hm le_rfl)
    (hY₂ m hm le_rfl) (by simpa only [map_pow, map_mul] using congrArg ρ hAttach)
    hLeadPlus (hLeadMinus 0) (hLeadMinus 1) hPot

end

end SaariVerification
