import SaariVerification.FiniteTransverseNontrueTriangleOrder
import SaariVerification.FiniteTrueTriangleOrders
import SaariVerification.FiniteTriangleHorizontal
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries BigOperators

set_option maxHeartbeats 3400000 in
/-- The exact divided Newton equations for a centered nontrue triangle
give the half-power vanishing order on a finite transverse chart. -/
theorem finite_transverse_nontrue_triangle_time_order_of_scaled_forces {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N n : ℕ) (hn : 0 < n) (c : K⟦X⟧ˣ) (u : Fin 3 → K⟦X⟧ˣ)
    (x y eX eY : Fin 3 → K⟦X⟧) (hCenter : (∑ i, x i) = 0)
    (hSquare : ∀ i, (u i : K⟦X⟧) ^ 2 = triangleEdgeProduct x y i) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let z : K⟦X⟧ := PowerSeries.X
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * f (c : K⟦X⟧)) (0 : Derivation k K K)
    (∑ i, (f (z ^ n * (u i : K⟦X⟧)))⁻¹) ∈ f.range →
    (∀ i, D (D (f (x i))) = (t ^ (3 * n))⁻¹ * f (triangleLiftedForce u x i) + f (eX i)) →
    (∀ i, D (D (f (z ^ (2 * n) * y i))) = (t ^ n)⁻¹ * f (triangleLiftedForce u y i) + f (eY i)) →
    2 * n = N := by
  intro f z t D hPotential hForceX hForceY
  let A := K⟦X⟧
  let F := K⸨X⸩
  let ρ := PowerSeries.constantCoeff K
  let β (i : Fin 3) := ρ (u i : A)
  let X (i : Fin 3) := ρ (x i)
  let Y (i : Fin 3) := ρ (y i)
  have hβ (i : Fin 3) : β i ≠ 0 := ((u i).map ρ.toMonoidHom).ne_zero
  have hS (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X Y i := by
    simpa only [map_pow, map_triangle_edge_product] using congrArg ρ (hSquare i)
  obtain ⟨U, hU⟩ := scaled_reciprocal_sum_of_regular f (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    (show z ≠ 0 from PowerSeries.X_ne_zero) (fun _ : Fin 3 => n) u n (fun _ => le_rfl) hPotential
  have hU' : (∑ i, (↑(u i)⁻¹ : A)) = z ^ n * U := by
    simpa only [Nat.sub_self, pow_zero, one_mul] using hU
  have hPot : (∑ i, (β i)⁻¹) = 0 := by
    have he := congrArg ρ hU'
    simpa only [map_sum, map_units_inv, map_mul, map_pow,
      show ρ z = 0 from PowerSeries.constantCoeff_X, zero_pow hn.ne', zero_mul] using he
  have hCenter' : (∑ i, X i) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hCenter
  have hWeight (a : Fin 3 → A) (i : Fin 3) :
      ρ (triangleLiftedForce u a i) = triangleNewtonForce β (ρ ∘ a) i := by
    rw [triangleLiftedForce, map_triangle_weighted_force]
    have h (j : Fin 3) : ρ ((↑(u j)⁻¹ : A) ^ 3) = (β j)⁻¹ ^ 3 := by rw [map_pow, map_units_inv]
    have h' : (ρ ∘ fun j => (↑(u j)⁻¹ : A) ^ 3) = fun j => (β j)⁻¹ ^ 3 := funext h
    rw [h']
    fin_cases i <;> simp [triangleWeightedForce, triangleNewtonForce, div_eq_mul_inv, inv_pow]
  have hLead (a : A) : (f a).coeff 0 = ρ a := by
    change (a : F).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hSmall (i : Fin 3) :
      (∀ j < 2 * (n : ℤ), (f (z ^ (2 * n) * y i)).coeff j = 0) ∧
        (f (z ^ (2 * n) * y i)).coeff (2 * (n : ℤ)) = Y i := by
    have he : f (z ^ (2 * n) * y i) = t ^ (2 * (n : ℤ)) * f (y i) := by
      have hzMap : f z = t := PowerSeries.coe_X
      rw [show 2 * (n : ℤ) = (↑(2 * n) : ℤ) by push_cast; ring, zpow_natCast, map_mul, map_pow, hzMap]
    rw [he]
    exact laurent_zpow_mul_powerSeries_coeff (2 * (n : ℤ)) (y i)
  have hExterior (a : A) {j : ℤ} (hj : j < 0) : (f a).coeff j = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries a))
  have hLeadingForce (m : ℕ) (hm : 0 < m) (a b : A) :
      (∀ j < -(m : ℤ), ((t ^ m)⁻¹ * f a + f b).coeff j = 0) ∧
        ((t ^ m)⁻¹ * f a + f b).coeff (-(m : ℤ)) = ρ a := by
    have h := laurent_zpow_mul_powerSeries_coeff (-(m : ℤ)) a
    have hEq : (t ^ m)⁻¹ = t ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [HahnSeries.coeff_add, hEq, h.1 j hj, hExterior b (by omega), zero_add]
    · rw [HahnSeries.coeff_add, hEq, h.2, hExterior b (by omega), add_zero]
  have hXForce (i : Fin 3) : (D (D (f (x i)))).coeff (-3 * (n : ℤ)) = triangleNewtonForce β X i := by
    rw [hForceX i]
    have hM := (hLeadingForce (3 * n) (by omega) (triangleLiftedForce u x i) (eX i)).2
    rw [hWeight x i] at hM
    simpa only [Nat.cast_mul, Nat.cast_ofNat, neg_mul] using hM
  have hYBelow (i : Fin 3) (j : ℤ) (hj : j < -(n : ℤ)) : (D (D (f (z ^ (2 * n) * y i)))).coeff j = 0 := by
    rw [hForceY i]
    exact (hLeadingForce n hn (triangleLiftedForce u y i) (eY i)).1 j hj
  have hYForce (i : Fin 3) : (D (D (f (z ^ (2 * n) * y i)))).coeff (-(n : ℤ)) = triangleNewtonForce β Y i := by
    rw [hForceY i, (hLeadingForce n hn (triangleLiftedForce u y i) (eY i)).2, hWeight]
    rfl
  have hXeq : (fun i : Fin 3 => (f (x i)).coeff 0) = X := funext fun i => hLead (x i)
  have hYeq : (fun i : Fin 3 => (f (z ^ (2 * n) * y i)).coeff (2 * (n : ℤ))) = Y := funext fun i => (hSmall i).2
  have hTime := laurent_zpow_mul_powerSeries_coeff (-(N : ℤ)) (c : A)
  have h := finite_transverse_nontrue_triangle_time_order (k := k) (N : ℤ) (n : ℤ)
    (by exact_mod_cast hn) (t ^ (-(N : ℤ)) * f (c : A)) hTime.1
    (hTime.2.symm ▸ (c.map ρ.toMonoidHom).ne_zero) x (fun i => f (z ^ (2 * n) * y i)) β hβ
  rw [hXeq, hYeq] at h
  exact_mod_cast h hCenter' hS hPot (fun i => (hSmall i).1) hXForce hYBelow hYForce

end

end SaariVerification
