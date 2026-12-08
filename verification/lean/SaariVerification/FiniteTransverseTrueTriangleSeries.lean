import SaariVerification.FiniteTransverseTrueTriangleForces
import SaariVerification.LaurentPowerSeriesLeading
import SaariVerification.TransverseLaurentBalance

namespace SaariVerification

noncomputable section

open scoped LaurentSeries PowerSeries

set_option maxHeartbeats 3300000 in
/-- Factored signed lengths and the power-series relative Newton
equations exclude the ordered true-edge triangle at finite transverse time. -/
theorem finite_transverse_true_triangle_powerSeries_false_of_orders {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s t : ℕ) (hN : 0 < N) (ht : 0 < t) (hst : t < s) (c H : K⟦X⟧ˣ)
    (r₀ r₁ r₂ x y z eX eY eZ : K⟦X⟧) (u₀ u₁ u₂ a b : K⟦X⟧ˣ)
    (hr₀ : r₀ = (PowerSeries.X : K⟦X⟧) ^ s * (u₀ : K⟦X⟧))
    (hr₁ : r₁ = (PowerSeries.X : K⟦X⟧) ^ s * (u₁ : K⟦X⟧))
    (hr₂ : r₂ = (PowerSeries.X : K⟦X⟧) ^ t * (u₂ : K⟦X⟧))
    (hx : x = (PowerSeries.X : K⟦X⟧) ^ (2 * (s - t)) * (a : K⟦X⟧))
    (hy : y = (PowerSeries.X : K⟦X⟧) ^ (2 * t) * (b : K⟦X⟧))
    (hOpp : PowerSeries.constantCoeff K (u₁ : K⟦X⟧) = -PowerSeries.constantCoeff K (u₀ : K⟦X⟧))
    (hSquareX : x * y = r₀ ^ 2) (hSquareZ : (H : K⟦X⟧) * z = r₁ ^ 2) :
    let t₀ : K⸨X⸩ := HahnSeries.single 1 1
    let c₀ := t₀ ^ (-(N : ℤ)) * (↑(c : K⟦X⟧) : K⸨X⸩)
    let D := scaledLaurentEuler c₀ (0 : Derivation k K K)
    let X : K⸨X⸩ := x
    let W : K⸨X⸩ := (H : K⟦X⟧)
    let Y : K⸨X⸩ := y
    let Z : K⸨X⸩ := z
    let k₀ := (↑r₀ : K⸨X⸩)⁻¹ ^ 3
    let k₁ := (↑r₁ : K⸨X⸩)⁻¹ ^ 3
    let k₂ := (↑r₂ : K⸨X⸩)⁻¹ ^ 3
    D (D X) = -(X * k₀ + X * k₀) - W * k₁ + (W - X) * k₂ + eX →
    D (D Y) = -(Y * k₀ + Y * k₀) - Z * k₁ + (Z - Y) * k₂ + eY →
    D (D Z) = -(Z * k₁ + Z * k₁) - Y * k₀ + (Y - Z) * k₂ + eZ → False := by
  intro t₀ c₀ D X W Y Z k₀ k₁ k₂ hFX hFY hFZ
  let ρ := PowerSeries.constantCoeff K
  let d := H⁻¹ * u₁ ^ 2
  have hHd : (H : K⟦X⟧) * (d : K⟦X⟧) = (u₁ : K⟦X⟧) ^ 2 := by
    have he : H * d = u₁ ^ 2 := by simp only [d, ← mul_assoc, mul_inv_cancel, one_mul]
    exact congrArg Units.val he
  have hz : z = PowerSeries.X ^ (2 * s) * (d : K⟦X⟧) := by
    apply mul_left_cancel₀ H.ne_zero
    rw [hSquareZ, mul_left_comm (H : K⟦X⟧), hHd, hr₁, mul_pow, ← pow_mul, Nat.mul_comm s 2]
  have hC (u : K⟦X⟧ˣ) : ρ (u : K⟦X⟧) ≠ 0 := (u.map ρ.toMonoidHom).ne_zero
  have hCut (m : ℕ) (g : K⟦X⟧) :
      let f : K⸨X⸩ := (PowerSeries.X : K⟦X⟧) ^ m * g
      (∀ j < (m : ℤ), f.coeff j = 0) ∧ f.coeff (m : ℤ) = ρ g := by
    simpa only [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, zpow_natCast] using
      laurent_zpow_mul_powerSeries_coeff (m : ℤ) g
  have hReg (g : K⟦X⟧) (j : ℤ) (hj : j < 0) : (g : K⸨X⸩).coeff j = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries g))
  have hUnit₀ : W.coeff 0 = ρ (H : K⟦X⟧) := by
    change (↑(H : K⟦X⟧) : K⸨X⸩).coeff (0 : ℕ) = _
    rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hXY : (↑(2 * (s - t)) : ℤ) = 2 * ((s : ℤ) - (t : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hst.le, Nat.cast_ofNat]
  have hP : (∀ j < 2 * ((s : ℤ) - (t : ℤ)), X.coeff j = 0) ∧
      X.coeff (2 * ((s : ℤ) - (t : ℤ))) = ρ (a : K⟦X⟧) := by
    simpa only [X, hx, hXY, map_mul (HahnSeries.ofPowerSeries ℤ K),
      map_pow (HahnSeries.ofPowerSeries ℤ K)] using hCut (2 * (s - t)) (a : K⟦X⟧)
  have hQ : (∀ j < 2 * (t : ℤ), Y.coeff j = 0) ∧
      Y.coeff (2 * (t : ℤ)) = ρ (b : K⟦X⟧) := by
    simpa only [Y, hy, Nat.cast_mul, Nat.cast_ofNat, map_mul (HahnSeries.ofPowerSeries ℤ K),
      map_pow (HahnSeries.ofPowerSeries ℤ K)] using hCut (2 * t) (b : K⟦X⟧)
  have hR : (∀ j < 2 * (s : ℤ), Z.coeff j = 0) ∧
      Z.coeff (2 * (s : ℤ)) = ρ (d : K⟦X⟧) := by
    simpa only [Z, hz, Nat.cast_mul, Nat.cast_ofNat, map_mul (HahnSeries.ofPowerSeries ℤ K),
      map_pow (HahnSeries.ofPowerSeries ℤ K)] using hCut (2 * s) (d : K⟦X⟧)
  have hLeadSquare : ρ (a : K⟦X⟧) * ρ (b : K⟦X⟧) = ρ (H : K⟦X⟧) * ρ (d : K⟦X⟧) := by
    let P := (PowerSeries.X : K⟦X⟧) ^ (2 * s)
    have hFactor : P * ((a : K⟦X⟧) * (b : K⟦X⟧)) = P * (u₀ : K⟦X⟧) ^ 2 := by
      have hE : 2 * (s - t) + 2 * t = 2 * s := by omega
      calc
        _ = x * y := by
          change PowerSeries.X ^ (2 * s) * ((a : K⟦X⟧) * (b : K⟦X⟧)) = _
          rw [hx, hy, ← hE, pow_add]
          ring
        _ = _ := by rw [hSquareX, hr₀, mul_pow, ← pow_mul, Nat.mul_comm s 2] <;> rfl
    have hInner := mul_left_cancel₀ (pow_ne_zero (2 * s) PowerSeries.X_ne_zero) hFactor
    calc
      _ = ρ (u₀ : K⟦X⟧) ^ 2 := by rw [← map_mul ρ, hInner, map_pow]
      _ = _ := by rw [← map_mul ρ, hHd, map_pow, hOpp, neg_sq]
  have hSq : X.coeff (2 * ((s : ℤ) - (t : ℤ))) * Y.coeff (2 * (t : ℤ)) =
      W.coeff 0 * Z.coeff (2 * (s : ℤ)) := by rw [hP.2, hQ.2, hR.2, hUnit₀, hLeadSquare]
  obtain ⟨hC₀, hCLead⟩ := laurent_zpow_mul_powerSeries_coeff (-(N : ℤ)) (c : K⟦X⟧)
  have hK₀ := laurent_inverse_cube_of_powerSeries_monomial_unit s u₀
  have hK₁ := laurent_inverse_cube_of_powerSeries_monomial_unit s u₁
  have hK₂ := laurent_inverse_cube_of_powerSeries_monomial_unit t u₂
  rw [← hr₀] at hK₀
  rw [← hr₁] at hK₁
  rw [← hr₂] at hK₂
  have hKNe : k₀.coeff (-3 * (s : ℤ)) ≠ 0 := by rw [hK₀.2]; exact pow_ne_zero _ (inv_ne_zero (hC u₀))
  have hKS : k₁.coeff (-3 * (s : ℤ)) = -k₀.coeff (-3 * (s : ℤ)) := by
    rw [hK₀.2, hK₁.2, hOpp, inv_neg]
    ring
  exact finite_transverse_true_triangle_relative_false (k := k) (N : ℤ) (s : ℤ) (t : ℤ)
    (by exact_mod_cast hN) (by exact_mod_cast ht) (by exact_mod_cast hst)
    c₀ X W Y Z k₀ k₁ k₂ eX eY eZ hC₀ (hCLead.symm ▸ hC c) hK₀.1 hK₁.1 hK₂.1 hKNe hKS
    (hReg eX) (hReg eY) (hReg eZ) (hReg (H : K⟦X⟧)) (hUnit₀.symm ▸ hC H)
    hP.1 (hP.2.symm ▸ hC a) hQ.1 (hQ.2.symm ▸ hC b) hR.1 (hR.2.symm ▸ hC d) hSq hFX hFY hFZ

end

end SaariVerification
