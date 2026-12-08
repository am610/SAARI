import SaariVerification.FiniteTransverseTriangleForceCoefficients
import SaariVerification.FiniteTransverseTriangleFirstCorrection
import SaariVerification.FiniteCubicTrianglePotential
import SaariVerification.LaurentPowerSeriesLeading

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

/-- Internal Newtonian force on the cyclic edge differences of a triangle. -/
def triangleCyclicWeightedForce {A : Type*} [CommRing A] (w p : Fin 3 → A) (i : Fin 3) : A :=
  -(w i * p i + w i * p i) + w (i + 1) * p (i + 1) + w (i + 2) * p (i + 2)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 7300000 in
/-- The exact transverse relative Newton equations force the first
resonant correction to agree on all three edges of a nontrue triangle.
In the cubic-root profile the constant inner potential cancels. -/
theorem transverse_triangle_reciprocal_profiles_of_exact_relative_equations {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (hn : 0 < n) (a : K) (ha : a ≠ 0)
    (u : Fin 3 → K⟦X⟧ˣ) (x y eX eY : Fin 3 → K⟦X⟧)
    (hCenterX : (∑ i, x i) = 0) (hCenterY : (∑ i, y i) = 0)
    (hSq : ∀ i, (u i : K⟦X⟧) ^ 2 = x i * y i) :
    let f := HahnSeries.ofPowerSeries ℤ K
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(2 * (n : ℤ))) * HahnSeries.C a) (0 : Derivation k K K)
    let w (i : Fin 3) := (↑(u i)⁻¹ : K⟦X⟧) ^ 3
    let z (i : Fin 3) := (constantCoeff K (u i : K⟦X⟧))⁻¹
    (∑ i, z i) = 0 →
    (∀ i, D (D (f (x i))) = t ^ (-3 * (n : ℤ)) * f (triangleCyclicWeightedForce w x i) + f (eX i)) →
    (∀ i, D (D (t ^ (2 * (n : ℤ)) * f (y i))) =
      t ^ (-(n : ℤ)) * f (triangleCyclicWeightedForce w y i) + f (eY i)) →
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    (q = 0 ∨ q ^ 3 + 8 * s ^ 2 = 0 ∨ q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0) ∧
      (q = 0 → (∑ i, coeff K n (↑(u i)⁻¹ : K⟦X⟧)) = 0) := by
  intro f t D w z hPot hFX hFY q s
  let A := K⟦X⟧
  let ρ := constantCoeff K
  let F (p : Fin 3 → A) (i : Fin 3) :=
    -2 * z i ^ 3 * ρ (p i) + z (i + 1) ^ 3 * ρ (p (i + 1)) + z (i + 2) ^ 3 * ρ (p (i + 2))
  have hWeight (i : Fin 3) : ρ (w i) = z i ^ 3 := by
    change ρ ((↑(u i)⁻¹ : A) ^ 3) = _
    rw [map_pow, map_units_inv]
  have hForce (p : Fin 3 → A) (i : Fin 3) : ρ (triangleCyclicWeightedForce w p i) = F p i := by
    simp only [triangleCyclicWeightedForce, F, map_add, map_neg, map_mul, hWeight]
    ring
  have hExt (p : A) {j : ℤ} (hj : j < 0) : (f p).coeff j = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_le (laurent_order_nonnegative_of_powerSeries p))
  have hLead (l : ℤ) (hl : l < 0) (b c : A) :
      (∀ j < l, (t ^ l * f b + f c).coeff j = 0) ∧ (t ^ l * f b + f c).coeff l = ρ b := by
    have h := laurent_zpow_mul_powerSeries_coeff l b
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [HahnSeries.coeff_add, h.1 j hj, hExt c (hj.trans hl), zero_add]
    · rw [HahnSeries.coeff_add, h.2, hExt c hl, add_zero]
  have hFirst (i : Fin 3) := by
    have hA := hLead (-3 * (n : ℤ)) (by omega) (triangleCyclicWeightedForce w x i) (eX i)
    have hB := hLead (-(n : ℤ)) (by omega) (triangleCyclicWeightedForce w y i) (eY i)
    rw [← hFX i, hForce x i] at hA
    rw [← hFY i, hForce y i] at hB
    exact finite_transverse_triangle_first_correction (k := k) (n : ℤ) (by omega) a ha
      (f (x i)) (f (y i)) (F x i) (F y i) hA.1 hB.1 hA.2 hB.2
  have hGap (i : Fin 3) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
      coeff K j (x i) = 0 ∧ coeff K j (y i) = 0 := by
    obtain ⟨h₁, h₂⟩ := (hFirst i).1 (j : ℤ) (by omega) (by omega)
    change ((x i : K⸨X⸩)).coeff (j : ℤ) = 0 at h₁
    change ((y i : K⸨X⸩)).coeff (j : ℤ) = 0 at h₂
    rw [LaurentSeries.coeff_coe_powerSeries] at h₁ h₂
    exact ⟨h₁, h₂⟩
  let C := a ^ 2 * (n : K) ^ 2
  have hX (i : Fin 3) : C * coeff K n (x i) = -F x i := by
    have h := (hFirst i).2.1
    change a ^ 2 * (((n : ℤ) : K)) ^ 2 * (x i : K⸨X⸩).coeff (n : ℤ) = _ at h
    rw [LaurentSeries.coeff_coe_powerSeries, Int.cast_natCast] at h
    exact h
  have hY (i : Fin 3) : 3 * C * coeff K n (y i) = F y i := by
    have h := (hFirst i).2.2
    change 3 * a ^ 2 * (((n : ℤ) : K)) ^ 2 * (y i : K⸨X⸩).coeff (n : ℤ) = _ at h
    rw [LaurentSeries.coeff_coe_powerSeries, Int.cast_natCast] at h
    simpa only [C, mul_assoc] using h
  have hShift (p : A) : (t ^ (-3 * (n : ℤ)) * f p).coeff (-2 * (n : ℤ)) = coeff K n p := by
    change (t ^ (-3 * (n : ℤ)) * (p : K⸨X⸩)).coeff (-2 * (n : ℤ)) = _
    rw [← RatFunc.single_zpow (-3 * (n : ℤ)),
      show -2 * (n : ℤ) = (n : ℤ) + -3 * (n : ℤ) by omega,
      HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries]
  let b (i : Fin 3) := coeff K n (w i * x i)
  have hRes (i : Fin 3) : -(b i + b i) + b (i + 1) + b (i + 2) = 0 := by
    have h := monomial_time_laurent_acceleration_coeff (k := k) (2 * (n : ℤ)) a (f (x i)) (2 * (n : ℤ))
    change (D (D (f (x i)))).coeff ((2 * (n : ℤ)) - 2 * (2 * (n : ℤ))) = _ at h
    rw [show (2 * (n : ℤ)) - 2 * (2 * (n : ℤ)) = -2 * (n : ℤ) by omega,
      sub_self, mul_zero, zero_mul, hFX i, HahnSeries.coeff_add, hShift,
      hExt (eX i) (j := -2 * (n : ℤ)) (by omega), add_zero] at h
    simpa only [triangleCyclicWeightedForce, map_add, map_neg, b] using h
  have hEqual (i : Fin 3) : b i = b 0 := by
    have h₀ := hRes 0
    have h₁ := hRes 1
    have h₂ := hRes 2
    change -(b 0 + b 0) + b 1 + b 2 = 0 at h₀
    change -(b 1 + b 1) + b 2 + b 0 = 0 at h₁
    change -(b 2 + b 2) + b 0 + b 1 = 0 at h₂
    fin_cases i
    · rfl
    · change b 1 = b 0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show 3 * (b 1 - b 0) = 0 by linear_combination h₀ - h₁)).resolve_left (by norm_num))
    · change b 2 = b 0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show 3 * (b 2 - b 0) = 0 by linear_combination h₀ - h₂)).resolve_left (by norm_num))
  refine ⟨transverse_triangle_reciprocal_profiles_of_powerSeries_coefficients n hn C u x y
    hCenterX hCenterY hSq (fun i j hj hj' => (hGap i j hj hj').1)
    (fun i j hj hj' => (hGap i j hj hj').2) hPot hX hY hEqual, ?_⟩
  intro hq
  have hCube (i : Fin 3) : z i ^ 3 = s := cubic_triangle_reciprocal_cubes_eq z hPot hq i
  have hScalar (p : Fin 3 → A) (hp : (∑ i, p i) = 0) (i : Fin 3) : F p i = -3 * s * ρ (p i) := by
    have hSum : (∑ j, ρ (p j)) = 0 := by simpa only [map_sum, map_zero] using congrArg ρ hp
    have hShifted : (∑ j, ρ (p (i + j))) = 0 := (Equiv.sum_comp (Equiv.addLeft i) (fun j => ρ (p j))).trans hSum
    rw [Fin.sum_univ_three, add_zero] at hShifted
    dsimp only [F]
    rw [hCube i, hCube (i + 1), hCube (i + 2)]
    linear_combination s * hShifted
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))
  refine cubic_triangle_inner_potential_constant_coeff_zero n hn C s hC u x y hSq
    (fun i j hj hj' => (hGap i j hj hj').1) (fun i j hj hj' => (hGap i j hj hj').2) hPot ?_ ?_
  · intro i
    rw [hX i, hScalar x hCenterX i]
    ring
  · intro i
    exact (hY i).trans (hScalar y hCenterY i)

end

end SaariVerification
