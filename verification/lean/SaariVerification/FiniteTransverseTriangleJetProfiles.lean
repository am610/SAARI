import SaariVerification.FiniteTransverseTriangleJetEquations
import SaariVerification.FiniteTransverseTriangleNewtonianPotential
import SaariVerification.FiniteTransverseTriangleProfileColumns
import SaariVerification.FiniteTransverseTriangleBodyResonance

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries BigOperators

set_option maxRecDepth 4300 in
set_option maxHeartbeats 15600000 in
/-- The force resonance of the exact centered equations fixes the
relative leading circular columns in both noncubic profiles. -/
theorem CenteredTriangle.jet_profiles {k K : Type*}
    [Field k] [Field K] [CharZero K] [Algebra k K] (a : K) (ha : a ≠ 0) (I J U : k) :
    let A := K⟦X⟧
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let z := (PowerSeries.X : A)
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (P : CenteredTriangle S), P.n = 1 →
      let ζ (i : Fin 3) := (ρ (P.u i : A))⁻¹
      let x := ρ ∘ triangleCircularDifferences P.x
      let y := ρ ∘ triangleCircularDifferences P.y
      let w (i : Fin 3) := ζ i ^ 3
      let W (i : Fin 3) := w i * (w (i + 1) - w (i + 2))
      let q := ζ 0 * ζ 1 + ζ 1 * ζ 2 + ζ 2 * ζ 0
      let s := ζ 0 * ζ 1 * ζ 2
      (∑ i, ζ i) = 0 ∧ (q = 0 ∨
        (q ^ 3 + 8 * s ^ 2 = 0 ∧ ∃ μ, ∀ i, y i = μ * x i) ∨
        (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 ∧
          (∀ i, W i ≠ 0) ∧ ∀ i, y i / y 0 = W i / W 0)) := by
  intro A L t z ρ D S P hn ζ x y w W q s
  let f : A →+* L := HahnSeries.ofPowerSeries ℤ K
  let cPlus (i : Fin 3) := 4 * P.wPlus - P.x i
  let cMinus (i : Fin 3) := 4 * P.wMinus - z ^ 2 * P.y i
  let dX := triangleCircularDifferences P.x
  let dY := triangleCircularDifferences P.y
  let V (i : Fin 3) := (↑(P.u i)⁻¹ : A) ^ 3
  let β (i : Fin 3) := ρ (P.u i : A)
  let F (p : Fin 3 → A) := triangleNewtonForce β (ρ ∘ p)
  let force (p : Fin 3 → K) (i : Fin 3) := -2 * w i * p i +
    w (i + 1) * p (i + 1) + w (i + 2) * p (i + 2)
  have hFX (i : Fin 3) : D (D (f (P.x i))) = (t ^ (3 * 1 : ℕ))⁻¹ * f (triangleLiftedForce P.u P.x i) +
      f (triangleCenteredExteriorForce (k := k) P.e cPlus i) := by
    have h := P.force_x i
    rw [hn] at h
    exact h
  have hFY (i : Fin 3) : D (D (f (z ^ (2 * 1 : ℕ) * P.y i))) = (t ^ (1 : ℕ))⁻¹ * f (triangleLiftedForce P.u P.y i) +
      f (triangleCenteredExteriorForce (k := k) P.e cMinus i) := by
    have h := P.force_y i
    rw [hn] at h
    exact h
  obtain ⟨_, hFirstX, hFirstY⟩ := finite_transverse_triangle_body_first_coefficients (k := k) 1 (by decide)
    a ha P.u P.x P.y (triangleCenteredExteriorForce (k := k) P.e cPlus)
      (triangleCenteredExteriorForce (k := k) P.e cMinus) hFX hFY
  have hWeighted (p : Fin 3 → A) : F p = triangleWeightedForce w (ρ ∘ p) := by
    funext i
    fin_cases i <;> simp only [F, triangleNewtonForce, triangleWeightedForce, β, ζ, w,
      div_eq_mul_inv, inv_pow]
  have hDiff (p : Fin 3 → A) : triangleCircularDifferences (ρ ∘ p) = ρ ∘ triangleCircularDifferences p :=
    funext fun i => (map_triangle_circular_differences ρ.toAddMonoidHom p i).symm
  have hForceDiff (p : Fin 3 → A) (i : Fin 3) :
      triangleCircularDifferences (F p) i = force (ρ ∘ triangleCircularDifferences p) i := by
    rw [hWeighted, triangle_body_force_cyclic_difference, hDiff]
    simp only [triangleCyclicWeightedForce, force]
    ring
  have hX (i : Fin 3) : a ^ 2 * coeff K 1 (dX i) = -force x i := by
    have h (j : Fin 3) : a ^ 2 * coeff K 1 (P.x j) = -F P.x j := by
      simpa only [Nat.cast_one, one_pow, mul_one] using hFirstX j
    rw [← hForceDiff P.x i]
    fin_cases i <;> (change a ^ 2 * coeff K 1 (_ - _) = -(_ - _); rw [map_sub, mul_sub, h, h]; ring)
  have hY (i : Fin 3) : 3 * a ^ 2 * coeff K 1 (dY i) = force y i := by
    have h (j : Fin 3) : 3 * a ^ 2 * coeff K 1 (P.y j) = F P.y j := by
      simpa only [Nat.cast_one, one_pow, mul_one] using hFirstY j
    rw [← hForceDiff P.y i]
    fin_cases i <;> (change 3 * a ^ 2 * coeff K 1 (_ - _) = _ - _; rw [map_sub, mul_sub, h, h])
  have hJet := CenteredTriangle.jet_equations a I J U S P hn
  have hRes (i : Fin 3) : coeff K 1 (triangleLiftedForce P.u P.x i) = 0 := by
    have h := hJet.1 i 2 (by decide)
    norm_num at h
    exact h.symm
  let b (i : Fin 3) := coeff K 1 (V i * dX i)
  have hLift₀ : triangleLiftedForce P.u P.x 0 = V 0 * dX 0 - V 2 * dX 2 := by
    change (P.x 1 - P.x 0) * V 0 + (P.x 2 - P.x 0) * V 2 =
      V 0 * (P.x 1 - P.x 0) - V 2 * (P.x 0 - P.x 2)
    ring
  have hLift₁ : triangleLiftedForce P.u P.x 1 = V 1 * dX 1 - V 0 * dX 0 := by
    change (P.x 0 - P.x 1) * V 0 + (P.x 2 - P.x 1) * V 1 =
      V 1 * (P.x 2 - P.x 1) - V 0 * (P.x 1 - P.x 0)
    ring
  have hEqual (i : Fin 3) : b i = b 0 := by
    have h₀ := hRes 0
    have h₁ := hRes 1
    rw [hLift₀, map_sub] at h₀
    rw [hLift₁, map_sub] at h₁
    fin_cases i
    · rfl
    · exact sub_eq_zero.mp h₁
    · exact (sub_eq_zero.mp h₀).symm
  have hSq (i : Fin 3) : (P.u i : A) ^ 2 = dX i * dY i :=
    (P.inner_square i).trans (triangle_edge_product_eq_circular_differences P.x P.y i)
  have hC := transverse_triangle_resonant_corrections_eq_of_powerSeries_coefficients 1 (by decide)
    (a ^ 2) P.u dX dY hSq (fun _ _ h h' => by omega) (fun _ _ h h' => by omega) hX hY hEqual
  have hPotential : (∑ i, (f (z ^ (1 : ℕ) * (P.u i : A)))⁻¹) + (∑ i, (f (P.e i : A))⁻¹) = algebraMap k L U := by
    have h := P.potential
    rw [hn] at h
    exact h
  have hRegular := finite_triangle_potential_powerSeries 1 P.u P.e U hPotential
  have hZ := congrArg ρ hRegular
  have hz : ρ ((PowerSeries.X : K⟦X⟧) ^ (1 : ℕ)) = 0 := by rw [pow_one]; exact constantCoeff_X
  simp only [map_add, map_mul, map_sum, map_units_inv, hz, zero_mul, add_zero] at hZ
  have hZ' : (∑ i, ζ i) = 0 := hZ
  have hSum (p : Fin 3 → A) : (∑ i, (ρ ∘ triangleCircularDifferences p) i) = 0 := by
    simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ (triangle_circular_differences_sum_zero p)
  have hSquare (i : Fin 3) : (ζ i)⁻¹ ^ 2 = x i * y i := by
    change (β i)⁻¹⁻¹ ^ 2 = ρ (dX i) * ρ (dY i)
    rw [inv_inv]
    simpa only [map_pow, map_mul] using congrArg ρ (hSq i)
  refine ⟨hZ', transverse_triangle_resonant_profile_columns ζ x y (fun i => ?_) hZ' (hSum P.x) (hSum P.y) hSquare hC⟩
  exact inv_ne_zero ((P.u i).map ρ.toMonoidHom).ne_zero

end

end SaariVerification.FiniteLaurentNewtonianSystem
