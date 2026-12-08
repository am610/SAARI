import SaariVerification.FiniteTrueTripleJetEquations
import SaariVerification.TrueTripleTriangleForceSplit

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped PowerSeries LaurentSeries

private theorem solve_paired_force_coefficients {K : Type*} [Field K] [CharZero K]
    (j : ℕ) (hj : 0 < j) (h₂ : j ≠ 2) (x y f g : K)
    (hx : (3 / 2 : K) * ((j : K) + 2) * ((j : K) - 1) * x = (3 / 2 : K) * (x + 3 * y) + f)
    (hy : (3 / 2 : K) * ((j : K) + 2) * ((j : K) - 1) * y = (3 / 2 : K) * (y + 3 * x) + g) :
    (x + y) / 2 = (f + g) / (3 * ((j : K) - 2) * ((j : K) + 3)) ∧
    (x - y) / 2 = (f - g) / (3 * (j : K) * ((j : K) + 1)) := by
  have hj₀ : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hj₂ : (j : K) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h₂)
  have hNext (r : ℕ) (hr : 0 < r) : (j : K) + (r : K) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hj₁ : (j : K) + 1 ≠ 0 := by simpa only [Nat.cast_one] using hNext 1 (by decide)
  have hj₃ : (j : K) + 3 ≠ 0 := by simpa only [Nat.cast_ofNat] using hNext 3 (by decide)
  constructor
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hj₂) hj₃)).mpr
    linear_combination hx + hy
  · apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hj₀) hj₁)).mpr
    linear_combination hx - hy

set_option maxRecDepth 4700 in
set_option maxHeartbeats 15000000 in
/-- Every nonresonant positive divided coefficient is determined by
the preceding data in the parallel and normal directions. -/
theorem CenteredTrueTriple.solved_inner_jet_equations {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (a : K) (ha : a ^ 2 = 3 / 2) (I J U : k) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-(3 : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let ρ := constantCoeff K
    ∀ (S : FiniteLaurentNewtonianSystem k K D I J U) (T : CenteredTrueTriple S), T.m = 1 →
      ρ (T.u 0 : K⟦X⟧) = 1 → (∀ i, ρ (T.x i) = ρ (T.y i)) →
      let cPlus (i : Fin 3) := 4 * T.wPlus - (PowerSeries.X : K⟦X⟧) ^ 2 * T.x i
      let cMinus (i : Fin 3) := 4 * T.wMinus - (PowerSeries.X : K⟦X⟧) ^ 2 * T.y i
      ∀ n : ℕ, n + 1 ≠ 2 → ∀ i : Fin 3,
        let j := n + 1
        let f := trueTripleLowerTriangleForce T.u T.x T.y n i +
          (if 4 ≤ j then coeff K (j - 4) (triangleCenteredExteriorForce (k := k) T.e cPlus i) else 0)
        let g := trueTripleLowerTriangleForce T.u T.y T.x n i +
          (if 4 ≤ j then coeff K (j - 4) (triangleCenteredExteriorForce (k := k) T.e cMinus i) else 0)
        (coeff K j (T.x i) + coeff K j (T.y i)) / 2 = (f + g) / (3 * ((j : K) - 2) * ((j : K) + 3)) ∧
        (coeff K j (T.x i) - coeff K j (T.y i)) / 2 = (f - g) / (3 * (j : K) * ((j : K) + 1)) := by
  intro t D ρ S T hm hU hXY cPlus cMinus n h₂ i j f g
  have hB (i : Fin 3) : ρ ((↑(T.u i)⁻¹ : K⟦X⟧) ^ 3) = 1 := by
    have h := T.signed_cubes i
    rw [hU, one_pow] at h
    simp only [ρ, map_pow, map_units_inv, inv_pow] at ⊢
    rw [h, inv_one]
  have hY (i : Fin 3) : (T.u i : K⟦X⟧) ^ 2 = triangleEdgeProduct T.y T.x i := by
    rw [T.inner_square, triangle_edge_product_eq_circular_differences,
      triangle_edge_product_eq_circular_differences, mul_comm]
  have hsX := true_triple_triangle_force_split_current T.u T.x T.y n T.centered_x T.centered_y
    T.inner_square hXY hB i
  have hsY := true_triple_triangle_force_split_current T.u T.y T.x n T.centered_y T.centered_x
    hY (fun i => (hXY i).symm) hB i
  obtain ⟨hJetX, hJetY⟩ := CenteredTrueTriple.inner_jet_equations a 3 I J U S T (by omega)
  have hx := hJetX i j
  have hy := hJetY i j
  simp only [hm, Nat.cast_one, mul_one, ha, cPlus, cMinus, j] at hx hy
  rw [hsX] at hx
  rw [hsY] at hy
  apply solve_paired_force_coefficients j (by dsimp only [j]; omega) h₂
  · dsimp only [f, j]
    linear_combination hx
  · dsimp only [g, j]
    linear_combination hy

end

end SaariVerification.FiniteLaurentNewtonianSystem
