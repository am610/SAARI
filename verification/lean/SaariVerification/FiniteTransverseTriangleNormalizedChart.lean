import SaariVerification.FiniteTransverseTriangleCompression
import SaariVerification.FiniteTransverseTriangleStandardization

namespace SaariVerification.FiniteLaurentNewtonianSystem

noncomputable section

open PowerSeries
open scoped LaurentSeries PowerSeries

set_option maxRecDepth 4400 in
set_option maxHeartbeats 15700000 in
/-- An isolated finite transverse triangle has an exact normalized chart:
time order two, unit leading first inner signed length and unit first
circular differences, with a common scaling of the exterior residues. -/
theorem exists_normalized_centered_triangle {k K : Type*}
    [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (N : ℕ) (a : K) (ha : a ≠ 0) (I J U : k) :
    let L := K⸨X⸩
    let t : L := HahnSeries.single 1 1
    let ρ := constantCoeff K
    let D := scaledLaurentEuler (t ^ (-(N : ℤ)) * HahnSeries.C a) (0 : Derivation k K K)
    let E := scaledLaurentEuler (t ^ (-(2 : ℤ)) * HahnSeries.C (1 / 2 : K)) (0 : Derivation K K K)
    ∀ S : FiniteLaurentNewtonianSystem k K D I J U,
      (∀ i j : Fin 3, i ≠ j → IsUnit (S.x i.succ - S.x j.succ)) →
      (∀ i j : Fin 3, i ≠ j → ρ (S.length i.succ j.succ) = 0) →
      (∀ i : Fin 3, IsUnit (S.length 0 i.succ)) →
      ∃ (h : Kˣ) (T : FiniteLaurentNewtonianSystem K K E
          (((h : K) ^ 2) ^ 2 * algebraMap k K I) ((h : K) * algebraMap k K J)
          (((h : K) ^ 2)⁻¹ * algebraMap k K U)) (Q : CenteredTriangle T),
        Q.n = 1 ∧ ρ (Q.u 0 : K⟦X⟧) = 1 ∧ ρ (Q.x 1) - ρ (Q.x 0) = 1 ∧ ρ (Q.y 1) - ρ (Q.y 0) = 1 ∧
        (∀ i : Fin 3, ρ (Q.e i : K⟦X⟧) = (h : K) ^ 2 * ρ (S.length 0 i.succ)) ∧
        ∃ b : Kˣ, ∀ i : Fin 3, ρ (Q.u i : K⟦X⟧) =
          (b : K) * coeff K (N / 2) ((![S.length 1 2, S.length 2 3, S.length 3 1] : Fin 3 → K⟦X⟧) i) := by
  intro L t ρ D E S hLarge hZero hOutside
  obtain ⟨P, hPN, C, hCols, hLengths⟩ := exists_compressed_triangle N a ha I J U S hLarge hZero hOutside
  have hC₀ (i : Fin 4) : ρ (C.x i) = ρ (S.x i) := by
    simpa only [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using (hCols i 0).1
  have hR₀ (i j : Fin 4) : ρ (C.length i j) = ρ (S.length i j) := by
    simpa only [Nat.mul_zero, coeff_zero_eq_constantCoeff_apply] using hLengths i j 0
  have hβ : coeff K 1 (C.length 1 2) ≠ 0 := by
    rw [hLengths, Nat.mul_one]
    have h := P.inner_length 0
    change S.length 1 2 = (PowerSeries.X : K⟦X⟧) ^ P.n * (P.u 0 : K⟦X⟧) at h
    have hCoeff := coeff_X_pow_mul (P.u 0 : K⟦X⟧) P.n 0
    rw [Nat.zero_add, coeff_zero_eq_constantCoeff_apply] at hCoeff
    rw [h, hCoeff]
    exact ((P.u 0).map ρ.toMonoidHom).ne_zero
  have hLargeρ (i j : Fin 3) (hij : i ≠ j) : ρ (S.x i.succ) - ρ (S.x j.succ) ≠ 0 := by
    have h := PowerSeries.isUnit_iff_constantCoeff.mp (hLarge i j hij)
    rw [map_sub, isUnit_iff_ne_zero] at h
    exact h
  have hd : ρ (C.x 2) - ρ (C.x 1) ≠ 0 := by
    rw [hC₀, hC₀]
    exact hLargeρ 1 0 (by decide)
  let a₀ := a * (P.n : K)
  have ha₀ : a₀ ≠ 0 := mul_ne_zero ha (Nat.cast_ne_zero.mpr P.positive_order.ne')
  obtain ⟨h, c, p, T, hβT, hPlusT, hC_T, hR_T⟩ := exists_standardized_triangle a₀ ha₀ I J U C hβ hd
  have hT₀ (i j : Fin 4) : ρ (T.length i j) = (h : K) ^ 2 * ρ (S.length i j) := by
    have hEq := hR_T i j 0
    simp only [coeff_zero_eq_constantCoeff_apply, pow_zero, mul_one] at hEq
    change ρ (T.length i j) = (h : K) ^ 2 * ρ (C.length i j) at hEq
    rw [hR₀] at hEq
    exact hEq
  have hTlarge (i j : Fin 3) (hij : i ≠ j) : IsUnit (T.x i.succ - T.x j.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub, (hC_T i.succ).1, (hC_T j.succ).1, hC₀, hC₀, ← mul_sub, isUnit_iff_ne_zero]
    exact mul_ne_zero p.ne_zero (hLargeρ i j hij)
  have hTzero (i j : Fin 3) (hij : i ≠ j) : ρ (T.length i.succ j.succ) = 0 := by
    rw [hT₀, hZero i j hij, mul_zero]
  have hToutside (i : Fin 3) : IsUnit (T.length 0 i.succ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [hT₀, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero 2 h.ne_zero) ((isUnit_iff_ne_zero.mp
      (PowerSeries.isUnit_iff_constantCoeff.mp (hOutside i))))
  obtain ⟨Q, hOrder⟩ := exists_centered_triangle (k := K) 2 (1 / 2 : K) (by norm_num) _ _ _ T
    hTlarge hTzero hToutside
  have hn : Q.n = 1 := by omega
  have hU : ρ (Q.u 0 : K⟦X⟧) = 1 := by
    have h := Q.inner_length 0
    change T.length 1 2 = (PowerSeries.X : K⟦X⟧) ^ Q.n * (Q.u 0 : K⟦X⟧) at h
    rw [hn] at h
    rw [h, ← Nat.zero_add 1, coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply] at hβT
    exact hβT
  have hX : ρ (Q.x 1) - ρ (Q.x 0) = 1 := by
    rw [Q.position_x] at hPlusT
    change ρ (Q.x 1 - Q.wPlus) - ρ (Q.x 0 - Q.wPlus) = 1 at hPlusT
    rw [map_sub, map_sub] at hPlusT
    linear_combination hPlusT
  have hY : ρ (Q.y 1) - ρ (Q.y 0) = 1 := by
    have h := congrArg ρ (Q.inner_square 0)
    rw [map_pow, hU, one_pow, triangleEdgeProduct_zero, map_mul, map_sub, map_sub, hX, one_mul] at h
    exact h.symm
  refine ⟨h, T, Q, hn, hU, hX, hY, (fun i => by rw [Q.outer_length, hT₀]), h ^ 2 * c, fun i => ?_⟩
  have hFirst (a b : Fin 4) :
      coeff K 1 (T.length a b) = ((h ^ 2 * c : Kˣ) : K) * coeff K (N / 2) (S.length a b) := by
    have hHalf : N / 2 = P.n := by omega
    rw [hHalf, hR_T, hLengths, Nat.mul_one, pow_one, Units.val_mul, Units.val_pow_eq_pow_val]
  have hQ (i : Fin 3) :
      coeff K 1 ((![T.length 1 2, T.length 2 3, T.length 3 1] : Fin 3 → K⟦X⟧) i) = ρ (Q.u i : K⟦X⟧) := by
    rw [Q.inner_length i, hn, ← Nat.zero_add 1, coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply]
  rw [← hQ]
  fin_cases i
  · exact hFirst 1 2
  · exact hFirst 2 3
  · exact hFirst 3 1

end

end SaariVerification.FiniteLaurentNewtonianSystem
