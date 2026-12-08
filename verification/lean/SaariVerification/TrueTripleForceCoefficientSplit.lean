import SaariVerification.PowerSeriesInverseCubeRecurrence

namespace SaariVerification

noncomputable section

open PowerSeries
open scoped PowerSeries BigOperators

/-- Split the first and last terms out of a positive-degree
power-series product coefficient. -/
theorem powerSeries_mul_coeff_split_ends {K : Type*} [Field K] (p q : K⟦X⟧) (n : ℕ) :
    coeff K (n + 1) (p * q) = constantCoeff K p * coeff K (n + 1) q +
      coeff K (n + 1) p * constantCoeff K q +
      ∑ i ∈ Finset.range n, coeff K (i + 1) p * coeff K (n - i) q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right, coeff_zero_eq_constantCoeff_apply]
  rw [Finset.sum_range_succ (f := fun i => coeff K (i + 1) p * coeff K (n - i) q),
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  abel

set_option maxHeartbeats 7500000 in
/-- Split off the current squared-length coefficient from the signed
inverse-cube recurrence, leaving a sum over lower degrees. -/
theorem powerSeries_inverse_cube_coeff_split_current {K : Type*} [Field K] [CharZero K]
    (u : K⟦X⟧ˣ) (n : ℕ) :
    let s := (u : K⟦X⟧) ^ 2
    let b := (↑u⁻¹ : K⟦X⟧) ^ 3
    coeff K (n + 1) b =
      -(3 / 2 : K) * constantCoeff K b * coeff K (n + 1) s / constantCoeff K s -
        (∑ i ∈ Finset.range n, (2 * ((n : K) + 1) + ((i : K) + 1)) *
          coeff K (i + 1) s * coeff K (n - i) b) /
          (2 * ((n : K) + 1) * constantCoeff K s) := by
  intro s b
  have h := powerSeries_signed_inverse_cube_next_coeff u n
  change coeff K (n + 1) b =
    -(∑ i ∈ Finset.range (n + 1), (2 * ((n : K) + 1) + ((i : K) + 1)) *
      coeff K (i + 1) s * coeff K (n - i) b) / (2 * ((n : K) + 1) * constantCoeff K s) at h
  rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h
  have hS : constantCoeff K s ≠ 0 := by
    change constantCoeff K ((u : K⟦X⟧) ^ 2) ≠ 0
    rw [map_pow]
    exact pow_ne_zero 2 (u.map (constantCoeff K).toMonoidHom).ne_zero
  have hN : ((n : K) + 1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [h]
  field_simp [hS, hN] <;> ring

/-- The lower-degree part of a force coefficient for the divided
true-triple column. It reads the edge coordinates and signed inverse
cube only below the current degree. -/
def trueTripleLowerEdgeForce {K : Type*} [Field K]
    (X Y b : K⟦X⟧) (n : ℕ) : K :=
  let ρ := constantCoeff K
  let S := X * Y
  (∑ i ∈ Finset.range n, coeff K (i + 1) X * coeff K (n - i) b) +
    ρ X * (-(3 / 2 : K) * ρ b *
      (∑ i ∈ Finset.range n, coeff K (i + 1) X * coeff K (n - i) Y) / ρ S -
      (∑ i ∈ Finset.range n, (2 * ((n : K) + 1) + ((i : K) + 1)) *
        coeff K (i + 1) S * coeff K (n - i) b) / (2 * ((n : K) + 1) * ρ S))

set_option maxRecDepth 4100 in
set_option maxHeartbeats 13000000 in
/-- The genuine edge force is its lower-degree contribution plus the
linear action of the current coefficient. -/
theorem true_triple_edge_force_split_current {K : Type*} [Field K] [CharZero K]
    (X Y : K⟦X⟧) (u : K⟦X⟧ˣ) (n : ℕ)
    (hSq : (u : K⟦X⟧) ^ 2 = X * Y)
    (hLead : constantCoeff K X = constantCoeff K Y)
    (hB : constantCoeff K ((↑u⁻¹ : K⟦X⟧) ^ 3) = 1) :
    let b := (↑u⁻¹ : K⟦X⟧) ^ 3
    coeff K (n + 1) (X * b) = -(1 / 2 : K) * coeff K (n + 1) X -
      (3 / 2 : K) * coeff K (n + 1) Y + trueTripleLowerEdgeForce X Y b n := by
  intro b
  let ρ := constantCoeff K
  have hb : constantCoeff K b = 1 := hB
  have hNZ : constantCoeff K X ≠ 0 := by
    have h := congrArg ρ hSq
    rw [map_mul ρ, map_pow ρ] at h
    exact left_ne_zero_of_mul (h.symm.trans_ne (pow_ne_zero 2 (u.map ρ.toMonoidHom).ne_zero))
  have h := powerSeries_inverse_cube_coeff_split_current u n
  change coeff K (n + 1) b =
    -(3 / 2 : K) * ρ b * coeff K (n + 1) ((u : K⟦X⟧) ^ 2) / ρ ((u : K⟦X⟧) ^ 2) -
      (∑ i ∈ Finset.range n, (2 * ((n : K) + 1) + ((i : K) + 1)) *
        coeff K (i + 1) ((u : K⟦X⟧) ^ 2) * coeff K (n - i) b) /
        (2 * ((n : K) + 1) * ρ ((u : K⟦X⟧) ^ 2)) at h
  rw [hSq, powerSeries_mul_coeff_split_ends X Y n] at h
  rw [powerSeries_mul_coeff_split_ends X b n, h]
  simp only [trueTripleLowerEdgeForce, ρ, hb, hB, one_mul, map_mul, ← hLead]
  field_simp [hNZ] <;> ring

end

end SaariVerification
