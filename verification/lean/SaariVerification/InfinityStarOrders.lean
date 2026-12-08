import SaariVerification.DVRUniformizerOrder
import SaariVerification.FiniteTriangleOrders

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 4000000 in
/-- In the triangle opposite a star of poles, two genuine zeros force
all three signed lengths to vanish at the same order. The lengths in
`R` include the common scale of the projective chart. -/
theorem infinity_star_inner_lengths_common_order {A F : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field F]
    (f : A →+* F) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (n : ℕ) (R y : Fin 3 → A) (H : Fin 3 → Aˣ)
    (hNonzero : ∀ i, R i ≠ 0)
    (hSquare : ∀ i, (H i : A) * y i = R i ^ 2) (hSmall : (∑ i, y i) = 0)
    (hZeros : ∃ i j : Fin 3, i ≠ j ∧ z ^ (n + 1) ∣ R i ∧ z ^ (n + 1) ∣ R j)
    (hPotential : (∑ i, f z ^ n * (f (R i))⁻¹) ∈ f.range) :
    ∃ s : ℕ, 0 < s ∧ ∃ u v : Fin 3 → Aˣ,
      ∀ i, R i = z ^ (n + s) * (u i : A) ∧ y i = z ^ (2 * (n + s)) * (v i : A) := by
  let ρ := IsLocalRing.residue A
  have hzM : z ∈ IsLocalRing.maximalIdeal A := hz.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self z
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff z).mpr hzM
  have hfz : f z ≠ 0 := (map_ne_zero_iff f hf).mpr hz.ne_zero
  have hFactor (i : Fin 3) : ∃ N : ℕ, ∃ u : Aˣ, R i = z ^ N * (u : A) := by
    obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨N, u, hu.trans (mul_comm _ _)⟩
  choose N u hR using hFactor
  let v (i : Fin 3) := (H i)⁻¹ * (u i) ^ 2
  have hY (i : Fin 3) : y i = z ^ (2 * N i) * (v i : A) := by
    have hv : (H i : A) * (v i : A) = (u i : A) ^ 2 := by
      change (H i : A) * (↑(H i)⁻¹ * (u i : A) ^ 2) = _
      rw [← mul_assoc, Units.mul_inv, one_mul]
    apply mul_left_cancel₀ (H i).ne_zero
    calc
      (H i : A) * y i = R i ^ 2 := hSquare i
      _ = z ^ (2 * N i) * (u i : A) ^ 2 := by rw [hR, mul_pow, ← pow_mul, Nat.mul_comm (N i) 2]
      _ = (H i : A) * (z ^ (2 * N i) * (v i : A)) := by rw [← hv]; ring
  have hMin := finite_nontrue_triangle_no_unique_minimum hz.ne_zero hzρ N v
    (by simpa only [hY] using hSmall)
  have hPositive (i : Fin 3) (h : z ^ (n + 1) ∣ R i) : n < N i := by
    obtain ⟨a, ha⟩ := h
    have hOrd : HasUniformizerOrder f z (f (R i)) (N i : ℤ) :=
      ⟨u i, by rw [hR, map_mul, map_pow, zpow_natCast]⟩
    have hReg : f z ^ (-((n + 1 : ℕ) : ℤ)) * f (R i) ∈ f.range := by
      refine ⟨a, ?_⟩
      rw [ha, map_mul, map_pow, zpow_neg, zpow_natCast, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hfz), one_mul]
    have hBound := ((hOrd.scale hfz (-((n + 1 : ℕ) : ℤ))).regular_iff hf hfz hzM).mp hReg
    omega
  obtain ⟨i, j, hij, hi, hj⟩ := hZeros
  have hAll (a : Fin 3) : n < N a := by
    by_contra! ha
    have hi' := hPositive i hi
    have hj' := hPositive j hj
    have hai : a ≠ i := fun h => (not_lt_of_ge ha) (h.symm ▸ hi')
    have haj : a ≠ j := fun h => (not_lt_of_ge ha) (h.symm ▸ hj')
    have hCover : ∀ a i j b : Fin 3,
        i ≠ j → a ≠ i → a ≠ j → b ≠ a → b = i ∨ b = j := by decide
    apply hMin a
    intro b hba
    rcases hCover a i j b hij hai haj hba with rfl | rfl <;> omega
  let s (i : Fin 3) := N i - n
  have hs (i : Fin 3) : s i ≠ 0 := by have h := hAll i; dsimp only [s]; omega
  have hShift (i : Fin 3) : n + s i = N i := Nat.add_sub_of_le (hAll i).le
  have hSumShift : (∑ i, z ^ (2 * s i) * (v i : A)) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * n) hz.ne_zero)
    rw [Finset.mul_sum, mul_zero, ← hSmall]
    apply Finset.sum_congr rfl
    intro i _
    rw [hY, ← mul_assoc, ← pow_add, ← Nat.mul_add, hShift]
  have hInverse (i : Fin 3) : f z ^ n * (f (R i))⁻¹ = (f (z ^ s i * (u i : A)))⁻¹ := by
    rw [hR, ← hShift i, pow_add, mul_assoc, map_mul, map_pow, mul_inv_rev,
      mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n hfz), mul_one]
  have hEq := finite_nontrue_triangle_common_order f hf hz.ne_zero hzρ s hs u v hSumShift
    (by simpa only [hInverse] using hPotential)
  refine ⟨s 0, Nat.pos_of_ne_zero (hs 0), u, v, fun i => ⟨?_, ?_⟩⟩
  · rw [hR, ← hEq i 0, hShift]
  · rw [hY, ← hEq i 0, hShift]

end SaariVerification
