import SaariVerification.FiniteBinaryBoundary

/-!
In the three-edge nontrue triangle, the additive relation between the
small circular differences and regular potential give one common order.
-/
namespace SaariVerification

open scoped BigOperators

private theorem three_values_eq_of_no_strict_extreme (n : Fin 3 → ℕ)
    (hMin : ∀ i, ¬ (∀ j, j ≠ i → n i < n j))
    (hMax : ∀ i, ¬ (∀ j, j ≠ i → n j < n i)) :
    ∀ i j, n i = n j := by
  have h₀ : ¬ (n 0 < n 1 ∧ n 0 < n 2) := by
    intro ⟨h₁, h₂⟩
    apply hMin 0
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h₁
    · exact h₂
  have h₁ : ¬ (n 1 < n 0 ∧ n 1 < n 2) := by
    intro ⟨h₀, h₂⟩
    apply hMin 1
    intro j hj
    fin_cases j
    · exact h₀
    · exact (hj rfl).elim
    · exact h₂
  have h₂ : ¬ (n 2 < n 0 ∧ n 2 < n 1) := by
    intro ⟨h₀, h₁⟩
    apply hMin 2
    intro j hj
    fin_cases j
    · exact h₀
    · exact h₁
    · exact (hj rfl).elim
  have h₃ : ¬ (n 1 < n 0 ∧ n 2 < n 0) := by
    intro ⟨h₁, h₂⟩
    apply hMax 0
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h₁
    · exact h₂
  have h₄ : ¬ (n 0 < n 1 ∧ n 2 < n 1) := by
    intro ⟨h₀, h₂⟩
    apply hMax 1
    intro j hj
    fin_cases j
    · exact h₀
    · exact (hj rfl).elim
    · exact h₂
  have h₅ : ¬ (n 0 < n 2 ∧ n 1 < n 2) := by
    intro ⟨h₀, h₁⟩
    apply hMax 2
    intro j hj
    fin_cases j
    · exact h₀
    · exact h₁
    · exact (hj rfl).elim
  have hEq₁ : n 0 = n 1 := by omega
  have hEq₂ : n 1 = n 2 := by omega
  have hAll (i : Fin 3) : n i = n 0 := by
    fin_cases i
    · rfl
    · exact hEq₁.symm
    · exact (hEq₁.trans hEq₂).symm
  exact fun i j => (hAll i).trans (hAll j).symm

/-- The additive relation between three unit-scaled small differences
prevents a unique minimum length order in a circular triangle. -/
theorem finite_nontrue_triangle_no_unique_minimum {A : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] {z : A} (hz : z ≠ 0)
    (hzR : IsLocalRing.residue A z = 0) (n : Fin 3 → ℕ) (u : Fin 3 → Aˣ)
    (hSmall : (∑ j, z ^ (2 * n j) * (u j : A)) = 0) (i : Fin 3) :
    ¬ (∀ j, j ≠ i → n i < n j) := by
  let ρ := IsLocalRing.residue A
  have hU (u : Aˣ) : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  intro hi
  have hle (j : Fin 3) : n i ≤ n j := by
    by_cases h : j = i
    · simp [h]
    · exact (hi j h).le
  let c (j : Fin 3) := z ^ (2 * n j - 2 * n i) * (u j : A)
  have hFactor (j : Fin 3) : z ^ (2 * n i) * c j = z ^ (2 * n j) * (u j : A) := by
    dsimp only [c]
    rw [← mul_assoc, ← pow_add, show 2 * n i + (2 * n j - 2 * n i) = 2 * n j by
      have h := hle j; omega]
  have hSum : z ^ (2 * n i) * (∑ j, c j) = z ^ (2 * n i) * 0 := by
    simp only [Finset.mul_sum, hFactor, hSmall, mul_zero]
  have he := congrArg ρ (mul_left_cancel₀ (pow_ne_zero _ hz) hSum)
  rw [map_sum ρ, map_zero, Finset.sum_eq_single i] at he
  · exact hU (u i) (by simpa [c] using he)
  · intro j _ hj
    have hpos : 2 * n j - 2 * n i ≠ 0 := by have h := hi j hj; omega
    simp only [c, map_mul, map_pow, show ρ z = 0 from hzR, zero_pow hpos, zero_mul]
  · simp

set_option maxHeartbeats 1300000 in
/-- If the three small differences have orders twice the respective
    length orders and sum to zero, and the signed reciprocal sum is
    regular, the three positive length orders coincide. -/
theorem finite_nontrue_triangle_common_order {A K : Type*}
    [CommRing A] [IsDomain A] [IsLocalRing A] [Field K] (f : A →+* K) (hf : Function.Injective f)
    {z : A} (hz : z ≠ 0) (hzR : IsLocalRing.residue A z = 0)
    (n : Fin 3 → ℕ) (hn : ∀ a, n a ≠ 0) (r s : Fin 3 → Aˣ)
    (hSmall : (∑ a, z ^ (2 * n a) * (s a : A)) = 0)
    (hPotential : (∑ a, (f (z ^ n a * (r a : A)))⁻¹) ∈ f.range) :
    ∀ i j, n i = n j := by
  let ρ := IsLocalRing.residue A
  have hU (u : Aˣ) : ρ (u : A) ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  apply three_values_eq_of_no_strict_extreme n
  · exact finite_nontrue_triangle_no_unique_minimum hz hzR n s hSmall
  · intro i hi
    have hle (j : Fin 3) : n j ≤ n i := by
      by_cases h : j = i
      · simp [h]
      · exact (hi j h).le
    let c (j : Fin 3) := z ^ (n i - n j) * (↑(r j)⁻¹ : A)
    have hFactor (j : Fin 3) : f (c j) = f z ^ n i * (f (z ^ n j * (r j : A)))⁻¹ := by
      have hNZ : f z ^ n j ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff f hf).mpr hz)
      have hFactorZ : f z ^ n i = f z ^ (n i - n j) * f z ^ n j := by
        rw [← pow_add, Nat.sub_add_cancel (hle j)]
      have hrNZ : f (r j : A) ≠ 0 := ((r j).isUnit.map f).ne_zero
      rw [hFactorZ]
      simp only [c, map_mul, map_pow, map_units_inv, mul_inv_rev]
      field_simp [hNZ, hrNZ]
      ring
    obtain ⟨U, hU'⟩ := hPotential
    have hSum : (∑ j, c j) = z ^ n i * U := by
      apply hf
      rw [map_sum f, map_mul f, map_pow f, hU', Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hFactor j)
    have he := congrArg ρ hSum
    rw [map_sum ρ, map_mul ρ, map_pow ρ, hzR, zero_pow (hn i), zero_mul,
      Finset.sum_eq_single i] at he
    · exact hU (r i)⁻¹ (by simpa [c] using he)
    · intro j _ hj
      have hpos : n i - n j ≠ 0 := by have h := hi j hj; omega
      simp only [c, map_mul, map_pow, show ρ z = 0 from hzR, zero_pow hpos, zero_mul]
    · simp

set_option maxHeartbeats 1400000 in
/-- The common order follows directly from the circular product
    identities of a nontrue triangle. The large differences are units. -/
theorem finite_nontrue_triangle_signed_lengths_common_order {A K : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
    (f : A →+* K) (hf : Function.Injective f) {z : A} (hz : Irreducible z)
    (r y : Fin 3 → A) (H : Fin 3 → Aˣ)
    (hNonzero : ∀ i, r i ≠ 0) (hZero : ∀ i, IsLocalRing.residue A (r i) = 0)
    (hLengths : ∀ i, (H i : A) * y i = r i ^ 2) (hSmall : (∑ i, y i) = 0)
    (hPotential : (∑ i, (f (r i))⁻¹) ∈ f.range) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u : Fin 3 → Aˣ, ∀ i, r i = z ^ n * (u i : A) := by
  let ρ := IsLocalRing.residue A
  have hzR : ρ z = 0 := by
    by_contra h
    exact hz.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit z).mp h)
  have hFactor (i : Fin 3) : ∃ n : ℕ, ∃ u : Aˣ, r i = z ^ n * (u : A) := by
    obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hNonzero i) hz
    exact ⟨n, u, he.trans (mul_comm _ _)⟩
  choose n u hR using hFactor
  have hn (i : Fin 3) : n i ≠ 0 := by
    intro he
    have h := hZero i
    rw [hR i, he, pow_zero, one_mul] at h
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (u i).isUnit) h
  let c (i : Fin 3) : Aˣ := (H i)⁻¹ * (u i) ^ 2
  have hCoef (i : Fin 3) : (H i : A) * (c i : A) = (u i : A) ^ 2 := by
    change (H i : A) * (↑(H i)⁻¹ * (u i : A) ^ 2) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hY (i : Fin 3) : y i = z ^ (2 * n i) * (c i : A) := by
    apply mul_left_cancel₀ (H i).ne_zero
    calc
      (H i : A) * y i = r i ^ 2 := hLengths i
      _ = z ^ (2 * n i) * (u i : A) ^ 2 := by rw [hR, mul_pow, ← pow_mul, Nat.mul_comm (n i) 2]
      _ = z ^ (2 * n i) * ((H i : A) * (c i : A)) := by rw [hCoef]
      _ = _ := by ring
  have hEq := finite_nontrue_triangle_common_order f hf hz.ne_zero hzR n hn u c
    (by simpa only [hY] using hSmall) (by simpa only [hR] using hPotential)
  exact ⟨n 0, hn 0, u, fun i => (hR i).trans (by rw [hEq i 0])⟩

end SaariVerification
