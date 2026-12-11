import SaariVerification.InfinityTangentCircularDelay

namespace SaariVerification

open scoped BigOperators

set_option synthInstance.maxHeartbeats 205000 in
set_option maxHeartbeats 9800000 in
/-- In an ordered tangent chart, the strong and small relative force
coefficients are units and the force on the fourth body is regular
after removing the common position scale. -/
theorem infinity_adjacent_tangent_order_of_weighted_newton {k A F : Type*}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra k A] [Field F] [Algebra k F] [Algebra A F] [IsFractionRing A F]
    (D : Derivation k F F) {z : A} (hz : Irreducible z) (m : ℤ)
    (s n : ℕ) (hs : 0 < s) (hn : 0 < n) (c : A) (ω : F)
    (x : Fin 4 → A) (w : Fin 4 → Fin 4 → A) (W : Fin 4 → Fin 4 → F)
    (a : A) (u : Aˣ) :
    let f := algebraMap A F
    let ρ := IsLocalRing.residue A
    let Z := f z
    let p (v : F) := D v + ω * v
    let X (i : Fin 4) := Z ^ (-(n : ℤ)) * f (x i)
    (∀ a, Z ^ m * D (f a) ∈ f.range) → Z ^ m * D Z = f (z * c) →
    x 2 - x 0 = z ^ (2 * (s + n)) * a → IsUnit (x 1 - x 0) → IsUnit (x 3) →
    w 0 1 = (u : A) → w 1 0 = w 0 1 →
    (∀ i j, (i, j) ∉ ({(0, 1), (1, 0), (0, 2), (2, 0)} : Finset (Fin 4 × Fin 4)) →
      z ^ (s + n) ∣ w i j) →
    (∀ i j, W i j = Z ^ (-(s : ℤ)) * f (w i j)) →
    (∀ i, p (p (X i)) = ∑ j, (X j - X i) * W i j ^ 3) →
    Z ^ m * ω ∈ f.range ∧ (3 * (s : ℤ) + 2 * ((s : ℤ) + n)) ≤ 2 * m := by
  intro f ρ Z p X hD hTan ha hStrong hWeak h01 h10 hWZero hW hNewton
  have hZ : Z ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective A F)).mpr hz.ne_zero
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  have hx₂ : ρ (x 2) = ρ (x 0) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow (by omega : 2 * (s + n) ≠ 0), zero_mul]
      using congrArg ρ ha
  have hTerm (i j : Fin 4) (hij : (i, j) ∉ ({(0, 1), (1, 0), (0, 2), (2, 0)} : Finset (Fin 4 × Fin 4))) :
      ρ (w i j) = 0 := by
    obtain ⟨b, hb⟩ := hWZero i j hij
    rw [hb, map_mul, map_pow, hzρ, zero_pow (by omega : s + n ≠ 0), zero_mul]
  let S (i : Fin 4) : A := ∑ j, (x j - x i) * w i j ^ 3
  let e : ℤ := -(n : ℤ) - 3 * (s : ℤ)
  have hForce (i : Fin 4) : p (p (X i)) = Z ^ e * f (S i) := by
    have hPower : Z ^ (-(n : ℤ)) * (Z ^ (-(s : ℤ))) ^ 3 = Z ^ e := by
      rw [← zpow_natCast (Z ^ (-(s : ℤ))) 3, ← zpow_mul, ← zpow_add₀ hZ]
      congr 1
      dsimp only [e]
      omega
    rw [hNewton]
    dsimp only [S]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hW, map_mul, map_sub, map_pow, ← hPower]
    dsimp only [X]
    ring
  have hpSub (a b : F) : p (a - b) = p a - p b := by
    simp only [p, map_sub, mul_sub]
    ring
  have hRelative (i : Fin 4) : p (p (Z ^ (-(n : ℤ)) * f (x i - x 0))) = Z ^ e * f (S i - S 0) := by
    rw [map_sub, mul_sub]
    change p (p (X i - X 0)) = _
    rw [hpSub, hpSub, hForce, hForce, map_sub, mul_sub]
  have hS₀ : ρ (S 0) = (ρ (x 1) - ρ (x 0)) * ρ (u : A) ^ 3 := by
    simp [S, Fin.sum_univ_four, map_sum, map_mul, map_sub, map_pow, hx₂, h01, hTerm 0 3 (by decide)]
  have hS₁ : ρ (S 1) = -(ρ (x 1) - ρ (x 0)) * ρ (u : A) ^ 3 := by
    simp only [S, map_sum, map_add, map_mul, map_sub, map_pow, Fin.sum_univ_four, h10, h01,
      hTerm 1 2 (by decide), hTerm 1 3 (by decide), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
      sub_self, zero_mul, zero_add]
    ring
  have hS₂ : ρ (S 2) = 0 := by
    simp only [S, map_sum, map_add, map_mul, map_sub, map_pow, Fin.sum_univ_four, hTerm 2 1 (by decide),
      hTerm 2 3 (by decide), hx₂, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero, zero_add, sub_self, zero_mul]
  have hU : ρ (u : A) ≠ 0 := (u.map ρ.toMonoidHom).ne_zero
  have hX : ρ (x 1) - ρ (x 0) ≠ 0 := by
    rw [← map_sub]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hStrong
  have hUse₁ : IsUnit (S 1 - S 0) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, hS₁, hS₀]
    have he : -(ρ (x 1) - ρ (x 0)) * ρ (u : A) ^ 3 - (ρ (x 1) - ρ (x 0)) * ρ (u : A) ^ 3 =
        -2 * (ρ (x 1) - ρ (x 0)) * ρ (u : A) ^ 3 := by ring
    rw [he]
    letI : CharZero (IsLocalRing.ResidueField A) := Algebra.charZero_of_charZero k _
    exact mul_ne_zero (mul_ne_zero (by norm_num) hX) (pow_ne_zero _ hU)
  have hUse₂ : IsUnit (S 2 - S 0) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, hS₂, hS₀, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hX (pow_ne_zero _ hU))
  have hO₁ : HasUniformizerOrder f z (p (p (Z ^ (-(n : ℤ)) * f (x 1 - x 0)))) e := by
    refine ⟨hUse₁.unit, ?_⟩
    rw [hUse₁.unit_spec, hRelative]
  have hO₂ : HasUniformizerOrder f z (p (p (Z ^ (-(n : ℤ)) *
      (Z ^ (2 * ((s : ℤ) + n)) * f a)))) e := by
    have hLift : f (x 2 - x 0) = Z ^ (2 * ((s : ℤ) + n)) * f a := by
      rw [ha, map_mul, map_pow]
      have he : 2 * ((s : ℤ) + n) = ((2 * (s + n) : ℕ) : ℤ) := by push_cast; rfl
      rw [he, zpow_natCast]
    rw [← hLift]
    refine ⟨hUse₂.unit, ?_⟩
    rw [hUse₂.unit_spec, hRelative]
  have hS₃ : z ^ (3 * s) ∣ S 3 := by
    apply Finset.dvd_sum
    intro j _
    obtain ⟨b, hb⟩ := hWZero 3 j (by fin_cases j <;> decide)
    rw [hb, mul_pow, ← pow_mul]
    exact ((pow_dvd_pow z (by omega)).trans (dvd_mul_right _ _)).mul_left _
  have hWeak' : Z ^ (n : ℤ) * p (p (X 3)) ∈ f.range := by
    obtain ⟨a₃, ha₃⟩ := hS₃
    refine ⟨a₃, ?_⟩
    rw [hForce, ha₃, map_mul, map_pow, ← mul_assoc, ← zpow_add₀ hZ, ← mul_assoc,
      ← zpow_natCast Z (3 * s), ← zpow_add₀ hZ]
    have he : (n : ℤ) + e + ((3 * s : ℕ) : ℤ) = 0 := by dsimp only [e]; push_cast; omega
    rw [he, zpow_zero, one_mul]
  have hInputs := infinity_tangent_circular_force_delay D hz m (n : ℤ) (2 * ((s : ℤ) + n)) s hs
    c ω hStrong.unit hWeak.unit a hD hTan
  have hA : f (hStrong.unit : A) = f (x 1 - x 0) := congrArg f hStrong.unit_spec
  have hB : f (hWeak.unit : A) = f (x 3) := congrArg f hWeak.unit_spec
  obtain ⟨hAng, hTime⟩ := hInputs (by simpa only [hA] using hO₁) (by simpa only [hB] using hWeak') hO₂
  exact ⟨hAng, by omega⟩

end SaariVerification
