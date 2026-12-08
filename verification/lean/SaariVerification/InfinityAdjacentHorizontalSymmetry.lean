import SaariVerification.InfinityAdjacentHorizontalExclusion

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 245000 in
set_option maxHeartbeats 7200000 in
/-- Either circular column can be used for the varying affine parameter.
Swapping the zero edges and the two columns fixes the pole pivot and
exchanges the two remaining exterior pole labels. -/
theorem infinity_adjacent_horizontal_false {k A B : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n j : ℕ) (hs : 0 < s) (hn : 0 < n)
    (h l x y a b ext : A) (u v : Aˣ) (U : k) (hU : U ≠ 0) :
    let ρ := IsLocalRing.residue A
    let g := 2 * (s + n)
    let P := ((u : A) - (v : A)) * (u : A) * (v : A) * (algebraMap k A U - z ^ n * ext)
    (u : A) ^ 2 = h * a → (v : A) ^ 2 = l * b → ρ (v : A) = -ρ (u : A) →
    (∀ c ∈ ({h, l, x, y} : Set A), z ^ (j + g) ∣ D (D c)) →
    z ^ (j + g) ∣ D (D a) - z ^ j * (-l * (↑v⁻¹ : A) ^ 3) →
    z ^ (j + g) ∣ D (D b) - z ^ j * (-h * (↑u⁻¹ : A) ^ 3) →
    h * a - l * b = z ^ s * P →
    (3 * ρ x - ρ h) * (3 * ρ y - ρ l) = 4 * ρ h * ρ l →
    ∀ (r : Fin 4 → IsLocalRing.ResidueField A), (∀ i, r i ≠ 0) →
      (∀ i, r i ^ 2 = (![ -(ρ h * ρ l), ρ x * ρ y, (ρ x - ρ h) * ρ y, ρ x * (ρ y - ρ l)] :
        Fin 4 → IsLocalRing.ResidueField A) i) →
      (∃ i, d (r i / r 0) ≠ 0) → ρ ext = ∑ i, (r i)⁻¹ → False := by
  intro ρ g P hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hPot hI r hr hSq hVar hExt
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hAffine (c : A) (hc : c ∈ ({h, l, x, y} : Set A)) : d (d (ρ c)) = 0 := by
    obtain ⟨e, he⟩ := hLarge c hc
    have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
    have hPos : j + g ≠ 0 := by dsimp [g]; omega
    rw [hd, hd, he, map_mul, map_pow, hzρ, zero_pow hPos, zero_mul]
  have hh : ρ h ≠ 0 := by
    have he : ρ (u : A) ^ 2 = ρ h * ρ a := by simpa only [map_pow, map_mul] using congrArg ρ hSq₀
    exact left_ne_zero_of_mul (he ▸ pow_ne_zero 2 (u.map ρ.toMonoidHom).ne_zero)
  have hl : ρ l ≠ 0 := by
    have he : ρ (v : A) ^ 2 = ρ l * ρ b := by simpa only [map_pow, map_mul] using congrArg ρ hSq₁
    exact left_ne_zero_of_mul (he ▸ pow_ne_zero 2 (v.map ρ.toMonoidHom).ne_zero)
  rcases infinity_adjacent_large_coordinate_varies d (ρ h) (ρ l) (ρ x) (ρ y) hh hl
    (hAffine x (by simp)) (hAffine y (by simp)) hI r hr hSq hVar with hMove | hMove
  · exact infinity_adjacent_horizontal_oriented_false (B := B) D d hd hDim hz hDz s n j hs hn
      h l x y a b ext u v U hU hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hPot hI hMove r hr hSq hVar hExt
  let σ := Equiv.swap (2 : Fin 4) 3
  let r' := r ∘ σ
  have hOpp' : ρ (u : A) = -ρ (v : A) := by rw [hOpp, neg_neg]
  have hLarge' (c : A) (hc : c ∈ ({l, h, y, x} : Set A)) : z ^ (j + g) ∣ D (D c) := by
    apply hLarge c
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc] using hc
  have hPot' : l * b - h * a = z ^ s *
      (((v : A) - (u : A)) * (v : A) * (u : A) * (algebraMap k A U - z ^ n * ext)) := by
    dsimp only [P] at hPot
    linear_combination -hPot
  have hI' : (3 * ρ y - ρ l) * (3 * ρ x - ρ h) = 4 * ρ l * ρ h := by linear_combination hI
  have hSq' (i : Fin 4) : r' i ^ 2 =
      (![ -(ρ l * ρ h), ρ y * ρ x, (ρ y - ρ l) * ρ x, ρ y * (ρ x - ρ h)] : Fin 4 → F) i := by
    have h0 : σ 0 = 0 := by decide
    have h1 : σ 1 = 1 := by decide
    have h2 : σ 2 = 3 := by decide
    have h3 : σ 3 = 2 := by decide
    fin_cases i
    · change r (σ 0) ^ 2 = -(ρ l * ρ h)
      rw [h0]
      exact (hSq 0).trans (by change -(ρ h * ρ l) = _; ring)
    · change r (σ 1) ^ 2 = ρ y * ρ x
      rw [h1]
      exact (hSq 1).trans (mul_comm _ _)
    · change r (σ 2) ^ 2 = (ρ y - ρ l) * ρ x
      rw [h2]
      exact (hSq 3).trans (mul_comm _ _)
    · change r (σ 3) ^ 2 = ρ y * (ρ x - ρ h)
      rw [h3]
      exact (hSq 2).trans (mul_comm _ _)
  have hVar' : ∃ i, d (r' i / r' 0) ≠ 0 := by
    obtain ⟨i, hi⟩ := hVar
    refine ⟨σ.symm i, ?_⟩
    change d (r (σ (σ.symm i)) / r (σ 0)) ≠ 0
    rw [σ.apply_symm_apply, show σ 0 = 0 by decide]
    exact hi
  have hExt' : ρ ext = ∑ i, (r' i)⁻¹ := hExt.trans (Equiv.sum_comp σ (fun i => (r i)⁻¹)).symm
  exact infinity_adjacent_horizontal_oriented_false (B := B) D d hd hDim hz hDz s n j hs hn
    l h y x b a ext v u U hU hSq₁ hSq₀ hOpp' hLarge' hSmall₁ hSmall₀ hPot' hI' hMove r'
    (fun i => hr (σ i)) hSq' hVar' hExt'

end SaariVerification
