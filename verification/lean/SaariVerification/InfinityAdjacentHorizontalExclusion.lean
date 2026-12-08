import SaariVerification.InfinityAdjacentHorizontalForceIdentity
import SaariVerification.InfinityAdjacentLateAffineShape
import SaariVerification.InfinityAdjacentCurveExclusion

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 235000 in
set_option maxRecDepth 4200 in
set_option maxHeartbeats 11000000 in
/-- For the tangential four-pole geometry, the horizontal force and
exact signed potential contradict variation along the divisor curve. -/
theorem infinity_adjacent_horizontal_oriented_false {k A B : Type u}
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
    (3 * ρ x - ρ h) * (3 * ρ y - ρ l) = 4 * ρ h * ρ l → d (ρ h) ≠ 0 →
    ∀ (r : Fin 4 → IsLocalRing.ResidueField A), (∀ i, r i ≠ 0) →
      (∀ i, r i ^ 2 = (![ -(ρ h * ρ l), ρ x * ρ y, (ρ x - ρ h) * ρ y, ρ x * (ρ y - ρ l)] :
        Fin 4 → IsLocalRing.ResidueField A) i) →
      (∃ i, d (r i / r 0) ≠ 0) → ρ ext = ∑ i, (r i)⁻¹ → False := by
  intro ρ g P hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hPot hI hMove r hr hSq hVar hExt
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let β := ρ (u : A)
  have hβ : β ≠ 0 := (u.map ρ.toMonoidHom).ne_zero
  have hB : β ^ 2 = ρ h * ρ a := by simpa only [β, map_pow, map_mul] using congrArg ρ hSq₀
  have hBl : β ^ 2 = ρ l * ρ b := by simpa only [map_pow, map_mul, hOpp, neg_sq, β] using congrArg ρ hSq₁
  have hl : ρ l ≠ 0 := left_ne_zero_of_mul (hBl ▸ pow_ne_zero _ hβ)
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  have hg : 0 < g := by dsimp [g]; omega
  have hAffine (c : A) (hc : c ∈ ({h, l, x, y} : Set A)) : d (d (ρ c)) = 0 := by
    obtain ⟨e, he⟩ := hLarge c hc
    rw [hd, hd, he, map_mul, map_pow, hzρ, zero_pow (by omega : j + g ≠ 0), zero_mul]
  obtain ⟨hj, haAff, hbAff, hForce⟩ := infinity_adjacent_horizontal_force_identity D d hd hz.ne_zero
    hz.not_isUnit hDz s n j g hn hg h l x y a b ext u v U hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hPot hI
    r hr hSq hVar
  have he : d (ρ (z ^ (j - s))) = 0 := by
    rw [hd, D.leibniz_pow, hDz, smul_zero, nsmul_zero, map_zero]
  obtain ⟨hε, hDl, hDa, ha, hc, hc₀, hY⟩ := infinity_adjacent_late_affine_shape d
    (ρ h) (ρ l) (ρ x) (ρ y) (ρ a) β (ρ (z ^ (j - s))) U hU he hMove hl hβ
    (hAffine h (by simp)) (hAffine l (by simp)) (hAffine x (by simp)) (hAffine y (by simp)) haAff hB hI
    r hr hSq hVar hForce
  have hj' : j = s := by
    by_cases hDiff : j - s = 0
    · omega
    · exact (hε (by rw [map_pow, hzρ, zero_pow hDiff])).elim
  let p : Fin 6 → A := ![h, l, x, y, a, b]
  let roots : Fin 2 → Aˣ := ![u, v]
  have hAff (i : Fin 6) : d (d (ρ (p i))) = 0 := by
    fin_cases i
    · exact hAffine h (by simp)
    · exact hAffine l (by simp)
    · exact hAffine x (by simp)
    · exact hAffine y (by simp)
    · exact haAff
    · exact hbAff
  have hLe : s + n + 1 ≤ j + g := by dsimp [g]; omega
  have hAcc (i : Fin 6) : z ^ (s + n + 1) ∣ D (D (p i)) -
      (if i = 4 then z ^ s * (0 - p 1 * (↑(roots 1)⁻¹ : A) ^ 3)
       else if i = 5 then z ^ s * (0 - p 0 * (↑(roots 0)⁻¹ : A) ^ 3) else 0) := by
    apply (pow_dvd_pow z hLe).trans
    fin_cases i
    · simpa [p] using hLarge h (by simp)
    · simpa [p] using hLarge l (by simp)
    · simpa [p] using hLarge x (by simp)
    · simpa [p] using hLarge y (by simp)
    · simpa [p, roots, hj', neg_mul] using hSmall₀
    · simpa [p, roots, hj', neg_mul] using hSmall₁
  apply infinity_adjacent_false_over_residue_curve (B := B) D d hd hDim hz hDz s n hs p roots r ext U
    hSq₀ hSq₁ hMove hAff hOpp hl ha hc₀ hDl hDa hc hY hr hSq hExt hAcc
  change z ^ (s + n + 1) ∣ h * a - l * b - z ^ s * P
  rw [hPot, sub_self]
  exact dvd_zero _

end SaariVerification
