import SaariVerification.AdjacentTangentialHigherOrder
import SaariVerification.InfinityAdjacentLargeVariation

namespace SaariVerification

set_option synthInstance.maxHeartbeats 245000 in
set_option maxRecDepth 4300 in
set_option maxHeartbeats 18000000 in
/-- The tangent force delay must reach the common zero order. At that
degree the potential gives the force identity for the signed cube of
the leading interior length. -/
theorem infinity_adjacent_horizontal_force_identity
    {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra k A]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    {z : A} (hz : z ≠ 0) (hzM : z ∈ IsLocalRing.maximalIdeal A) (hDz : D z = 0)
    (s n j gap : ℕ) (hn : 0 < n) (hgap : 0 < gap)
    (h l x y a b ext : A) (u v : Aˣ) (U : k) :
    let ρ := IsLocalRing.residue A
    let F := IsLocalRing.ResidueField A
    let β := ρ (u : A)
    let P := ((u : A) - (v : A)) * (u : A) * (v : A) * (algebraMap k A U - z ^ n * ext)
    let T := ρ h * ρ l
    (u : A) ^ 2 = h * a → (v : A) ^ 2 = l * b → ρ (v : A) = -β →
    (∀ c ∈ ({h, l, x, y} : Set A), z ^ (j + gap) ∣ D (D c)) →
    z ^ (j + gap) ∣ D (D a) - z ^ j * (-l * (↑v⁻¹ : A) ^ 3) →
    z ^ (j + gap) ∣ D (D b) - z ^ j * (-h * (↑u⁻¹ : A) ^ 3) →
    h * a - l * b = z ^ s * P →
    (3 * ρ x - ρ h) * (3 * ρ y - ρ l) = 4 * ρ h * ρ l →
    ∀ (r : Fin 4 → F), (∀ i, r i ≠ 0) →
      (∀ i, r i ^ 2 = (![ -(ρ h * ρ l), ρ x * ρ y, (ρ x - ρ h) * ρ y, ρ x * (ρ y - ρ l)] : Fin 4 → F) i) →
      (∃ i, d (r i / r 0) ≠ 0) →
      s ≤ j ∧ d (d (ρ a)) = 0 ∧ d (d (ρ b)) = 0 ∧
      (-2 * algebraMap k F U) * d (d (d (β ^ 3))) * β ^ 5 =
        ρ (z ^ (j - s)) * (4 * d T * β ^ 2 - 3 * T * d (β ^ 2)) := by
  intro ρ F β P T hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hPot hI r hr hSq hVar
  classical
  letI : CharZero F := Algebra.charZero_of_charZero k F
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hzM
  have hβ : β ≠ 0 := (u.map ρ.toMonoidHom).ne_zero
  have hB : β ^ 2 = ρ h * ρ a := by simpa only [β, map_pow, map_mul] using congrArg ρ hSq₀
  have hB' : β ^ 2 = ρ l * ρ b := by
    simpa only [map_pow, map_mul, hOpp, neg_sq] using congrArg ρ hSq₁
  have hh : ρ h ≠ 0 := left_ne_zero_of_mul (hB ▸ pow_ne_zero _ hβ)
  have hl : ρ l ≠ 0 := left_ne_zero_of_mul (hB' ▸ pow_ne_zero _ hβ)
  have hAffine (c : A) (hc : c ∈ ({h, l, x, y} : Set A)) : d (d (ρ c)) = 0 := by
    obtain ⟨e, he⟩ := hLarge c hc
    rw [hd, hd, he, map_mul, map_pow, hzρ, zero_pow (by omega : j + gap ≠ 0), zero_mul]
  have hhAff := hAffine h (by simp)
  have hlAff := hAffine l (by simp)
  have hxAff := hAffine x (by simp)
  have hyAff := hAffine y (by simp)
  obtain ⟨e₀, he₀⟩ := hSmall₀
  obtain ⟨e₁, he₁⟩ := hSmall₁
  let A₀ := -l * (↑v⁻¹ : A) ^ 3 + z ^ gap * e₀
  let A₁ := -h * (↑u⁻¹ : A) ^ 3 + z ^ gap * e₁
  have hA₀ : D (D a) = z ^ j * A₀ := by
    dsimp only [A₀]
    rw [pow_add] at he₀
    linear_combination he₀
  have hA₁ : D (D b) = z ^ j * A₁ := by
    dsimp only [A₁]
    rw [pow_add] at he₁
    linear_combination he₁
  have hρA₀ : ρ A₀ = ρ l / β ^ 3 := by
    have hInv : ρ (↑v⁻¹ : A) = -β⁻¹ := by rw [map_units_inv, hOpp, inv_neg]
    simp only [A₀, map_add, map_mul, map_neg, map_pow, hzρ, zero_pow hgap.ne', zero_mul, add_zero,
      hInv, div_eq_mul_inv, inv_pow]
    ring
  have hρA₁ : ρ A₁ = -ρ h / β ^ 3 := by
    simp only [A₁, map_add, map_mul, map_neg, map_pow, hzρ, zero_pow hgap.ne', zero_mul, add_zero,
      map_units_inv, inv_pow, div_eq_mul_inv, β]
  have hj : 0 < j := by
    by_cases hj : j = 0
    · exfalso
      have he₀ : d (d (ρ a)) = ρ l / β ^ 3 := by
        rw [hd, hd, hA₀, hj, pow_zero, one_mul, hρA₀]
      have he₁ : d (d (ρ b)) = -ρ h / β ^ 3 := by
        rw [hd, hd, hA₁, hj, pow_zero, one_mul, hρA₁]
      have e₀ : β ^ 2 / ρ h = ρ a := (div_eq_iff hh).mpr (hB.trans (mul_comm (ρ h) (ρ a)))
      have e₁ : β ^ 2 / ρ l = ρ b := (div_eq_iff hl).mpr (hB'.trans (mul_comm (ρ l) (ρ b)))
      exact adjacent_tangential_critical_exclusion d (ρ h) (ρ l) β hh hl hβ hhAff hlAff
        (e₀.symm ▸ he₀) (e₁.symm ▸ he₁)
    · exact Nat.pos_of_ne_zero hj
  have hjₛ : s ≤ j := by
    by_cases hOrder : s ≤ j
    · exact hOrder
    exfalso
    have hLow : j < s := Nat.lt_of_not_ge hOrder
    have hDiv (c : A) (hc : c ∈ ({h, l, x, y} : Set A)) : z ^ (j + 1) ∣ D (D c) :=
      (pow_dvd_pow _ (by omega)).trans (hLarge c hc)
    obtain ⟨hH, hL, _⟩ := adjacent_tangential_lower_order_residue_constants
      D d hd hz hzM hDz j s hj.ne' hLow h l a b A₀ A₁ (hDiv h (by simp))
      (hDiv l (by simp)) hA₀ hA₁ ⟨P, hPot⟩ β hβ hh hl hρA₀ hρA₁ hB.symm
    exact (infinity_adjacent_large_coordinate_varies d (ρ h) (ρ l) (ρ x) (ρ y) hh hl hxAff hyAff hI r hr hSq hVar).elim
      (fun h => h hH) (fun h => h hL)
  have haAff : d (d (ρ a)) = 0 := by
    rw [hd, hd, hA₀, map_mul, map_pow, hzρ, zero_pow hj.ne', zero_mul]
  have hbAff : d (d (ρ b)) = 0 := by
    rw [hd, hd, hA₁, map_mul, map_pow, hzρ, zero_pow hj.ne', zero_mul]
  refine ⟨hjₛ, haAff, hbAff, ?_⟩
  have hDiv (c : A) (hc : c ∈ ({h, l, x, y} : Set A)) : z ^ (s + 1) ∣ D (D c) :=
    (pow_dvd_pow _ (by omega)).trans (hLarge c hc)
  have hThird := adjacent_higher_order_third_residue D d hd hz hzM hDz s j hjₛ h l a b A₀ A₁ P
    (hDiv h (by simp)) (hDiv l (by simp)) ⟨0, by simpa only [mul_zero, add_zero] using hA₀⟩
    ⟨0, by simpa only [mul_zero, add_zero] using hA₁⟩ hPot
  have hP : ρ P = (-2 * algebraMap k F U) * β ^ 3 := by
    simp only [P, map_mul, map_sub, map_pow, hzρ, zero_pow hn.ne', zero_mul, sub_zero, hOpp,
      ← IsScalarTower.algebraMap_apply k A F U]
    change (β - -β) * β * -β * algebraMap k F U = _
    ring
  have hScale (a : F) : d ((-2 * algebraMap k F U) * a) = (-2 * algebraMap k F U) * d a := by
    have he : d (-2 * algebraMap k F U) = 0 := by
      have hU : d (algebraMap k F U) = 0 := d.map_algebraMap U
      have hTwo : d (-2) = 0 := by
        rw [map_neg d, show d (2 : F) = 0 from d.map_natCast 2, neg_zero]
      rw [d.leibniz, hU, hTwo, smul_zero, smul_zero, add_zero]
    rw [d.leibniz, he, smul_zero, add_zero, smul_eq_mul]
  have hPoly := adjacent_third_force_coefficient d (ρ h) (ρ l) β hβ
  dsimp only at hThird hPoly
  rw [hP, hScale, hScale, hScale, hρA₀, hρA₁] at hThird
  change _ = ρ (z ^ (j - s)) * (4 * d (ρ h * ρ l) * β ^ 2 - 3 * (ρ h * ρ l) * d (β ^ 2))
  rw [← hPoly, hThird]
  ring

end SaariVerification
