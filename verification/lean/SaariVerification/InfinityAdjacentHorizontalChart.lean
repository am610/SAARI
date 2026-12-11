import SaariVerification.InfinityAdjacentHorizontalNewton
import SaariVerification.InfinityAdjacentHorizontalSymmetry
import SaariVerification.InfinityAdjacentCircularColumns

namespace SaariVerification

open scoped BigOperators

universe u

set_option synthInstance.maxHeartbeats 245000 in
set_option maxRecDepth 4300 in
set_option maxHeartbeats 12500000 in
/-- Horizontal Newton equations with the four maximal poles and the
two adjacent vanishing signed lengths contradict projective variation. -/
theorem infinity_adjacent_false_on_horizontal_chart {k A B : Type u}
    [Field k] [CharZero k] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra B (IsLocalRing.ResidueField A)] [IsFractionRing B (IsLocalRing.ResidueField A)]
    [IsScalarTower k B (IsLocalRing.ResidueField A)]
    (D : Derivation k A A)
    (d : Derivation k (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))
    (hd : ∀ a, d (IsLocalRing.residue A a) = IsLocalRing.residue A (D a))
    (hDim : Algebra.trdeg (derivationConstantSubfield d) (IsLocalRing.ResidueField A) ≤ 1)
    {z : A} (hz : Irreducible z) (hDz : D z = 0) (s n j : ℕ) (hs : 0 < s) (hn : 0 < n)
    (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → A)
    (a b : A) (u v : Aˣ) (r : Fin 4 → Aˣ) (U : k) (hU : U ≠ 0) :
    let ρ := IsLocalRing.residue A
    let g := 2 * (s + n)
    let ext : A := ∑ i, (↑(r i)⁻¹ : A)
    (∀ i, D (D (x i)) = z ^ (j + g) * (∑ l, (x l - x i) * w i l ^ 3)) →
    (∀ i, D (D (y i)) = z ^ (j + g) * (∑ l, (y l - y i) * w i l ^ 3)) →
    y 1 - y 0 = z ^ g * a → x 2 - x 0 = z ^ g * b →
    w 0 1 = (↑u⁻¹ : A) → w 1 0 = w 0 1 → w 0 2 = (↑v⁻¹ : A) → w 2 0 = w 0 2 →
    (∀ i l, (i, l) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) →
      z ^ (s + n) ∣ w i l) →
    (u : A) ^ 2 = (x 1 - x 0) * a → (v : A) ^ 2 = (y 2 - y 0) * b →
    (↑u⁻¹ : A) + (↑v⁻¹ : A) = z ^ s * (algebraMap k A U - z ^ n * ext) →
    (∑ i, x i) = 0 → (∑ i, y i) = 0 → (∑ i, ρ (x i) * ρ (y i)) = 0 →
    (r 0 : A) ^ 2 = (x 1 - x 2) * (y 1 - y 2) → (r 1 : A) ^ 2 = (x 3 - x 0) * (y 3 - y 0) →
    (r 2 : A) ^ 2 = (x 3 - x 1) * (y 3 - y 1) → (r 3 : A) ^ 2 = (x 3 - x 2) * (y 3 - y 2) →
    (∃ i, d (ρ (r i : A) / ρ (r 0 : A)) ≠ 0) → False := by
  intro ρ g ext hX hY ha hb h01 h10 h02 h20 hWeak hSq₀ hSq₁ hPot hx hy hI hR₀ hR₁ hR₂ hR₃ hVar
  let F := IsLocalRing.ResidueField A
  letI : CharZero F := Algebra.charZero_of_charZero k F
  let p := infinityAdjacentHorizontalCoordinates x y a b
  obtain ⟨hLarge, hSmall₀, hSmall₁⟩ := infinity_adjacent_horizontal_newton_force D hz.ne_zero hDz
    s n j x y w a b u v hX hY ha hb h01 h10 h02 h20 hWeak
  have hzρ : ρ z = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hz.not_isUnit
  have hg : g ≠ 0 := by dsimp [g]; omega
  have hFlatY : ρ (y 1) = ρ (y 0) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow hg, zero_mul] using congrArg ρ ha
  have hFlatX : ρ (x 2) = ρ (x 0) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_pow, hzρ, zero_pow hg, zero_mul] using congrArg ρ hb
  have hUnit (b : Aˣ) : ρ (b : A) ≠ 0 := (b.map ρ.toMonoidHom).ne_zero
  have hh : ρ (x 1) - ρ (x 0) ≠ 0 := by
    have he : ρ (u : A) ^ 2 = (ρ (x 1) - ρ (x 0)) * ρ a := by
      simpa only [map_pow, map_mul, map_sub] using congrArg ρ hSq₀
    exact left_ne_zero_of_mul (he ▸ pow_ne_zero 2 (hUnit u))
  have hl : ρ (y 2) - ρ (y 0) ≠ 0 := by
    have he : ρ (v : A) ^ 2 = (ρ (y 2) - ρ (y 0)) * ρ b := by
      simpa only [map_pow, map_mul, map_sub] using congrArg ρ hSq₁
    exact left_ne_zero_of_mul (he ▸ pow_ne_zero 2 (hUnit v))
  have hInertia := (infinity_adjacent_relative_inertia (ρ ∘ x) (ρ ∘ y)
    (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hx)
    (by simpa only [Function.comp_apply, map_sum, map_zero] using congrArg ρ hy)
    hI hFlatY hFlatX hh hl).1
  let U' := algebraMap k A U - z ^ n * ext
  have hUV : (u : A) + (v : A) = z ^ s * ((u : A) * (v : A) * U') := by
    have he := congrArg (fun v₀ : A => (u : A) * (v : A) * v₀) hPot
    change (u : A) * (v : A) * ((↑u⁻¹ : A) + ↑v⁻¹) = (u : A) * (v : A) * (z ^ s * U') at he
    have h₁ : (u : A) * (v : A) * (↑u⁻¹ : A) = (v : A) := by
      rw [mul_comm (u : A) (v : A), mul_assoc, Units.mul_inv, mul_one]
    have h₂ : (u : A) * (v : A) * (↑v⁻¹ : A) = (u : A) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [mul_add, h₁, h₂, add_comm] at he
    linear_combination he
  have hOpp : ρ (v : A) = -ρ (u : A) := by
    have he := congrArg ρ hUV
    simp only [map_add, map_mul, map_pow, hzρ, zero_pow hs.ne', zero_mul] at he
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
  have hProduct : (x 1 - x 0) * a - (y 2 - y 0) * b =
      z ^ s * (((u : A) - (v : A)) * (u : A) * (v : A) * U') := by
    rw [← hSq₀, ← hSq₁]
    linear_combination ((u : A) - (v : A)) * hUV
  let r₀ (i : Fin 4) := ρ (r i : A)
  have hSq (i : Fin 4) : r₀ i ^ 2 =
      (![ -(ρ (p 0) * ρ (p 1)), ρ (p 2) * ρ (p 3), (ρ (p 2) - ρ (p 0)) * ρ (p 3),
        ρ (p 2) * (ρ (p 3) - ρ (p 1))] : Fin 4 → F) i := by
    fin_cases i
    · have he := congrArg ρ hR₀
      simp only [map_pow, map_mul, map_sub, hFlatY, hFlatX] at he
      change ρ (r 0 : A) ^ 2 = -(ρ (x 1 - x 0) * ρ (y 2 - y 0))
      rw [he, map_sub, map_sub]
      ring
    · exact (map_pow ρ (r 1 : A) 2).symm.trans ((congrArg ρ hR₁).trans (map_mul ρ _ _))
    · have he := congrArg ρ hR₂
      simp only [map_pow, map_mul, map_sub, hFlatY] at he
      change ρ (r 2 : A) ^ 2 = (ρ (x 3 - x 0) - ρ (x 1 - x 0)) * ρ (y 3 - y 0)
      rw [he, map_sub, map_sub, map_sub]
      ring
    · have he := congrArg ρ hR₃
      simp only [map_pow, map_mul, map_sub, hFlatX] at he
      change ρ (r 3 : A) ^ 2 = ρ (x 3 - x 0) * (ρ (y 3 - y 0) - ρ (y 2 - y 0))
      rw [he, map_sub, map_sub, map_sub]
      ring
  have hI' : (3 * ρ (p 2) - ρ (p 0)) * (3 * ρ (p 3) - ρ (p 1)) = 4 * ρ (p 0) * ρ (p 1) := by
    simpa only [p, infinityAdjacentHorizontalCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, map_sub, Function.comp_apply] using hInertia
  apply infinity_adjacent_horizontal_false (B := B) D d hd hDim hz hDz s n j hs hn
    (p 0) (p 1) (p 2) (p 3) a b ext u v U hU hSq₀ hSq₁ hOpp hLarge hSmall₀ hSmall₁ hProduct
    hI' r₀ (fun i => hUnit (r i)) hSq hVar
  simp only [ext, r₀, map_sum, map_units_inv]
  rfl

end SaariVerification
