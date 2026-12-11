import SaariVerification.InfinityAdjacentHorizontalForceIdentity

namespace SaariVerification

open scoped BigOperators

/-- Select the four large circular differences and the two divided
small differences in the horizontal adjacent chart. -/
def infinityAdjacentHorizontalCoordinates {A : Type*} [Sub A]
    (x y : Fin 4 → A) (a b : A) : Fin 6 → A :=
  ![x 1 - x 0, y 2 - y 0, x 3 - x 0, y 3 - y 0, a, b]

set_option maxHeartbeats 5600000 in
/-- With the scale and rotation horizontal, the scaled Newton force
has a common factor. On dividing the small differences, their only
terms below the common error order come from the other singular edge. -/
theorem infinity_adjacent_horizontal_newton_force
    {k A : Type*} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]
    (D : Derivation k A A) {z : A} (hz : z ≠ 0) (hDz : D z = 0)
    (s n j : ℕ) (x y : Fin 4 → A) (w : Fin 4 → Fin 4 → A)
    (a b : A) (u v : Aˣ) :
    let g := 2 * (s + n)
    let p := infinityAdjacentHorizontalCoordinates x y a b
    (∀ i, D (D (x i)) = z ^ (j + g) * (∑ l, (x l - x i) * w i l ^ 3)) →
    (∀ i, D (D (y i)) = z ^ (j + g) * (∑ l, (y l - y i) * w i l ^ 3)) →
    y 1 - y 0 = z ^ g * a → x 2 - x 0 = z ^ g * b →
    w 0 1 = (↑u⁻¹ : A) → w 1 0 = w 0 1 → w 0 2 = (↑v⁻¹ : A) → w 2 0 = w 0 2 →
    (∀ i l, (i, l) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} : Finset (Fin 4 × Fin 4)) →
      z ^ (s + n) ∣ w i l) →
    (∀ c ∈ ({p 0, p 1, p 2, p 3} : Set A), z ^ (j + g) ∣ D (D c)) ∧
      z ^ (j + g) ∣ D (D a) - z ^ j * (-p 1 * (↑v⁻¹ : A) ^ 3) ∧
      z ^ (j + g) ∣ D (D b) - z ^ j * (-p 0 * (↑u⁻¹ : A) ^ 3) := by
  intro g p hX hY ha hb h01 h10 h02 h20 hWeak
  have hBig (q : Fin 4 → A)
      (hQ : ∀ i, D (D (q i)) = z ^ (j + g) * ∑ l, (q l - q i) * w i l ^ 3)
      (i l : Fin 4) : z ^ (j + g) ∣ D (D (q i - q l)) := by
    rw [map_sub D, map_sub D, hQ, hQ, ← mul_sub]
    exact dvd_mul_right _ _
  have hLarge : ∀ c ∈ ({p 0, p 1, p 2, p 3} : Set A), z ^ (j + g) ∣ D (D c) := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hBig x hX 1 0
    · exact hBig y hY 2 0
    · exact hBig x hX 3 0
    · exact hBig y hY 3 0
  have hDpow (c : A) : D (z ^ g * c) = z ^ g * D c := by
    rw [D.leibniz, D.leibniz_pow, hDz]
    simp
  have hC (i l : Fin 4) (h : (i, l) ∈ ({(1, 2), (1, 3), (0, 3), (2, 1), (2, 3)} :
      Finset (Fin 4 × Fin 4))) : z ^ g ∣ w i l ^ 3 := by
    obtain ⟨t, ht⟩ := hWeak i l h
    rw [ht, mul_pow, ← pow_mul]
    exact (pow_dvd_pow z (by dsimp only [g]; omega)).trans (dvd_mul_right _ _)
  let E₁ := (y 2 - y 1) * w 1 2 ^ 3 + (y 3 - y 1) * w 1 3 ^ 3 - (y 3 - y 0) * w 0 3 ^ 3
  let E₂ := (x 1 - x 2) * w 2 1 ^ 3 + (x 3 - x 2) * w 2 3 ^ 3 - (x 3 - x 0) * w 0 3 ^ 3
  have hE₁ : z ^ g ∣ E₁ := dvd_sub (dvd_add ((hC 1 2 (by decide)).mul_left _)
    ((hC 1 3 (by decide)).mul_left _)) ((hC 0 3 (by decide)).mul_left _)
  have hE₂ : z ^ g ∣ E₂ := dvd_sub (dvd_add ((hC 2 1 (by decide)).mul_left _)
    ((hC 2 3 (by decide)).mul_left _)) ((hC 0 3 (by decide)).mul_left _)
  have hF₁ : D (D (y 1 - y 0)) = z ^ (j + g) *
      (-2 * (y 1 - y 0) * w 0 1 ^ 3 - (y 2 - y 0) * w 0 2 ^ 3 + E₁) := by
    simp only [map_sub D, hY, ← mul_sub, Fin.sum_univ_four, sub_self, zero_mul, zero_add, add_zero, h10, E₁]
    ring
  have hF₂ : D (D (x 2 - x 0)) = z ^ (j + g) *
      (-2 * (x 2 - x 0) * w 0 2 ^ 3 - (x 1 - x 0) * w 0 1 ^ 3 + E₂) := by
    simp only [map_sub D, hX, ← mul_sub, Fin.sum_univ_four, sub_self, zero_mul, zero_add, add_zero, h20, E₂]
    ring
  have hDivide (a L : A) (u v : Aˣ) (E : A) (hE : z ^ g ∣ E)
      (hEq : z ^ g * D (D a) = z ^ (j + g) *
        (-2 * (z ^ g * a) * (↑u⁻¹ : A) ^ 3 - L * (↑v⁻¹ : A) ^ 3 + E)) :
      z ^ (j + g) ∣ D (D a) - z ^ j * (-L * (↑v⁻¹ : A) ^ 3) := by
    obtain ⟨e, he⟩ := hE
    refine ⟨-2 * a * (↑u⁻¹ : A) ^ 3 + e, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero g hz)
    rw [mul_sub, hEq, he, pow_add z j g]
    ring
  refine ⟨hLarge, ?_, ?_⟩
  · apply hDivide a (y 2 - y 0) u v E₁ hE₁
    rw [ha, hDpow, hDpow, h01, h02] at hF₁
    exact hF₁
  · apply hDivide b (x 1 - x 0) v u E₂ hE₂
    rw [hb, hDpow, hDpow, h01, h02] at hF₂
    exact hF₂

end SaariVerification
