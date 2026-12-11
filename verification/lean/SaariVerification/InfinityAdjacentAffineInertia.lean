import SaariVerification.AdjacentWeightedReciprocals

namespace SaariVerification

variable {k F : Type*} [CommRing k] [Field F] [CharZero F] [Algebra k F]

/-- When the second large edge component is constant, the zero-inertia
identity makes one of the two exterior affine factors constant. -/
theorem infinity_adjacent_affine_inertia_cases (D : Derivation k F F)
    (h l x y : F) (hh : h ≠ 0) (hl : l ≠ 0) (hDℓ : D l = 0)
    (hDh : D (D h) = 0) (hDx : D (D x) = 0) (hDy : D (D y) = 0)
    (hI : (3 * x - h) * (3 * y - l) = 4 * h * l) :
    (D (x / h) = 0 ∧ D y = 0) ∨
      (D (3 * x - h) = 0 ∧ 3 * x - h ≠ 0 ∧ 3 * y - l = 4 * h * l / (3 * x - h)) := by
  let a := 3 * x - h
  let b := 3 * y - l
  have hAb : a * b = 4 * h * l := hI
  have hNZ : a * b ≠ 0 := by
    rw [hAb]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hh) hl
  have ha := left_ne_zero_of_mul hNZ
  have hb := right_ne_zero_of_mul hNZ
  have hD3 (t : F) : D (3 * t) = 3 * D t := by
    simp only [D.leibniz, smul_eq_mul, show D (3 : F) = 0 from D.map_natCast 3, mul_zero, add_zero]
  have ha' : D (D a) = 0 := by
    simp only [a, map_sub D, hD3, hDx, hDh, mul_zero, sub_zero]
  have hb' : D (D b) = 0 := by
    simp only [b, map_sub D, hD3, hDy, hDℓ, map_zero, mul_zero, sub_zero]
  have he : D (D (4 * h * l)) = 0 := by
    simp only [D.leibniz, smul_eq_mul, show D (4 : F) = 0 from D.map_natCast 4,
      hDℓ, hDh, mul_zero, zero_mul, zero_add, add_zero, map_zero]
  have hD := congrArg (D ∘ D) hAb
  simp only [Function.comp_apply] at hD
  rw [he] at hD
  simp only [D.leibniz, map_add D, smul_eq_mul, ha', hb',
    mul_zero, zero_mul, add_zero, zero_add] at hD
  have hProd : D a * D b = 0 := by
    have ht : 2 * (D a * D b) = 0 := by linear_combination hD
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hProd with hA | hB
  · refine Or.inr ⟨hA, ha, (eq_div_iff ha).mpr ?_⟩
    rwa [mul_comm]
  · refine Or.inl ⟨?_, ?_⟩
    · have hE : a = 4 * h * l / b := (eq_div_iff hb).mpr hAb
      have hMult : 3 * x = h * (1 + 4 * l / b) := by
        dsimp only [a] at hE
        simp only [div_eq_mul_inv] at hE ⊢
        linear_combination hE
      have hX : x / h = (1 + 4 * l / b) / 3 := by
        apply (div_eq_div_iff hh (by norm_num : (3 : F) ≠ 0)).mpr
        linear_combination hMult
      have hThree : D (3 : F) = 0 := D.map_natCast 3
      rw [hX, D.leibniz_div_const _ _ hThree, map_add D, D.map_one_eq_zero,
        D.leibniz_div_const _ _ hB]
      simp only [D.leibniz, smul_eq_mul, show D (4 : F) = 0 from D.map_natCast 4,
        hDℓ, mul_zero, add_zero, zero_add, smul_zero]
    · dsimp only [b] at hB
      rw [map_sub D, hD3, hDℓ, sub_zero] at hB
      exact (mul_eq_zero.mp hB).resolve_left (by norm_num)

/-- When the exterior factor proportional to the varying large edge
is the first one, all four signed pole ratios are constant. -/
theorem infinity_adjacent_affine_pole_ratios_constant (D : Derivation k F F)
    (h l x y : F) (hh : h ≠ 0) (hDℓ : D l = 0) (hDx : D (x / h) = 0) (hDy : D y = 0)
    (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0)
    (hSq : ∀ i, r i ^ 2 = (![ -(h * l), x * y, (x - h) * y, x * (y - l)] : Fin 4 → F) i) :
    ∀ i, D (r i / r 0) = 0 := by
  let a : Fin 4 → F := ![-l, (x / h) * y, (x / h - 1) * y, (x / h) * (y - l)]
  have hA (i : Fin 4) : D (a i) = 0 := by
    fin_cases i <;>
      simp [a, D.leibniz, map_sub D, hDℓ, hDy, hDx, D.map_one_eq_zero]
  have hEq (i : Fin 4) : r i ^ 2 = a i * h := by
    rw [hSq]
    have hx : x / h * h = x := div_mul_cancel₀ x hh
    fin_cases i
    · change -(h * l) = -l * h
      ring
    · change x * y = (x / h * y) * h
      linear_combination -y * hx
    · change (x - h) * y = (x / h - 1) * y * h
      linear_combination -y * hx
    · change x * (y - l) = x / h * (y - l) * h
      linear_combination -(y - l) * hx
  intro i
  exact derivation_zero_of_proportional_square_quotient D (r i) (r 0) (a i) (a 0) h
    (hr i) (hr 0) hh (hA i) (hA 0) (hEq i) (hEq 0)

end SaariVerification
