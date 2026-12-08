import SaariVerification.FiniteClosedPathOrderMatching

namespace SaariVerification

noncomputable section

open scoped LaurentSeries

set_option maxRecDepth 4600 in
set_option maxHeartbeats 15200000 in
/-- The two possible nonresonant end orders for a closed alternating
path both contradict the middle relative acceleration. -/
theorem closed_alternating_path_nonresonant_false
    {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    (N s m : ℤ) (hm : 0 < m) (hms : m < s) (hTime : 3 * s < 2 * N)
    (hOrder : 2 * s + 3 * m = 2 * N) (hRes : N ≠ 2 * s)
    (a : K) (ha : a ≠ 0) (X Y R E H : Fin 3 → K⸨X⸩)
    (x y x₁ y₁ β γ : K) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hX₀ : LaurentTermAt (X 0) (2 * s) x) (hX₁ : LaurentTermAt (X 1) 0 x₁)
    (hX₂ : LaurentTermAt (X 2) (2 * s) (-x))
    (hY₀ : LaurentTermAt (Y 0) 0 y) (hY₁ : LaurentTermAt (Y 1) (2 * m) y₁)
    (hY₂ : LaurentTermAt (Y 2) 0 (-y))
    (hR₀ : LaurentTermAt (R 0) s β) (hR₁ : LaurentTermAt (R 1) m γ)
    (hR₂ : LaurentTermAt (R 2) s (-β))
    (hE : ∀ i, LaurentTermAt (E i) 0 ((E i).coeff 0))
    (hH : ∀ i, LaurentTermAt (H i) 0 ((H i).coeff 0))
    (hSquare : ∀ i, R i ^ 2 = X i * Y i)
    (hPot : LaurentTermAt ((R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹) 0
      (((R 0)⁻¹ + (R 1)⁻¹ + (R 2)⁻¹).coeff 0)) :
    let t : K⸨X⸩ := HahnSeries.single 1 1
    let D := scaledLaurentEuler (t ^ (-N) * HahnSeries.C a) (0 : Derivation k K K)
    let W (i : Fin 3) := (R i)⁻¹ ^ 3
    (∀ i, D (D (X i)) = alternatingPathRelativeForce X W i + E i) →
    (∀ i, D (D (Y i)) = alternatingPathRelativeForce Y W i + H i) →
    False := by
  intro t D W hFX hFY
  let b := 2 * N - 3 * s
  let d := -2 * s - m
  let A (j : ℤ) := a ^ 2 * (j : K) * ((j : K) - (N : K))
  let v := -4 * y * β⁻¹ ^ 3 / A b
  have hs : 0 < s := hm.trans hms
  have hS : x * y = β ^ 2 := by
    have h := (hR₀.sq).coeff
    rw [hSquare 0] at h
    have hP := (hX₀.mul hY₀).coeff
    rw [add_zero] at hP
    exact hP.symm.trans h
  have hS₁ : x₁ * y₁ = γ ^ 2 := by
    have h := (hR₁.sq).coeff
    rw [hSquare 1] at h
    have hP := (hX₁.mul hY₁).coeff
    rw [zero_add] at hP
    exact hP.symm.trans h
  have hx : x ≠ 0 := left_ne_zero_of_mul (hS.trans_ne (pow_ne_zero 2 hβ))
  have hy : y ≠ 0 := right_ne_zero_of_mul (hS.trans_ne (pow_ne_zero 2 hβ))
  have hy₁ : y₁ ≠ 0 := right_ne_zero_of_mul (hS₁.trans_ne (pow_ne_zero 2 hγ))
  have hW₀ : LaurentTermAt (W 0) (-3 * s) (β⁻¹ ^ 3) := by
    convert ((hR₀.inv hβ).cube) using 1
    omega
  have hW₁ : LaurentTermAt (W 1) (-3 * m) (γ⁻¹ ^ 3) := by
    convert ((hR₁.inv hγ).cube) using 1
    omega
  have hW₂ : LaurentTermAt (W 2) (-3 * s) (-(β⁻¹ ^ 3)) := by
    have h := (hR₂.inv (neg_ne_zero.mpr hβ)).cube
    rw [inv_neg] at h
    convert h using 1 <;> ring
  obtain ⟨hCX, hCY⟩ := closed_alternating_path_nonresonant_corrections (k := k) N s m hm hms hTime hOrder
    a ha X Y W E H x y y₁ (β⁻¹ ^ 3) (γ⁻¹ ^ 3) hX₀ hX₂ hY₀ hY₁ hY₂ hW₀ hW₁ hW₂ hE hH hFX hFY
  have hGap := closed_alternating_path_squared_correction s m hm β γ hβ hγ (R 0) (R 1) (R 2) hR₀ hR₁ hR₂ hPot
  rw [hSquare 0, hSquare 2] at hGap
  have hMatch := closed_alternating_path_nonresonant_order_matching N s m hm hms hTime hOrder hRes
    a x y (β⁻¹ ^ 3) β γ ha hx hy (pow_ne_zero 3 (inv_ne_zero hβ)) hβ hγ hS
    (X 0) (X 2) (Y 0) (Y 2) hX₀ hX₂ hY₀ hGap hCX hCY
  have hWsum : LaurentTermAt (W 0 + W 2) d (-3 * β⁻¹ ^ 2 * γ⁻¹) :=
    closed_alternating_path_inverse_cube_correction s m hm β γ hβ hγ (R 0) (R 1) (R 2) hR₀ hR₁ hR₂ hPot
  have hProd : LaurentTermAt (Y 2 * (W 0 + W 2)) d (3 * y * β⁻¹ ^ 2 * γ⁻¹) := by
    have h := hY₂.mul hWsum
    rw [zero_add] at h
    convert h using 1
    ring
  have hMiddle : D (D (Y 1)) =
      -((Y 0 + Y 2) * W 0) + Y 2 * (W 0 + W 2) + (-2 * (Y 1 * W 1) + H 1) := by
    rw [hFY 1]
    change -Y 0 * W 0 - 2 * Y 1 * W 1 + Y 2 * W 2 + H 1 = _
    ring
  have hYself : LaurentTermAt (-2 * (Y 1 * W 1) + H 1) d 0 := by
    have hP := (hY₁.mul hW₁).neg_two_mul
    have hQ := (hP.earlier (by dsimp only [d]; omega : d < 2 * m + -3 * m)).add
      ((hH 1).earlier (by dsimp only [d]; omega))
    simpa only [add_zero] using hQ
  have hDL : (D (D (Y 1))).coeff d = A (2 * m) * y₁ := by
    have h := monomial_time_laurent_acceleration_coeff (k := k) N a (Y 1) (2 * m)
    change (D (D (Y 1))).coeff (2 * m - 2 * N) = A (2 * m) * (Y 1).coeff (2 * m) at h
    rw [hY₁.coeff, show 2 * m - 2 * N = d by dsimp only [d]; omega] at h
    exact h
  have hmN : 2 * m < N := by omega
  have hM : A (2 * m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (Int.cast_ne_zero.mpr (by omega)))
      (sub_ne_zero.mpr (Int.cast_injective.ne hmN.ne))
  rcases hMatch with ⟨hs₂, hb', hv⟩ | ⟨hN', hb'⟩
  · have hTerm : LaurentTermAt (-((Y 0 + Y 2) * W 0)) d (-(v * β⁻¹ ^ 3)) := by
      have h := (hCY.mul hW₀).neg
      change LaurentTermAt (-((Y 0 + Y 2) * W 0)) (b + -3 * s) (-(v * β⁻¹ ^ 3)) at h
      rw [show b + -3 * s = d by dsimp only [d]; omega] at h
      exact h
    have hC := (hTerm.add hProd).add hYself
    rw [← hMiddle] at hC
    change v = 3 * β * γ⁻¹ * y at hv
    have hZero : -(v * β⁻¹ ^ 3) + 3 * y * β⁻¹ ^ 2 * γ⁻¹ = 0 := by
      rw [hv]
      have he : β * β⁻¹ ^ 3 = β⁻¹ ^ 2 := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
      linear_combination -3 * γ⁻¹ * y * he
    rw [hZero, zero_add] at hC
    exact mul_ne_zero hM hy₁ (hDL.symm.trans hC.coeff)
  · have hTerm : LaurentTermAt (-((Y 0 + Y 2) * W 0)) d 0 := by
      have h := (hCY.mul hW₀).neg
      change LaurentTermAt (-((Y 0 + Y 2) * W 0)) (b + -3 * s) (-(v * β⁻¹ ^ 3)) at h
      exact h.earlier (by dsimp only [d]; omega)
    have hC := (hTerm.add hProd).add hYself
    rw [← hMiddle, zero_add, add_zero] at hC
    have hEqM : A (2 * m) * y₁ = 3 * y * β⁻¹ ^ 2 * γ⁻¹ := hDL.symm.trans hC.coeff
    have hX0 : LaurentTermAt (X 0 * W 0) (-s) (x * β⁻¹ ^ 3) := by
      convert hX₀.mul hW₀ using 1
      omega
    have hX1 : LaurentTermAt (X 1 * W 1) (-3 * m) (x₁ * γ⁻¹ ^ 3) := by
      simpa only [zero_add] using hX₁.mul hW₁
    have hEnd : LaurentTermAt (D (D (X 0))) (-3 * m) (-(x₁ * γ⁻¹ ^ 3)) := by
      rw [hFX 0]
      change LaurentTermAt (-2 * X 0 * W 0 - X 1 * W 1 + E 0) _ _
      rw [mul_assoc (-2 : K⸨X⸩)]
      simpa only [zero_sub, add_zero] using (((hX0.neg_two_mul).earlier (by omega : -3 * m < -s)).sub hX1).add
        ((hE 0).earlier (by omega))
    have hEqS : A (2 * s) * x = -(x₁ * γ⁻¹ ^ 3) := by
      have h := monomial_time_laurent_acceleration_coeff (k := k) N a (X 0) (2 * s)
      change (D (D (X 0))).coeff (2 * s - 2 * N) = A (2 * s) * (X 0).coeff (2 * s) at h
      rw [hX₀.coeff, show 2 * s - 2 * N = -3 * m by omega] at h
      exact h.symm.trans hEnd.coeff
    have hQ₁ : A (2 * m) * (β ^ 2 * y₁) = 3 * y * γ⁻¹ := by
      have hInv : β ^ 2 * β⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
      linear_combination β ^ 2 * hEqM + 3 * y * γ⁻¹ * hInv
    have hQ₂ : A (2 * s) * (β ^ 2 * y₁) = -(y * γ⁻¹) := by
      have hInv : γ⁻¹ ^ 3 * γ ^ 2 = γ⁻¹ := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ, one_pow, mul_one]
      linear_combination y * y₁ * hEqS - A (2 * s) * y₁ * hS - y * γ⁻¹ ^ 3 * hS₁ - y * hInv
    have hCancel : (A (2 * m) + 3 * A (2 * s)) * (β ^ 2 * y₁) = 0 := by
      linear_combination hQ₁ + 3 * hQ₂
    have hSum : A (2 * m) + 3 * A (2 * s) = a ^ 2 * (((2 * m * (2 * m - N) + 3 * (2 * s * (2 * s - N)) : ℤ) : K)) := by
      dsimp only [A]
      push_cast
      ring
    have hNZ : A (2 * m) + 3 * A (2 * s) ≠ 0 := by
      rw [hSum]
      apply mul_ne_zero (pow_ne_zero 2 ha)
      apply Int.cast_ne_zero.mpr
      have hSm : 2 * s < N := by omega
      have hLM := mul_neg_of_pos_of_neg (show (0 : ℤ) < 2 * m by omega) (show 2 * m - N < 0 by omega)
      have hLS := mul_neg_of_pos_of_neg (show (0 : ℤ) < 2 * s by omega) (show 2 * s - N < 0 by omega)
      exact (show 2 * m * (2 * m - N) + 3 * (2 * s * (2 * s - N)) < 0 by omega).ne
    exact (mul_ne_zero hNZ (mul_ne_zero (pow_ne_zero 2 hβ) hy₁)) hCancel

end

end SaariVerification
