import SaariVerification.FiniteTransverseTriangleResonance

namespace SaariVerification

open scoped BigOperators

set_option maxHeartbeats 5900000 in
/-- The force resonance also determines the circular columns. In the
proportional profile one column is a multiple of the other. In the
independent profiles the relative minus column is proportional to the
cyclic products of the three edge weights and their differences. -/
theorem transverse_triangle_resonant_profile_columns {K : Type*}
    [Field K] [CharZero K] (z x y : Fin 3 → K) (hz : ∀ i, z i ≠ 0)
    (hZ : ∑ i, z i = 0) (hX : ∑ i, x i = 0) (hY : ∑ i, y i = 0)
    (hSquare : ∀ i, (z i)⁻¹ ^ 2 = x i * y i) :
    let k (i : Fin 3) := z i ^ 3
    let force (u : Fin 3 → K) (i : Fin 3) :=
      -2 * k i * u i + k (i + 1) * u (i + 1) + k (i + 2) * u (i + 2)
    let correction (i : Fin 3) := 2 * k i * (y i * force x i - x i * force y i) / y i
    let W (i : Fin 3) := k i * (k (i + 1) - k (i + 2))
    let q := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
    let s := z 0 * z 1 * z 2
    (∀ i, correction i = correction 0) →
    q = 0 ∨
      (q ^ 3 + 8 * s ^ 2 = 0 ∧ ∃ μ, ∀ i, y i = μ * x i) ∨
      (q ^ 6 + 8 * q ^ 3 * s ^ 2 + 9 * s ^ 4 = 0 ∧
        (∀ i, W i ≠ 0) ∧ ∀ i, y i / y 0 = W i / W 0) := by
  intro k force correction W q s hCorrection
  have hProduct (i : Fin 3) : x i * y i ≠ 0 :=
    (hSquare i).symm.trans_ne (pow_ne_zero 2 (inv_ne_zero (hz i)))
  have hx (i : Fin 3) : x i ≠ 0 := left_ne_zero_of_mul (hProduct i)
  have hy (i : Fin 3) : y i ≠ 0 := right_ne_zero_of_mul (hProduct i)
  let wedge := y 0 * x 1 - x 0 * y 1
  have hRel (i : Fin 3) : (2 * wedge) * W i = correction 0 * y i :=
    triangle_resonance_weight_relation k x y hy hX hY hCorrection i
  have hSumX := hX
  have hSumY := hY
  have hSumZ := hZ
  simp only [Fin.sum_univ_three] at hSumX hSumY hSumZ
  by_cases hWedge : wedge = 0
  · let μ := y 0 / x 0
    have hy₀ : y 0 = μ * x 0 := (div_mul_cancel₀ _ (hx 0)).symm
    have hy₁ : y 1 = μ * x 1 := by
      apply mul_left_cancel₀ (hx 0)
      have h := sub_eq_zero.mp hWedge
      rw [hy₀] at h
      linear_combination -h
    have hy₂ : y 2 = μ * x 2 := by
      linear_combination hSumY - μ * hSumX - hy₀ - hy₁
    have hy' (i : Fin 3) : y i = μ * x i := by
      fin_cases i
      · exact hy₀
      · exact hy₁
      · exact hy₂
    have hSq (i : Fin 3) : (z i)⁻¹ ^ 2 = μ * x i ^ 2 := by rw [hSquare, hy']; ring
    exact (transverse_triangle_proportional_reciprocal_profile (z 0) (z 1) (z 2)
      (x 0) (x 1) (x 2) μ (hz 0) (hz 1) (hz 2) hSumZ hSumX
      (hSq 0) (hSq 1) (hSq 2)).imp id (fun h => Or.inl ⟨h, μ, hy'⟩)
  let a := 2 * wedge
  let e := correction 0
  have ha : a ≠ 0 := mul_ne_zero two_ne_zero hWedge
  by_cases hq : q = 0
  · exact Or.inl hq
  have he : e ≠ 0 := by
    intro he
    have hEqual (i : Fin 3) : k (i + 1) = k (i + 2) := by
      have h : a * (k i * (k (i + 1) - k (i + 2))) = e * y i := hRel i
      rw [he, zero_mul] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).resolve_left
        (pow_ne_zero _ (hz i)))
    have h₀ : z 1 ^ 3 = z 2 ^ 3 := hEqual 0
    have h₁ : z 2 ^ 3 = z 0 ^ 3 := hEqual 1
    have hCube : z 0 ^ 3 + z 1 ^ 3 + z 2 ^ 3 = 3 * s := by
      dsimp only [s]
      linear_combination (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - z 0 * z 1 - z 1 * z 2 - z 2 * z 0) * hSumZ
    rw [h₀, h₁] at hCube
    have hS : z 0 ^ 3 = s := sub_eq_zero.mp ((mul_eq_zero.mp
      (show 3 * (z 0 ^ 3 - s) = 0 by linear_combination hCube)).resolve_left (by norm_num))
    have hEuler : z 0 ^ 3 + q * z 0 - s = 0 := by
      dsimp only [q, s]
      linear_combination z 0 ^ 2 * hSumZ
    rw [hS] at hEuler
    exact hq ((mul_eq_zero.mp (show q * z 0 = 0 by linear_combination hEuler)).resolve_right (hz 0))
  have hProductForm (i : Fin 3) : x i * (z i ^ 5 * (k (i + 1) - k (i + 2))) = e / a := by
    apply (eq_div_iff ha).mpr
    have hUnit : z i ^ 2 * (z i)⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ (hz i), one_pow]
    have h : a * (k i * (k (i + 1) - k (i + 2))) = e * y i := hRel i
    calc
      _ = z i ^ 2 * x i * (a * (k i * (k (i + 1) - k (i + 2)))) := by dsimp only [k]; ring
      _ = e * (z i ^ 2 * (x i * y i)) := by rw [h]; ring
      _ = e := by rw [← hSquare i, hUnit, mul_one]
  have hPolynomial := transverse_triangle_independent_reciprocal_profile (z 0) (z 1) (z 2)
    (x 0) (x 1) (x 2) (e / a) (hz 0) (hz 1) (hz 2) (hx 1) (hx 2) hSumZ hSumX
    (hProductForm 0) (hProductForm 1) (hProductForm 2)
  have hW (i : Fin 3) : W i ≠ 0 := by
    intro hi
    have h : a * W i = e * y i := hRel i
    rw [hi, mul_zero] at h
    exact mul_ne_zero he (hy i) h.symm
  refine Or.inr (Or.inr ⟨hPolynomial.resolve_left hq, hW, fun i => ?_⟩)
  apply (div_eq_div_iff (hy 0) (hW 0)).mpr
  apply mul_left_cancel₀ he
  have h₁ : a * W i = e * y i := hRel i
  have h₀ : a * W 0 = e * y 0 := hRel 0
  linear_combination -(W 0) * h₁ + W i * h₀

end SaariVerification
