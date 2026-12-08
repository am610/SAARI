import SaariVerification.InfinityStarPositiveTriangle
import SaariVerification.FiniteTriangleHorizontal
import Mathlib.Data.Fin.Tuple.Sort

namespace SaariVerification

open scoped BigOperators

private noncomputable def lineForceTerm (u : ℝ) : ℝ := u / |u| ^ 3

private theorem lineForceTerm_neg (u : ℝ) : lineForceTerm (-u) = -lineForceTerm u := by
  simp only [lineForceTerm, abs_neg, neg_div]

private theorem lineForceTerm_posArgument {u : ℝ} (hu : 0 < u) :
    lineForceTerm u = (u ^ 2)⁻¹ := by
  rw [lineForceTerm, abs_of_pos hu]
  field_simp [hu.ne']
  ring

private theorem sorted_collinear_triangle_center_zero
    (x : Fin 3 → ℝ) (hx : StrictMono x) (hCenter : ∑ i, x i = 0)
    (eigen : ℝ) (hForce : ∀ i, (∑ j, lineForceTerm (x j - x i)) = eigen * x i) :
    x 1 = 0 := by
  let a := x 1 - x 0
  let b := x 2 - x 1
  have ha : 0 < a := sub_pos.mpr (hx (by decide))
  have hb : 0 < b := sub_pos.mpr (hx (by decide))
  have hab : x 2 - x 0 = a + b := by unfold a b; ring
  have hA : lineForceTerm a = (a ^ 2)⁻¹ := lineForceTerm_posArgument ha
  have hB : lineForceTerm b = (b ^ 2)⁻¹ := lineForceTerm_posArgument hb
  have hAB : lineForceTerm (a + b) = ((a + b) ^ 2)⁻¹ := lineForceTerm_posArgument (add_pos ha hb)
  have hZero : lineForceTerm 0 = 0 := by simp [lineForceTerm]
  have h₀ : (a ^ 2)⁻¹ + ((a + b) ^ 2)⁻¹ = eigen * x 0 := by
    have h := hForce 0
    rw [Fin.sum_univ_three, sub_self, hZero, zero_add, hab] at h
    change lineForceTerm a + lineForceTerm (a + b) = _ at h
    rwa [hA, hAB] at h
  have h₁ : -(a ^ 2)⁻¹ + (b ^ 2)⁻¹ = eigen * x 1 := by
    have h := hForce 1
    rw [Fin.sum_univ_three, sub_self, hZero, add_zero, show x 0 - x 1 = -a by unfold a; ring] at h
    change lineForceTerm (-a) + lineForceTerm b = _ at h
    rwa [lineForceTerm_neg, hA, hB] at h
  have h₂ : -((a + b) ^ 2)⁻¹ - (b ^ 2)⁻¹ = eigen * x 2 := by
    have h := hForce 2
    rw [Fin.sum_univ_three, sub_self, hZero, add_zero,
      show x 0 - x 2 = -(a + b) by rw [← hab]; ring,
      show x 1 - x 2 = -b by unfold b; ring,
      lineForceTerm_neg, lineForceTerm_neg, hAB, hB] at h
    simpa only [sub_eq_add_neg] using h
  have hNeg : x 0 < 0 := by
    have h01 := hx (show (0 : Fin 3) < 1 by decide)
    have h02 := hx (show (0 : Fin 3) < 2 by decide)
    rw [Fin.sum_univ_three] at hCenter
    linarith
  have hEigen : eigen < 0 := by
    have hPos : 0 < (a ^ 2)⁻¹ + ((a + b) ^ 2)⁻¹ := by positivity
    exact neg_of_mul_pos_left (h₀ ▸ hPos) hNeg.le
  have hMain : eigen * (a - b) = 3 * ((b ^ 2)⁻¹ - (a ^ 2)⁻¹) := by
    unfold a b
    linear_combination h₀ + h₂ - 2 * h₁
  have he : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have hLeft := mul_pos_of_neg_of_neg hEigen (sub_neg.mpr h)
      have hRight := (inv_lt_inv₀ (pow_pos hb 2) (pow_pos ha 2)).mpr (pow_lt_pow_left₀ h ha.le (by decide : 2 ≠ 0))
      rw [hMain] at hLeft
      exact (not_lt_of_ge (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3) (sub_neg.mpr hRight)).le hLeft).elim
    · exact h
    · have hLeft := mul_neg_of_neg_of_pos hEigen (sub_pos.mpr h)
      have hRight := (inv_lt_inv₀ (pow_pos ha 2) (pow_pos hb 2)).mpr (pow_lt_pow_left₀ h hb.le (by decide : 2 ≠ 0))
      rw [hMain] at hLeft
      exact (not_lt_of_ge (mul_pos (by norm_num : (0 : ℝ) < 3) (sub_pos.mpr hRight)).le hLeft).elim
  rw [Fin.sum_univ_three] at hCenter
  unfold a b at he
  linarith

/-- A real centered collinear three-body central configuration has a
body at its center. -/
theorem collinear_triangle_force_has_zero
    (x : Fin 3 → ℝ) (hx : Function.Injective x) (hCenter : ∑ i, x i = 0)
    (eigen : ℝ) (hForce : ∀ i, (∑ j, (x j - x i) / |x j - x i| ^ 3) = eigen * x i) :
    ∃ i, x i = 0 := by
  let p := Tuple.sort x
  let y := x ∘ p
  have hOrder : StrictMono y := fun i j hij =>
    lt_of_le_of_ne (Tuple.monotone_sort x hij.le) ((hx.comp p.injective).ne hij.ne)
  have hyCenter : ∑ i, y i = 0 := (Equiv.sum_comp p x).trans hCenter
  have hy (i : Fin 3) : (∑ j, lineForceTerm (y j - y i)) = eigen * y i := by
    exact (Equiv.sum_comp p (fun j => lineForceTerm (x j - x (p i)))).trans (hForce (p i))
  exact ⟨p 1, sorted_collinear_triangle_center_zero y hOrder hyCenter eigen hy⟩

set_option maxHeartbeats 5600000 in
/-- A triangle with positive limiting lengths and two centered force
eigenvectors of the same multiplier has equal weights if each entry
of the first column is nonzero. -/
theorem positive_triangle_common_eigenvalue_weights
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i) (x y : Fin 3 → K) (eigen : K)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (hx₀ : ∀ i, x i ≠ 0)
    (hSq : ∀ i, (algebraMap ℂ K (r i : ℂ)) ^ 2 = triangleEdgeProduct x y i)
    (hX : ∀ i, triangleWeightedForce (fun i => algebraMap ℂ K (((r i)⁻¹ ^ 3 : ℝ) : ℂ)) x i =
      eigen * x i)
    (hY : ∀ i, triangleWeightedForce (fun i => algebraMap ℂ K (((r i)⁻¹ ^ 3 : ℝ) : ℂ)) y i =
      eigen * y i) :
    (r 0)⁻¹ ^ 3 = (r 1)⁻¹ ^ 3 ∧ (r 1)⁻¹ ^ 3 = (r 2)⁻¹ ^ 3 := by
  have hIndex : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  let f : ℝ →+* K := (algebraMap ℂ K).comp Complex.ofRealHom
  let β := f ∘ r
  let w : Fin 3 → ℝ := fun i => (r i)⁻¹ ^ 3
  have hβ (i : Fin 3) : β i ≠ 0 := (map_ne_zero_iff f f.injective).mpr (hr i).ne'
  have heSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct x y i := hSq i
  let Δ := (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)
  by_cases hΔ : Δ ≠ 0
  · obtain ⟨h01, h12⟩ := triangle_force_weights_eq_of_independent_columns (f ∘ w) x y eigen hX hY hΔ
    exact ⟨f.injective h01, f.injective h12⟩
  exfalso
  have hΔ : Δ = 0 := not_ne_iff.mp hΔ
  have hXi := triangle_left_column_injective β x y hβ heSq
  have hx10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hXi.ne (by decide))
  let t := β 0 / (x 1 - x 0)
  have ht : t ≠ 0 := div_ne_zero (hβ 0) hx10
  have ht₀ : t * (x 1 - x 0) = β 0 := div_mul_cancel₀ _ hx10
  have hY10 : y 1 - y 0 = t ^ 2 * (x 1 - x 0) := by
    have h := heSq 0
    rw [triangleEdgeProduct_zero, ← ht₀] at h
    apply mul_left_cancel₀ hx10
    linear_combination -h
  have hY20 : y 2 - y 0 = t ^ 2 * (x 2 - x 0) := by
    unfold Δ at hΔ
    rw [hY10] at hΔ
    apply mul_left_cancel₀ hx10
    linear_combination hΔ
  have hY0 : y 0 = t ^ 2 * x 0 := by
    rw [Fin.sum_univ_three] at hx hy
    have h : (3 : K) * (y 0 - t ^ 2 * x 0) = 0 := by
      linear_combination hy - t ^ 2 * hx - hY10 - hY20
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  have hYall (i : Fin 3) : y i = t ^ 2 * x i := by
    rcases hIndex i with rfl | rfl | rfl
    · exact hY0
    · linear_combination hY10 + hY0
    · linear_combination hY20 + hY0
  let X := fun i => t * x i
  have hScaledCenter : ∑ i, X i = 0 := by
    simp only [X, ← Finset.mul_sum, hx, mul_zero]
  have hScaledSq (i : Fin 3) : β i ^ 2 = triangleEdgeProduct X X i := by
    have h := heSq i
    rcases hIndex i with rfl | rfl | rfl <;>
      simp only [triangleEdgeProduct_zero, triangleEdgeProduct_one, triangleEdgeProduct_two, hYall, X] at h ⊢ <;>
      linear_combination h
  have h02 : (X 2 - X 0) ^ 2 = (β 2) ^ 2 := by
    have h := hScaledSq 2
    rw [triangleEdgeProduct_two] at h
    linear_combination -h
  obtain ⟨v, hv⟩ : ∃ v : ℝ, f v = X 2 - X 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h02 with h | h
    · exact ⟨r 2, h.symm⟩
    · exact ⟨-r 2, by rw [map_neg]; exact h.symm⟩
  let d : Fin 3 → ℝ := ![0, r 0, v]
  have hd (i : Fin 3) : f (d i) = X i - X 0 := by
    rcases hIndex i with rfl | rfl | rfl
    · simp [d]
    · change β 0 = t * x 1 - t * x 0
      rw [← mul_sub, ht₀]
    · exact hv
  let z (i : Fin 3) := d i - (∑ j, d j) / 3
  have hZCenter : ∑ i, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hZ (i : Fin 3) : f (z i) = X i := by
    have hs : (∑ j, f (d j)) = -3 * X 0 := by
      simp only [hd, Finset.sum_sub_distrib, hScaledCenter, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [z, map_sub, map_div₀, map_sum, hd i, map_ofNat, hs]
    ring
  have hZInj : Function.Injective z := by
    intro a b h
    apply hXi
    apply mul_left_cancel₀ ht
    change X a = X b
    rw [← hZ, ← hZ, h]
  have hSqZ (i : Fin 3) : r i ^ 2 = triangleEdgeProduct z z i := by
    apply f.injective
    rw [map_pow, map_triangle_edge_product]
    have he : f ∘ z = X := funext hZ
    rw [he]
    exact hScaledSq i
  have hLine (i : Fin 3) :
      (∑ j, lineForceTerm (z j - z i)) = triangleWeightedForce w z i := by
    have h0 : |z 1 - z 0| = r 0 := by
      have h := hSqZ 0
      rw [triangleEdgeProduct_zero, ← pow_two] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h | h <;> simp [h, abs_of_pos (hr 0)]
    have h1 : |z 2 - z 1| = r 1 := by
      have h := hSqZ 1
      rw [triangleEdgeProduct_one, ← pow_two] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h | h <;> simp [h, abs_of_pos (hr 1)]
    have h2 : |z 0 - z 2| = r 2 := by
      have h := hSqZ 2
      rw [triangleEdgeProduct_two, ← pow_two] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with h | h <;> simp [h, abs_of_pos (hr 2)]
    have h0' : |z 0 - z 1| = r 0 := (abs_sub_comm _ _).trans h0
    have h1' : |z 1 - z 2| = r 1 := (abs_sub_comm _ _).trans h1
    have h2' : |z 2 - z 0| = r 2 := (abs_sub_comm _ _).trans h2
    rcases hIndex i with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, lineForceTerm, sub_self, zero_div, zero_add, add_zero,
        h0, h1, h2, h0', h1', h2', triangleWeightedForce, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, w, div_eq_mul_inv, inv_pow, zero_mul, add_comm]
  have hLift (i : Fin 3) : f (triangleWeightedForce w z i) = eigen * f (z i) := by
    have he : f ∘ z = X := funext hZ
    rw [map_triangle_weighted_force, he, hZ]
    have h : triangleWeightedForce (f ∘ w) x i = eigen * x i := hX i
    rcases hIndex i with rfl | rfl | rfl <;>
      simp only [triangleWeightedForce, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, X] at h ⊢ <;>
      linear_combination t * h
  have hZ₀ : f (z 0) ≠ 0 := by rw [hZ]; exact mul_ne_zero ht (hx₀ 0)
  let e : ℝ := triangleWeightedForce w z 0 / z 0
  have he : f e = eigen := by
    rw [map_div₀, hLift, mul_div_cancel_right₀ _ hZ₀]
  have hForce (i : Fin 3) : (∑ j, lineForceTerm (z j - z i)) = e * z i := by
    rw [hLine]
    apply f.injective
    rw [map_mul, he, hLift]
  obtain ⟨i, hi⟩ := collinear_triangle_force_has_zero z hZInj hZCenter e hForce
  have h := congrArg f hi
  rw [hZ, map_zero] at h
  exact mul_ne_zero ht (hx₀ i) h

end SaariVerification
