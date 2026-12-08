import SaariVerification.RectangleVelocityReduction
import SaariVerification.ReflectedShapeVelocity
import SaariVerification.NewtonianTaylorInertiaTests

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators
open MvPolynomial

noncomputable section

theorem rectangle_cartesian_distances {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : Fin 4 × Fin 4) :
    newtonDistance (rectangleX a) (rectangleY b) e.1 e.2 =
      rectangleReciprocal (2 * a) (2 * b) (2 * Real.sqrt (a ^ 2 + b ^ 2)) e := by
  let g := Real.sqrt (a ^ 2 + b ^ 2)
  have hg : g ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let d := rectangleReciprocal (2 * a) (2 * b) (2 * g)
  have hd₀ (e' : Fin 4 × Fin 4) : 0 ≤ d e' := by
    obtain ⟨i, j⟩ := e'
    fin_cases i <;> fin_cases j <;> simp [d, rectangleReciprocal] <;> positivity
  have he : squaredDistance (rectangleX a e.1, rectangleY b e.1)
      (rectangleX a e.2, rectangleY b e.2) = (d e) ^ 2 := by
    obtain ⟨i, j⟩ := e
    fin_cases i <;> fin_cases j <;> simp [squaredDistance, rectangleX, rectangleY, d, rectangleReciprocal] <;>
      nlinarith only [hg]
  change Real.sqrt (squaredDistance (rectangleX a e.1, rectangleY b e.1)
    (rectangleX a e.2, rectangleY b e.2)) = d e
  rw [he, Real.sqrt_sq (hd₀ e)]

theorem rectangle_cartesian_distinct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i j : Fin 4, i ≠ j →
      (rectangleX a i, rectangleY b i) ≠ (rectangleX a j, rectangleY b j) := by
  intro i j hij h
  have he : newtonDistance (rectangleX a) (rectangleY b) i j = 0 := by
    unfold newtonDistance
    rw [h]
    simp [squaredDistance]
  rw [rectangle_cartesian_distances ha hb (i, j)] at he
  have hg : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal, ha.ne', hb.ne', hg.ne'] at he hij

private theorem rectangle_cartesian_reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : Fin 4 × Fin 4) :
    (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ) =
      rectangleReciprocal (2 * (a : ℂ))⁻¹ (2 * (b : ℂ))⁻¹
        (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹ e := by
  rw [rectangle_cartesian_distances ha hb e]
  obtain ⟨i, j⟩ := e
  fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal]

/-- Each potential above the unit-inertia square value is attained
by actual centered nonsquare rectangle coordinates. -/
theorem exists_unit_rectangle_at_potential {U : ℝ} (hU : rectanglePotential 1 < U) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
      (∑ k, rectangleX a k) = 0 ∧ (∑ k, rectangleY b k) = 0 ∧
      inertia (rectangleX a) (rectangleY b) = 1 ∧
      (∀ k l, k ≠ l → (rectangleX a k, rectangleY b k) ≠ (rectangleX a l, rectangleY b l)) ∧
      newtonPotential (rectangleX a) (rectangleY b) = U := by
  obtain ⟨t, ht, ht₁, hPot⟩ := nonsquare_rectangle_at_potential hU
  obtain ⟨a, b, ha, hb, hRatio, hMoment, hValue⟩ := rectangle_half_sides ht
  have hab : a ≠ b := by
    rw [hRatio]
    exact (mul_lt_of_lt_one_left ha ht₁).ne'
  have hX : (∑ k, rectangleX a k) = 0 := by simp [Fin.sum_univ_four, rectangleX]
  have hY : (∑ k, rectangleY b k) = 0 := by simp [Fin.sum_univ_four, rectangleY]
  have hI : inertia (rectangleX a) (rectangleY b) = 1 := by
    simp only [inertia, Fin.sum_univ_four, rectangleX, rectangleY]
    change ((a ^ 2 + b ^ 2) + ((-a) ^ 2 + b ^ 2) + ((-a) ^ 2 + (-b) ^ 2) + (a ^ 2 + (-b) ^ 2)) = 1
    linear_combination hMoment
  have hd : Real.sqrt (a ^ 2 + b ^ 2) = 1 / 2 := by
    have hSq := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (1 / 2 : ℝ))).mp
    nlinarith only [hSq, hMoment]
  refine ⟨a, b, ha, hb, hab, hX, hY, hI, rectangle_cartesian_distinct ha hb, ?_⟩
  have hV : newtonPotential (rectangleX a) (rectangleY b) =
      2 / (2 * a) + 2 / (2 * b) + 2 := by
    unfold newtonPotential
    simp_rw [fun i j : Fin 4 => rectangle_cartesian_distances ha hb (i, j), hd]
    simp [Fin.sum_univ_four, rectangleReciprocal]
    ring
  exact hV.trans (hValue.trans hPot)

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.phaseIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6500000 in
/-- A nonsquare real rectangle in the reduced shape closure supplies the
four complex velocity variables of the rectangle computation, with the
virial kinetic level and the original force multiplier. -/
theorem reducedShape_rectangle_velocity_modes_of_orientation
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hσ : σ ^ 2 = 1)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((σ * rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ B C P Q : ℂ,
      let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
      let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
      (∑ k, (u k ^ 2 + v k ^ 2)) = (q.potential t₀ : ℂ) ∧
      ∀ n < 58, aeval (realShapeVelocityPhaseValue (rectangleX a) (rectangleY b) u v 1)
        (lieJet scaledPhaseVectorField
          (scaledPotentialObservable (2 * (q.potential t₀ : ℂ))) n) = 0 := by
  let U := (q.potential t₀ : ℂ)
  obtain ⟨v, hC, hRad, hK, hJet⟩ :=
    q.reducedShape_exists_oriented_real_shape_velocity ho hc hcenter hij ht₀ hI ev
      (rectangleX a) (rectangleY b) σ hσ
      (rectangle_cartesian_distinct ha hb) hx hy hw
  have hX (k : Fin 4) : ((rectangleX a k : ℝ) : ℂ) = rectangleX (a : ℂ) k := by
    fin_cases k <;> simp [rectangleX]
  have hY (k : Fin 4) : ((rectangleY b k : ℝ) : ℂ) = rectangleY (b : ℂ) k := by
    fin_cases k <;> simp [rectangleY]
  simp_rw [hX, hY] at hRad
  let S := realShapeVelocityPhaseValue (rectangleX a) (rectangleY b) (fun i => v (0, i))
    (fun i => v (1, i)) 1
  have hFirst := hJet 1 (by decide)
  change aeval S (lieJet scaledPhaseVectorField (scaledPotentialObservable (2 * U)) 1) = 0 at hFirst
  rw [aeval_first_potential_lieJet] at hFirst
  simp only [S, realShapeVelocityPhaseValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons] at hFirst
  have hForce : (∑ k, ∑ l, -((rectangleX (a : ℂ) k - rectangleX (a : ℂ) l) *
        (v (0, k) - v (0, l)) + (rectangleY (b : ℂ) k - rectangleY (b : ℂ) l) *
        (v (1, k) - v (1, l))) *
      (rectangleReciprocal (2 * (a : ℂ))⁻¹ (2 * (b : ℂ))⁻¹
        (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ))⁻¹ (k, l)) ^ 3) = 0 := by
    simp_rw [hX, hY] at hFirst
    convert hFirst using 1
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [← rectangle_cartesian_reciprocal ha hb (k, l)]
    rfl
  have hDistinct : ((2 * (a : ℂ))⁻¹) ^ 3 ≠ ((2 * (b : ℂ))⁻¹) ^ 3 := by
    intro h
    have hr : ((2 * a)⁻¹) ^ 3 = ((2 * b)⁻¹) ^ 3 := by exact_mod_cast h
    have hh := (Odd.pow_injective (R := ℝ) (n := 3) (by decide)) hr
    exact hab (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (inv_injective hh))
  obtain ⟨B, C, P, Q, hMode⟩ := rectangle_velocity_has_four_modes
    (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hb.ne') hDistinct v hC hRad hForce
  refine ⟨B, C, P, Q, ?_, ?_⟩
  · simpa only [kineticForm, kineticFormOver, map_sum, map_add, map_pow, aeval_X,
      fun k => (hMode k).1, fun k => (hMode k).2] using hK
  · intro n hn
    have hPlus : (fun k => v (0, k)) = fun k => B * rectangleY (b : ℂ) k + P * rectangleSign k :=
      funext (fun k => (hMode k).1)
    have hMinus : (fun k => v (1, k)) = fun k => C * rectangleX (a : ℂ) k + Q * rectangleSign k :=
      funext (fun k => (hMode k).2)
    simpa only [hPlus, hMinus] using hJet n hn

theorem reducedShape_rectangle_velocity_modes
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ B C P Q : ℂ,
      let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
      let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
      (∑ k, (u k ^ 2 + v k ^ 2)) = (q.potential t₀ : ℂ) ∧
      ∀ n < 58, aeval (realShapeVelocityPhaseValue (rectangleX a) (rectangleY b) u v 1)
        (lieJet scaledPhaseVectorField
          (scaledPotentialObservable (2 * (q.potential t₀ : ℂ))) n) = 0 :=
  q.reducedShape_rectangle_velocity_modes_of_orientation ho hc hcenter hij ht₀ hI ev a b 1 ha hb hab (by norm_num) hx
    (fun k => by simpa only [one_mul] using hy k) hw

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 7500000 in
/-- A real nonsquare rectangle in the orbit shape closure gives the four
velocity modes and vanishing Taylor inertia coefficients through order 59. -/
theorem reducedShape_rectangle_inertia_tests_of_orientation
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hσ : σ ^ 2 = 1)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((σ * rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ B C P Q : ℂ,
      let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
      let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
      let s := realShapeVelocityPhaseValue (rectangleX a) (rectangleY b) u v 1
      let T := polynomialTaylorFlow scaledPhaseVectorField s
      let X (i : Fin 4) := T (some (.inl (0, i)))
      let Y (i : Fin 4) := T (some (.inl (1, i)))
      ∀ n, 0 < n → n ≤ 59 → PowerSeries.coeff ℂ n (∑ i, (X i ^ 2 + Y i ^ 2)) = 0 := by
  obtain ⟨B, C, P, Q, hK, hJet⟩ :=
    q.reducedShape_rectangle_velocity_modes_of_orientation ho hc hcenter hij ht₀ hI ev a b σ ha hb hab hσ hx hy hw
  let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
  let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
  have hR : ∑ i : Fin 4, (((rectangleX a i : ℝ) : ℂ) * u i + ((rectangleY b i : ℝ) : ℂ) * v i) = 0 := by
    simp [Fin.sum_univ_four, rectangleX, rectangleY, rectangleSign, u, v]
    ring
  exact ⟨B, C, P, Q, realShapeTaylor_inertia_coeff_zero (rectangleX a) (rectangleY b) u v
    (q.potential t₀ : ℂ) (rectangle_cartesian_distinct ha hb) hR hK 57 (fun n hn => hJet n (by omega))⟩

theorem reducedShape_rectangle_inertia_tests
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ B C P Q : ℂ,
      let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
      let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
      let s := realShapeVelocityPhaseValue (rectangleX a) (rectangleY b) u v 1
      let T := polynomialTaylorFlow scaledPhaseVectorField s
      let X (i : Fin 4) := T (some (.inl (0, i)))
      let Y (i : Fin 4) := T (some (.inl (1, i)))
      ∀ n, 0 < n → n ≤ 59 → PowerSeries.coeff ℂ n (∑ i, (X i ^ 2 + Y i ^ 2)) = 0 :=
  q.reducedShape_rectangle_inertia_tests_of_orientation ho hc hcenter hij ht₀ hI ev a b 1 ha hb hab (by norm_num) hx
    (fun k => by simpa only [one_mul] using hy k) hw

end

end SaariVerification.NewtonianTrajectory
