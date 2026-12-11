import SaariVerification.ReducedRectangleVelocity
import SaariVerification.RectangleCoefficientCorrectness
import SaariVerification.RectangleSymbolicInertia

namespace SaariVerification.NewtonianTrajectory

open scoped BigOperators PowerSeries
open RectangleCoefficientState RectangleCoefficientScalars

noncomputable section

variable {times : Set ℝ} (q : NewtonianTrajectory (Fin 4) times) [q.phaseIdeal.IsPrime]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6500000 in
/-- The rectangle in the orbit closure gives a complex common zero of
the inertia polynomials produced by the executable recurrence. -/
theorem reducedShape_rectangle_polynomial_tests_of_orientation
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hσ : σ ^ 2 = 1)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((σ * rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
      MvPolynomial.eval w (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n) = 0 := by
  obtain ⟨B, C, P, Q, hTest⟩ := q.reducedShape_rectangle_inertia_tests_of_orientation
    ho hc hcenter hij ht₀ hI ev a b σ ha hb hab hσ hx hy hw
  let w : Fin 4 → ℂ := ![B, C, P, Q]
  let u (i : Fin 4) := B * rectangleY (b : ℂ) i + P * rectangleSign i
  let v (i : Fin 4) := C * rectangleX (a : ℂ) i + Q * rectangleSign i
  refine ⟨w, fun n hn hn₀ => ?_⟩
  have hP : (fun j i => if j = (0 : Fin 2) then ((rectangleX a i : ℝ) : ℂ)
      else ((rectangleY b i : ℝ) : ℂ)) = rectangleInitialPosition (a : ℂ) (b : ℂ) := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun j i => if j = (0 : Fin 2) then u i else v i) =
      rectangleInitialVelocity (a : ℂ) (b : ℂ) (w 0) (w 1) (w 2) (w 3) := by
    funext j i
    fin_cases j <;> rfl
  have hR : (fun i j => (newtonDistance (rectangleX a) (rectangleY b) i j : ℂ)) =
      fun i j => rectangleReciprocal (2 * (a : ℂ)) (2 * (b : ℂ)) (2 * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ)) (i, j) := by
    funext i j
    rw [rectangle_cartesian_distances ha hb (i, j)]
    fin_cases i <;> fin_cases j <;> simp [rectangleReciprocal]
  have he := rectangleCoefficient_compute_correct (rectangleX a) (rectangleY b) u v
    (rectangle_cartesian_distinct ha hb) n
  dsimp only at he
  rw [hP, hV, hR] at he
  rw [eval_rectangleInertiaPolynomial, he]
  exact hTest n hn hn₀

theorem reducedShape_rectangle_polynomial_tests
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
      MvPolynomial.eval w (rectangleInertiaPolynomial (a : ℂ) (b : ℂ) (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) n) = 0 :=
  q.reducedShape_rectangle_polynomial_tests_of_orientation ho hc hcenter hij ht₀ hI ev a b 1 ha hb hab (by norm_num) hx
    (fun k => by simpa only [one_mul] using hy k) hw

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 6000000 in
/-- The nonsquare rectangle constraints reduce to the rational
aspect-ratio family used in the exact elimination. -/
theorem reducedShape_rationalRectangle_polynomial_tests_of_orientation
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hσ : σ ^ 2 = 1)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((σ * rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 := by
  obtain ⟨w, hTests⟩ := q.reducedShape_rectangle_polynomial_tests_of_orientation ho hc hcenter hij ht₀ hI ev a b σ ha hb hab hσ hx hy hw
  obtain ⟨t, s, ht, ht₁, hs, ha', hb', hd, hSquare⟩ := rectangle_rational_half_sides ha hb
  let scale := ((s : ℂ)⁻¹)
  let τ := (Real.sqrt s : ℂ) ^ 3
  have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hScale : scale ≠ 0 := inv_ne_zero hs₀
  have hτ : τ ^ 2 = scale⁻¹ ^ 3 := by
    have he : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
    dsimp only [scale, τ]
    rw [inv_inv, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, he]
  have hAa : scale * (a : ℂ) = 1 - (t : ℂ) ^ 2 := by
    have he : (a : ℂ) = (s : ℂ) * (1 - (t : ℂ) ^ 2) := by exact_mod_cast ha'
    rw [he, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  have hBb : scale * (b : ℂ) = 2 * (t : ℂ) := by
    have he : (b : ℂ) = (s : ℂ) * (2 * (t : ℂ)) := by exact_mod_cast hb'
    rw [he, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  have hDd : scale * (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = 1 + (t : ℂ) ^ 2 := by
    have he : (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) = (s : ℂ) * (1 + (t : ℂ) ^ 2) := by exact_mod_cast hd
    rw [he, ← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
  refine ⟨t, ht, ht₁, hSquare hab, rectangleSimilarVelocity scale τ w, fun n hn hn₀ => ?_⟩
  have he := eval_rectangleInertiaPolynomial_similarity (a : ℂ) (b : ℂ)
    (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) scale τ hScale hτ w n
  rw [hAa, hBb, hDd, hTests n hn hn₀, mul_zero] at he
  exact he

theorem reducedShape_rationalRectangle_polynomial_tests
    (ho : IsOpen times) (hc : IsPreconnected times) (hcenter : q.IsCentered)
    {i j : Fin 4} (hij : i ≠ j) {t₀ : ℝ} (ht₀ : t₀ ∈ times)
    (hI : ∀ t ∈ times, q.moment t = q.moment t₀)
    (ev : q.reducedShapeRing i j →ₐ[ℂ] ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : ∀ k, ev (q.shapeX i j k) = ((rectangleX a k : ℝ) : ℂ))
    (hy : ∀ k, ev (q.shapeY i j k) = ((rectangleY b k : ℝ) : ℂ))
    (hw : ∀ e : Fin 4 × Fin 4, ev (q.shapeReciprocal i j e) =
      (((newtonDistance (rectangleX a) (rectangleY b) e.1 e.2)⁻¹ : ℝ) : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ^ 2 + 2 * t - 1 ≠ 0 ∧
      ∃ w : Fin 4 → ℂ, ∀ n, 0 < n → n ≤ 59 →
        MvPolynomial.eval w (rationalRectangleInertiaPolynomial (t : ℂ) n) = 0 :=
  q.reducedShape_rationalRectangle_polynomial_tests_of_orientation ho hc hcenter hij ht₀ hI ev a b 1 ha hb hab (by norm_num) hx
    (fun k => by simpa only [one_mul] using hy k) hw

end

end SaariVerification.NewtonianTrajectory
