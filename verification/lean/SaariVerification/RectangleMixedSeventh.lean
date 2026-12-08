import SaariVerification.RectangleMixedVelocitySupport
import SaariVerification.RectangleCoefficientDegree
import SaariVerification.RectangleCoefficientTimeScaling
import SaariVerification.RectangleReflectionModes

namespace SaariVerification.NewtonianTrajectory

open MvPolynomial RectangleCoefficientState RectangleCoefficientScalars

variable {K : Type*} [Field K]

private noncomputable def mixedSubstitution (ρ : K) : Fin 4 → MvPolynomial (Fin 3) K :=
  ![X 0, C ρ * X 0, X 1, X 2]

noncomputable def rectangleMixedInertia (a b d ρ : K) (n : ℕ) : MvPolynomial (Fin 3) K :=
  eval₂Hom C (mixedSubstitution ρ) (rectangleInertiaPolynomial a b d n)

theorem eval_rectangleMixedInertia (a b d ρ : K) (n : ℕ) (v : Fin 3 → K) :
    eval v (rectangleMixedInertia a b d ρ n) =
      eval (![v 0, ρ * v 0, v 1, v 2] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) := by
  rw [rectangleMixedInertia, map_eval₂Hom]
  have hc : (eval v).comp (C : K →+* MvPolynomial (Fin 3) K) = RingHom.id K := RingHom.ext fun r => eval_C r
  rw [hc]
  have hV : (fun i => eval v (mixedSubstitution ρ i)) = (![v 0, ρ * v 0, v 1, v 2] : Fin 4 → K) := by
    funext i
    fin_cases i <;> simp [mixedSubstitution]
  exact congrArg (fun w : Fin 4 → K => eval₂Hom (RingHom.id K) w (rectangleInertiaPolynomial a b d n)) hV

private theorem rectX_totalDegree (a : K) (i : Fin 4) :
    (rectangleX (C a : MvPolynomial (Fin 3) K) i).totalDegree = 0 := by
  fin_cases i <;> simp [rectangleX, totalDegree_neg]

private theorem rectY_totalDegree (b : K) (i : Fin 4) :
    (rectangleY (C b : MvPolynomial (Fin 3) K) i).totalDegree = 0 := by
  fin_cases i <;> simp [rectangleY, totalDegree_neg]

private theorem rectSign_totalDegree (i : Fin 4) : (rectangleSign i : MvPolynomial (Fin 3) K).totalDegree = 0 := by
  fin_cases i <;> simp [rectangleSign, totalDegree_neg]

private theorem mixedSubstitution_totalDegree (ρ : K) (i : Fin 4) : (mixedSubstitution ρ i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [mixedSubstitution]
  exact (totalDegree_mul _ _).trans (by simp)

set_option maxHeartbeats 1200000 in
theorem rectangleMixedInertia_totalDegree (a b d ρ : K) (n : ℕ) (hn : 3 ≤ n) :
    (rectangleMixedInertia a b d ρ n).totalDegree ≤ n - 2 := by
  let f := eval₂Hom (C : K →+* MvPolynomial (Fin 3) K) (mixedSubstitution ρ)
  let x := rectangleInitialPosition (C a : MvPolynomial (Fin 4) K) (C b)
  let v := rectangleInitialVelocity (C a : MvPolynomial (Fin 4) K) (C b) (X 0) (X 1) (X 2) (X 3)
  let m := mixedSubstitution ρ
  let y := rectangleInitialPosition (C a : MvPolynomial (Fin 3) K) (C b)
  let w := rectangleInitialVelocity (C a : MvPolynomial (Fin 3) K) (C b) (m 0) (m 1) (m 2) (m 3)
  let c := ofDistances (fun i j => rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j))
  have hX : (fun j i => f (x j i)) = y := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [f, x, y, rectangleInitialPosition, rectangleX, rectangleY]
  have hV : (fun j i => f (v j i)) = w := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [f, v, w, m, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign]
  have hC : (c.map (C : K →+* MvPolynomial (Fin 4) K)).map f = c.map C := by
    cases c
    simp only [RectangleCoefficientScalars.map, f, eval₂Hom_C]
  change (f ((computeTable x v (c.map C) n).toState.inertiaCoefficient n)).totalDegree ≤ _
  rw [computeTable_toState, inertiaCoefficient_map, compute_map, hX, hV, hC]
  refine inertiaCoefficient_compute_totalDegree_le y w c ?_ ?_ n hn
  · intro j i
    fin_cases j
    · exact rectX_totalDegree a i
    · exact rectY_totalDegree b i
  · intro j i
    fin_cases j
    · change (m 0 * rectangleY (C b) i + m 2 * rectangleSign i).totalDegree ≤ 1
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans (by rw [rectY_totalDegree, add_zero]; exact mixedSubstitution_totalDegree ρ 0)
      · exact (totalDegree_mul _ _).trans (by rw [rectSign_totalDegree, add_zero]; exact mixedSubstitution_totalDegree ρ 2)
    · change (m 1 * rectangleX (C a) i + m 3 * rectangleSign i).totalDegree ≤ 1
      apply (totalDegree_add _ _).trans
      apply max_le
      · exact (totalDegree_mul _ _).trans (by rw [rectX_totalDegree, add_zero]; exact mixedSubstitution_totalDegree ρ 1)
      · exact (totalDegree_mul _ _).trans (by rw [rectSign_totalDegree, add_zero]; exact mixedSubstitution_totalDegree ρ 3)

theorem eval_rectangleInertiaPolynomial_timeReversal (a b d B C₀ P Q : K) (n : ℕ) :
    eval (![-B, -C₀, -P, -Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) =
      (-1) ^ n * eval (![B, C₀, P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) := by
  let x := rectangleInitialPosition a b
  let v := rectangleInitialVelocity a b B C₀ P Q
  let c := ofDistances (fun i j => rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j))
  have hV : rectangleInitialVelocity a b (-B) (-C₀) (-P) (-Q) = fun j i => (-1 : K) * v j i := by
    funext j i
    fin_cases j <;> simp [v, rectangleInitialVelocity] <;> ring
  have hC : scalarsWithForce c ((-1 : K) ^ 2) = c := by cases c; simp [scalarsWithForce]
  rw [eval_rectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
  change (compute x (rectangleInitialVelocity a b (-B) (-C₀) (-P) (-Q)) c n).inertiaCoefficient n =
    (-1) ^ n * (compute x v c n).inertiaCoefficient n
  rw [hV]
  simpa only [hC] using inertiaCoefficient_compute_timeScale (-1 : K) x v c n

variable [CharZero K]

/-- After imposing the mixed ratio `C = ρ * B`, the seventh test divided
by `B P Q` is a linear polynomial in the three squared modes. -/
theorem rectangle_mixed_seventh_row (a b d ρ : K) :
    ∃ L A₀ A₁ A₂ : K, ∀ B P Q : K,
      eval (![B, ρ * B, P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d 7) =
        B * P * Q * (L + A₀ * B ^ 2 + A₁ * P ^ 2 + A₂ * Q ^ 2) := by
  let F := rectangleMixedInertia a b d ρ 7
  have hf (v : Fin 3 → K) : eval v F =
      eval (![v 0, ρ * v 0, v 1, v 2] : Fin 4 → K) (rectangleInertiaPolynomial a b d 7) :=
    eval_rectangleMixedInertia a b d ρ 7 v
  have hx : scalePolynomialVariables ![-1, 1, -1] F = F := by
    apply MvPolynomial.funext
    intro v
    simp only [eval_scalePolynomialVariables, hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_one_mul, one_mul, mul_neg]
    exact (eval_rectangleInertiaPolynomial_reflections a b d (v 0) (ρ * v 0) (v 1) (v 2) 7).1
  have hy : scalePolynomialVariables ![-1, -1, 1] F = F := by
    apply MvPolynomial.funext
    intro v
    simp only [eval_scalePolynomialVariables, hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_one_mul, one_mul, mul_neg]
    exact (eval_rectangleInertiaPolynomial_reflections a b d (v 0) (ρ * v 0) (v 1) (v 2) 7).2
  have ht : scalePolynomialVariables ![-1, -1, -1] F = -F := by
    apply MvPolynomial.funext
    intro v
    simp only [eval_scalePolynomialVariables, map_neg, hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_one_mul, mul_neg]
    have hOdd : (-1 : K) ^ (7 : ℕ) = -1 := (show Odd (7 : ℕ) by decide).neg_one_pow
    simpa only [hOdd, neg_one_mul] using eval_rectangleInertiaPolynomial_timeReversal a b d (v 0) (ρ * v 0) (v 1) (v 2) 7
  obtain ⟨L, A₀, A₁, A₂, h⟩ := exists_mixed_velocity_linear_row F (rectangleMixedInertia_totalDegree a b d ρ 7 (by decide)) hx hy ht
  refine ⟨L, A₀, A₁, A₂, fun B P Q => ?_⟩
  simpa only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h B P Q

end SaariVerification.NewtonianTrajectory
