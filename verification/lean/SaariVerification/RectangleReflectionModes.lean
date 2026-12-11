import SaariVerification.RectangleAxisSwap

namespace SaariVerification.NewtonianTrajectory

open RectangleCoefficientState RectangleCoefficientScalars

/-- A reflection of either axis, accompanied by the induced corner relabeling,
keeps the rectangle fixed and changes the signs of its indicated velocity modes. -/
theorem eval_rectangleInertiaPolynomial_reflections {K : Type*} [Field K]
    (a b d B C P Q : K) (n : ℕ) :
    let F := rectangleInertiaPolynomial a b d n
    (MvPolynomial.eval (![-B, -C, P, -Q] : Fin 4 → K) F = MvPolynomial.eval (![B, C, P, Q] : Fin 4 → K) F) ∧
      (MvPolynomial.eval (![-B, -C, -P, Q] : Fin 4 → K) F = MvPolynomial.eval (![B, C, P, Q] : Fin 4 → K) F) := by
  intro F
  let e : Equiv.Perm (Fin 2) := Equiv.refl _
  let p : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  let s : Fin 2 → K := ![-1, 1]
  have hs (j : Fin 2) : s j ^ 2 = 1 := by fin_cases j <;> simp [s]
  have hFirst (a' b' B' C' P' Q' : K) :
      MvPolynomial.eval (![-B', -C', P', -Q'] : Fin 4 → K) (rectangleInertiaPolynomial a' b' d n) =
        MvPolynomial.eval (![B', C', P', Q'] : Fin 4 → K) (rectangleInertiaPolynomial a' b' d n) := by
    rw [eval_rectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
    let r' (i j : Fin 4) := rectangleReciprocal (2 * a') (2 * b') (2 * d) (i, j)
    have hX' : transformPosition e p s (rectangleInitialPosition a' b') = rectangleInitialPosition a' b' := by
      funext j i
      fin_cases j <;> fin_cases i <;>
        simp [transformPosition, e, p, s, rectangleInitialPosition, rectangleX, rectangleY, Equiv.swap_apply_def]
    have hV' : transformPosition e p s (rectangleInitialVelocity a' b' B' C' P' Q') =
        rectangleInitialVelocity a' b' (-B') (-C') P' (-Q') := by
      funext j i
      fin_cases j <;> fin_cases i <;>
        simp [transformPosition, e, p, s, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign,
          Equiv.swap_apply_def, add_comm]
    have hR' (i j : Fin 4) : r' (p i) (p j) = r' i j := by
      fin_cases i <;> fin_cases j <;> simp [r', p, rectangleReciprocal, Equiv.swap_apply_def]
    have hC' : transformScalars p (ofDistances r') = ofDistances r' := by
      simp only [transformScalars, ofDistances, hR']
    change (compute (rectangleInitialPosition a' b') (rectangleInitialVelocity a' b' (-B') (-C') P' (-Q'))
      (ofDistances r') n).inertiaCoefficient n =
      (compute (rectangleInitialPosition a' b') (rectangleInitialVelocity a' b' B' C' P' Q')
        (ofDistances r') n).inertiaCoefficient n
    conv_lhs => rw [← hX', ← hV', ← hC', compute_transform e p s hs, inertiaCoefficient_transform e p s hs]
  refine ⟨hFirst a b B C P Q, ?_⟩
  change MvPolynomial.eval (![-B, -C, -P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) =
    MvPolynomial.eval (![B, C, P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n)
  exact (eval_rectangleInertiaPolynomial_swap b a d (-C) (-B) Q (-P) n).trans
    ((hFirst b a C B Q P).trans (eval_rectangleInertiaPolynomial_swap a b d B C P Q n))

end SaariVerification.NewtonianTrajectory
