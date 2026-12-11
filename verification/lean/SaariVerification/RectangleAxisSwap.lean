import SaariVerification.RectangleCoefficientSymmetry
import SaariVerification.RectangleSymbolicInertia

namespace SaariVerification.NewtonianTrajectory

open RectangleCoefficientState RectangleCoefficientScalars

/-- Exchanging the Cartesian axes and relabeling the corners exchanges
the corresponding velocity modes in every inertia test. -/
theorem eval_rectangleInertiaPolynomial_swap {K : Type*} [Field K] (a b d B C P Q : K) (n : ℕ) :
    MvPolynomial.eval (![C, B, Q, P] : Fin 4 → K) (rectangleInertiaPolynomial b a d n) =
      MvPolynomial.eval (![B, C, P, Q] : Fin 4 → K) (rectangleInertiaPolynomial a b d n) := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  let s : Fin 2 → K := fun _ => 1
  have hs (j : Fin 2) : s j ^ 2 = 1 := one_pow _
  have hX : transformPosition e p s (rectangleInitialPosition a b) = rectangleInitialPosition b a := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [transformPosition, e, p, s, rectangleInitialPosition, rectangleX, rectangleY, Equiv.swap_apply_def]
  have hV : transformPosition e p s (rectangleInitialVelocity a b B C P Q) =
      rectangleInitialVelocity b a C B Q P := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [transformPosition, e, p, s, rectangleInitialVelocity, rectangleX, rectangleY, rectangleSign, Equiv.swap_apply_def]
  let r (i j : Fin 4) := rectangleReciprocal (2 * a) (2 * b) (2 * d) (i, j)
  let r' (i j : Fin 4) := rectangleReciprocal (2 * b) (2 * a) (2 * d) (i, j)
  have hR (i j : Fin 4) : r (p i) (p j) = r' i j := by
    fin_cases i <;> fin_cases j <;> simp [r, r', p, rectangleReciprocal, Equiv.swap_apply_def]
  have hC : transformScalars p (ofDistances r) = ofDistances r' := by
    simp only [transformScalars, ofDistances, hR]
  rw [eval_rectangleInertiaPolynomial, eval_rectangleInertiaPolynomial]
  change (compute (rectangleInitialPosition b a) (rectangleInitialVelocity b a C B Q P) (ofDistances r') n).inertiaCoefficient n =
    (compute (rectangleInitialPosition a b) (rectangleInitialVelocity a b B C P Q) (ofDistances r) n).inertiaCoefficient n
  rw [← hX, ← hV, ← hC, compute_transform e p s hs, inertiaCoefficient_transform e p s hs]

end SaariVerification.NewtonianTrajectory
