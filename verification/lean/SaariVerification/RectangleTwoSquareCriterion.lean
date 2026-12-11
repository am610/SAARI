import SaariVerification.RectangleTwoSquareBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial

/-- Certified bounds on the two square relations and the time scale let a
single exact integer evaluation certify the recurrence's polynomial value. -/
theorem integerTwoSquareRemainder_eq_of_eval (p q τ : ℤ[X]) (P Q U : ℕ)
    (hP : 0 < P) (hQ : 0 < Q) (hp : coefficientAbsSum p ≤ P ^ 2) (hq : coefficientAbsSum q ≤ Q ^ 2)
    (hτ : coefficientAbsSum τ ≤ U) (i j : Fin 4) (n : ℕ) (t : ℤ) (ht : t ≠ 0) (s : ℤ[X])
    (hb : twoSquareInertiaBound P Q U n + coefficientAbsSum s < t.natAbs)
    (p' q' τ' : ℤ) (hp' : p.eval t = p') (hq' : q.eval t = q') (hτ' : τ.eval t = τ')
    (he : twoSquareRemainderAtInteger p' q' τ' t i j n = twoSquareEmbed p' q' (s.eval t)) :
    integerTwoSquareRemainder p q τ i j n = twoSquareEmbed p q s := by
  let a := integerTwoSquareRemainder p q τ i j n
  have hv := (twoSquareRemainder_integerEvaluation p q τ t p' q' τ' hp' hq' hτ' i j n).trans he
  obtain ⟨hc, hl, hm, hml⟩ := twoSquareRemainder_coefficients_bound p q τ P Q U hP hQ hp hq hτ i j n
  have hZero (f : ℤ[X]) (hf : coefficientAbsSum f ≤ twoSquareInertiaBound P Q U n) (hz : f.eval t = 0) : f = 0 := by
    apply intPolynomial_eq_of_absSum_eval ht
    · rw [coefficientAbsSum_zero, add_zero]
      exact hf.trans_lt ((Nat.le_add_right _ _).trans_lt hb)
    · simpa only [eval_zero] using hz
  apply SquareExtension.ext <;> apply SquareExtension.ext
  · change a.constant.constant = s
    apply intPolynomial_eq_of_absSum_eval ht
    · exact (Nat.add_le_add_right hc _).trans_lt hb
    · exact congrArg (fun z : TwoSquareRing p' q' => z.constant.constant) hv
  · change a.constant.linear = 0
    exact hZero _ hl (congrArg (fun z : TwoSquareRing p' q' => z.constant.linear) hv)
  · change a.linear.constant = 0
    exact hZero _ hm (congrArg (fun z : TwoSquareRing p' q' => z.linear.constant) hv)
  · change a.linear.linear = 0
    exact hZero _ hml (congrArg (fun z : TwoSquareRing p' q' => z.linear.linear) hv)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
