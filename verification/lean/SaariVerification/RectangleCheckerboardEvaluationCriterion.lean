import SaariVerification.RectangleCheckerboardBounds
import SaariVerification.RectangleCheckerboardIntegerEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial

/-- A single exact integer evaluation at a sufficiently large base
identifies the polynomial checkerboard remainder in all four modes. -/
theorem integerCheckerboardRemainder_eq_of_eval (n : ℕ) (t : ℤ) (q : ℤ[X]) (ht : t ≠ 0)
    (hb : checkerboardInertiaBound n + coefficientAbsSum q < t.natAbs)
    (he : checkerboardRemainderAtInteger t n = SquareExtension.C (SquareExtension.C (q.eval t))) :
    integerCheckerboardRemainder n = checkerboardEmbed q := by
  let p := integerCheckerboardRemainder n
  rw [← checkerboardIntegerEvaluation_remainder] at he
  obtain ⟨hc, hp, hq, hpq⟩ := checkerboardCoefficients_bound n
  have hZero (f : ℤ[X]) (hf : coefficientAbsSum f ≤ checkerboardInertiaBound n) (hz : f.eval t = 0) : f = 0 := by
    apply intPolynomial_eq_of_absSum_eval ht
    · rw [coefficientAbsSum_zero, add_zero]
      exact hf.trans_lt ((Nat.le_add_right _ _).trans_lt hb)
    · simpa only [eval_zero] using hz
  apply SquareExtension.ext <;> apply SquareExtension.ext
  · change p.constant.constant = q
    apply intPolynomial_eq_of_absSum_eval ht
    · exact (Nat.add_le_add_right hc _).trans_lt hb
    · exact congrArg (fun z : CheckerboardAtInteger t => z.constant.constant) he
  · change p.constant.linear = 0
    exact hZero _ hp (congrArg (fun z : CheckerboardAtInteger t => z.constant.linear) he)
  · change p.linear.constant = 0
    exact hZero _ hq (congrArg (fun z : CheckerboardAtInteger t => z.linear.constant) he)
  · change p.linear.linear = 0
    exact hZero _ hpq (congrArg (fun z : CheckerboardAtInteger t => z.linear.linear) he)

end SaariVerification.NewtonianTrajectory.RectangleCertificate
