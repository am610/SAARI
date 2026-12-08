import SaariVerification.RectangleZeroPGenericDegree
import SaariVerification.RectangleZeroPGenericExpected
import SaariVerification.RectangleZeroPGenericIntegerEvaluation

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

open Polynomial RectangleCertificates

/-- A separated integer evaluation of the expected factored polynomial. -/
def genericExpectedAtInteger (c : GenericTaylorFactor) (rows : List (List ℤ)) (u r : ℤ) : ℤ :=
  genericDenominatorAtInteger u r * c.eval u * hornerCoefficients r (rows.map (hornerCoefficients u))

theorem genericExpected_eval_integer (c : GenericTaylorFactor) (rows : List (List ℤ)) (u r : ℤ) :
    (genericExpected c rows).eval₂ (evalRingHom u) r = genericExpectedAtInteger c rows u r := by
  rw [genericExpected, eval₂_mul, eval₂_mul, eval₂_C, denominatorEvaluation, eval_bivariateOfCoefficientRows]
  simp only [coe_evalRingHom, GenericTaylorFactor.eval_eq, genericExpectedAtInteger]

/-- A bounded integer recurrence replay recovers the exact bivariate
denominator-cleared Taylor coefficient. -/
theorem genericRemainder_eq_of_integer_replay (n : ℕ) (hn : n ≤ 10)
    (c : GenericTaylorFactor) (rows : List (List ℤ)) (hRows : rows.length ≤ 9) (base : ℤ) (hb : base ≠ 0)
    (hSize : genericInertiaBound n + 2 ^ 20 * c.size * coefficientRowsAbsBound rows < base.natAbs)
    (hReplay : genericSparseInertiaAtInteger (base ^ 11) base n =
      genericExpectedAtInteger c rows (base ^ 11) base) :
    zeroPGenericScaledEvenRemainder n = genericExpected c rows := by
  apply bivariate_eq_of_packed_eval 11 (by decide) base hb
  · exact (zeroPGenericScaledEvenRemainder_natDegree n).trans_lt (hn.trans_lt (by decide))
  · exact (genericExpected_degree c rows 8 hRows).trans_lt (by decide)
  · exact (Nat.add_le_add (zeroPGenericScaledEvenRemainder_size 11 n)
      (genericExpected_magnitude 11 c rows)).trans_lt hSize
  · rw [zeroPGenericScaledEvenRemainder_eval_integer, genericExpected_eval_integer]
    exact hReplay

end SaariVerification.NewtonianTrajectory.RectangleCertificate
