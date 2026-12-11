import SaariVerification.FiniteTriangleIndependentScale1Angle0JetData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem row3_check : (ofReplayTable table).rowAt 3 = (stepWith scalars (seedAt 0 0) (ofReplayTable table) 2).rowAt 3 := by
  apply row_eq
  · apply Prod.ext
    · apply PowerDenominatorFraction.eq_of_aligned
      apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
      all_goals decide +kernel
    · apply Prod.ext <;> (
        apply PowerDenominatorFraction.eq_of_aligned
        apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
        all_goals decide +kernel)
  · apply Prod.ext
    · apply PowerDenominatorFraction.eq_of_aligned
      apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
      all_goals decide +kernel
    · apply Prod.ext <;> (
        apply PowerDenominatorFraction.eq_of_aligned
        apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
        all_goals decide +kernel)
  · apply PowerDenominatorFraction.eq_of_aligned
    apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
    all_goals decide +kernel
  · apply PowerDenominatorFraction.eq_of_aligned
    apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
    all_goals decide +kernel
  · apply Prod.ext
    · apply PowerDenominatorFraction.eq_of_aligned
      apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
      all_goals decide +kernel
    · apply Prod.ext <;> (
        apply PowerDenominatorFraction.eq_of_aligned
        apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
        all_goals decide +kernel)
  · apply Prod.ext
    · apply PowerDenominatorFraction.eq_of_aligned
      apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
      all_goals decide +kernel
    · apply Prod.ext <;> (
        apply PowerDenominatorFraction.eq_of_aligned
        apply ProfileSlope.eq_of_sample (w := radius) (b := radix) (by decide +kernel) (by decide +kernel)
        all_goals decide +kernel)
end
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle0
