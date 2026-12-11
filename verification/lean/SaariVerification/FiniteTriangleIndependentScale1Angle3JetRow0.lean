import SaariVerification.FiniteTriangleIndependentScale1Angle3JetData

namespace SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
open TriangleJetCoefficients
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem row0_check : (ofReplayTable table).rowAt 0 = (ofSeed (seedAt 0 3)).rowAt 0 := by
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
end SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale1Angle3
