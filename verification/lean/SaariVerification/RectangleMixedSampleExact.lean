import SaariVerification.RectangleMixedSampleBounds

namespace SaariVerification.NewtonianTrajectory.RectangleCertificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 2048 in
theorem mixedSeventhSample_integerReplay (i : Fin 4) :
    mixedSeventhSampleAt i (2 ^ 1024) = mixedSeventhSampleExpectedAt i (2 ^ 1024) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 2048 in
private theorem mixedSeventhSampleBase_sufficient : mixedSampleInertiaBound + 2 ^ 981 < ((2 : ℤ) ^ 1024).natAbs := by
  decide +kernel

theorem mixedSeventhSample_identity (i : Fin 4) : mixedSeventhSampleIntegerPolynomial i = mixedSeventhSampleExpected i := by
  apply intPolynomial_eq_of_absSum_eval (B := 2 ^ 1024) (by positivity)
  · exact (Nat.add_le_add (mixedSeventhSampleIntegerPolynomial_size i) (mixedSeventhSampleExpected_size i)).trans_lt
      mixedSeventhSampleBase_sufficient
  · rw [mixedSeventhSampleIntegerPolynomial_eval, mixedSeventhSampleExpected_eval]
    exact mixedSeventhSample_integerReplay i

end SaariVerification.NewtonianTrajectory.RectangleCertificate
