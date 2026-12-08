import SaariVerification.FiniteTriangleGoldenSecondPlusSlope

namespace SaariVerification.GoldenConicPolynomials.SecondPlusSlopeRow0

set_option maxRecDepth 38000
set_option maxHeartbeats 36000000

def recorded : Fin 3 → Slope :=
  ![ComputablePolynomial.ofList (R := Shape) [⟨-2300/3, 1012/3⟩],
  ComputablePolynomial.ofList (R := Shape) [⟨-500/3, 244/3⟩],
  ComputablePolynomial.ofList (R := Shape) [⟨2800/3, -1256/3⟩]]

theorem checked (i : Fin 3) : secondPlusSlopeCoefficients 0 i = recorded i := by
  fin_cases i <;> decide +kernel

end SaariVerification.GoldenConicPolynomials.SecondPlusSlopeRow0
