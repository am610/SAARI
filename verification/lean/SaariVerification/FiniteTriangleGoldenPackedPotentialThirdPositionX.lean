import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionX0
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionX1
import SaariVerification.FiniteTriangleGoldenPackedPotentialThirdPositionX2

namespace SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix

theorem position3_x (i : Fin 3) : (checkedStep 2).x i 3 = positions3.x i 3 := by
  fin_cases i
  · exact position3_x0
  · exact position3_x1
  · exact position3_x2

end SaariVerification.GoldenConicPolynomials.PackedJet.SecondPotentialPrefix
