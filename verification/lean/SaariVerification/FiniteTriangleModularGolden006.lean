import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden006_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 6. -/
def golden6 : TriangleModularCertificate 29 where
  data := ⟨![1, 2, 26], ![1, 2, 26], ![1, 6, 22], ![8, 18, 1], 25, 28, 7, 28, 10⟩
  jetTwo := [[28, 9, 12, 24], [0, 17, 0], [17, 24]]
  jetFour := [[27, 3, 20, 15, 0, 22], [19, 26, 8, 0, 0], [20, 1, 2, 0], [4, 25, 0], [16, 4]]
  jetSix := [[4, 0, 15, 3, 7, 0, 8, 27], [18, 0, 27, 0, 8, 17, 0], [7, 13, 16, 12, 15, 24], [0, 15, 28, 21, 0], [6, 20, 28, 8], [28, 6, 0], [2, 25]]
  resultantFour := [27, 15, 14, 13, 7, 3, 11, 19, 26, 1, 16, 15, 22, 7, 28]
  resultantSix := [11, 19, 28, 18, 6, 16, 8, 21, 26, 21, 4, 14, 21, 0, 7, 0, 19, 13, 28, 26, 13]
  bezoutFour := [3, 28, 4, 16, 27, 6, 13, 15, 2, 28, 9, 8, 3, 4, 18, 26, 11, 28, 2, 28]
  bezoutSix := [27, 15, 17, 10, 4, 8, 8, 26, 26, 7, 15, 16, 12, 20]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden6_verified : golden6.Verified := by
  constructor
  · change TriangleModularCertificate.CoefficientBounds _
    unfold TriangleModularCertificate.CoefficientBounds
    decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.PotentialGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.ResultantGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleExteriorPolynomialData.ResultantGridCheck
    intro h
    fin_cases h <;> decide +kernel
  · unfold TriangleModularCertificate.BezoutCheck
    decide +kernel

end SaariVerification.TriangleModularCertificates
