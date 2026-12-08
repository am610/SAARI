import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden005_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 5. -/
def golden5 : TriangleModularCertificate 29 where
  data := ⟨![11, 12, 6], ![11, 12, 6], ![1, 5, 23], ![12, 22, 1], 23, 12, 24, 17, 27⟩
  jetTwo := [[25, 12, 17, 16], [0, 1, 0], [20, 8]]
  jetFour := [[28, 26, 0, 2, 5, 28], [28, 26, 11, 0, 0], [15, 17, 0, 0], [24, 28, 0], [6, 25]]
  jetSix := [[23, 12, 21, 15, 26, 11, 10, 10], [14, 0, 1, 22, 28, 7, 0], [27, 14, 8, 15, 19, 27], [0, 3, 21, 12, 0], [5, 28, 3, 19], [26, 10, 0], [26, 17]]
  resultantFour := [15, 10, 2, 15, 15, 17, 19, 8, 17, 20, 4, 20, 27, 2, 22]
  resultantSix := [24, 11, 23, 28, 1, 6, 18, 16, 19, 12, 12, 12, 10, 4, 11, 21, 23, 4, 21, 19, 16]
  bezoutFour := [3, 20, 16, 3, 4, 12, 6, 14, 22, 7, 7, 7, 22, 17, 16, 21, 5, 11, 15, 4]
  bezoutSix := [3, 3, 11, 20, 14, 4, 28, 5, 20, 25, 2, 20, 28, 9]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden5_verified : golden5.Verified := by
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
