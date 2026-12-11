import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden023_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 23. -/
def golden23 : TriangleModularCertificate 29 where
  data := ⟨![17, 18, 23], ![17, 18, 23], ![1, 23, 5], ![27, 14, 1], 15, 18, 2, 21, 2⟩
  jetTwo := [[24, 22, 1, 16], [0, 21, 0], [8, 23]]
  jetFour := [[6, 24, 0, 8, 11, 28], [10, 15, 19, 0, 0], [11, 28, 2, 0], [16, 23, 0], [27, 5]]
  jetSix := [[25, 10, 14, 19, 7, 13, 19, 10], [5, 0, 2, 28, 10, 2, 0], [13, 15, 9, 18, 19, 16], [0, 24, 24, 14, 0], [22, 23, 6, 27], [21, 13, 0], [2, 25]]
  resultantFour := [13, 26, 18, 13, 9, 8, 5, 28, 24, 13, 14, 7, 23, 9, 9]
  resultantSix := [23, 4, 12, 24, 25, 26, 4, 9, 27, 1, 19, 4, 5, 23, 8, 6, 16, 6, 8, 27, 5]
  bezoutFour := [3, 1, 5, 26, 11, 21, 21, 13, 24, 16, 18, 18, 25, 8, 14, 24, 5, 13, 22, 8]
  bezoutSix := [16, 21, 17, 26, 17, 2, 27, 11, 4, 27, 12, 10, 11, 3]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden23_verified : golden23.Verified := by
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
