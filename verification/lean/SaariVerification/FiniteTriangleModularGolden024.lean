import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden024_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 24. -/
def golden24 : TriangleModularCertificate 29 where
  data := ⟨![7, 8, 14], ![7, 8, 14], ![1, 24, 4], ![23, 21, 1], 1, 20, 1, 16, 12⟩
  jetTwo := [[3, 23, 24, 1], [0, 12, 0], [23, 22]]
  jetFour := [[24, 21, 15, 17, 0, 4], [6, 12, 9, 0, 0], [11, 23, 7, 0], [12, 7, 0], [14, 4]]
  jetSix := [[11, 0, 16, 2, 15, 0, 1, 8], [9, 0, 20, 0, 5, 8, 0], [27, 7, 21, 18, 5, 5], [0, 11, 8, 11, 0], [21, 22, 12, 27], [2, 7, 0], [23, 22]]
  resultantFour := [11, 1, 3, 2, 28, 22, 19, 7, 14, 14, 24, 5, 7, 21, 9]
  resultantSix := [19, 7, 24, 20, 9, 15, 21, 5, 27, 16, 24, 9, 3, 0, 9, 0, 21, 21, 16, 1, 13]
  bezoutFour := [10, 10, 4, 10, 11, 12, 9, 9, 8, 12, 5, 6, 15, 27, 27, 28, 18, 26, 11, 2]
  bezoutSix := [8, 6, 26, 7, 9, 4, 17, 1, 26, 8, 19, 3, 15, 12]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden24_verified : golden24.Verified := by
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
