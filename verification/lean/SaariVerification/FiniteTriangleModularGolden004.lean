import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden004_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 4. -/
def golden4 : TriangleModularCertificate 29 where
  data := ⟨![21, 22, 15], ![21, 22, 15], ![1, 4, 24], ![19, 4, 1], 7, 18, 25, 21, 17⟩
  jetTwo := [[6, 15, 27, 1], [0, 24, 0], [13, 15]]
  jetFour := [[23, 15, 0, 14, 24, 4], [24, 27, 10, 0, 0], [19, 3, 0, 0], [6, 28, 0], [23, 16]]
  jetSix := [[28, 8, 27, 15, 17, 2, 2, 8], [10, 0, 28, 28, 16, 16, 0], [14, 14, 3, 8, 27, 10], [0, 17, 12, 15, 0], [20, 13, 18, 21], [19, 27, 0], [11, 2]]
  resultantFour := [27, 14, 17, 17, 10, 26, 19, 3, 11, 4, 9, 6, 15, 27, 28]
  resultantSix := [25, 12, 16, 1, 25, 20, 8, 22, 3, 3, 12, 19, 15, 24, 3, 15, 16, 25, 3, 15, 20]
  bezoutFour := [21, 9, 23, 10, 5, 2, 4, 18, 22, 28, 25, 13, 6, 8, 25, 8, 9, 27, 26, 20]
  bezoutSix := [11, 15, 17, 5, 14, 16, 13, 1, 16, 22, 14, 9, 4, 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden4_verified : golden4.Verified := by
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
