import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance primeGolden022_29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Exact modular witness at slope two and reciprocal ratio 22. -/
def golden22 : TriangleModularCertificate 29 where
  data := ⟨![27, 28, 3], ![27, 28, 3], ![1, 22, 6], ![4, 27, 1], 17, 27, 12, 14, 19⟩
  jetTwo := [[14, 7, 10, 24], [0, 27, 0], [16, 4]]
  jetFour := [[2, 7, 0, 11, 1, 22], [4, 27, 6, 0, 0], [25, 28, 9, 0], [12, 16, 0], [4, 13]]
  jetSix := [[2, 21, 25, 17, 3, 23, 23, 27], [26, 0, 25, 9, 1, 27, 0], [15, 21, 19, 26, 22, 4], [0, 9, 26, 3, 0], [8, 6, 2, 26], [6, 25, 0], [4, 22]]
  resultantFour := [7, 5, 10, 18, 7, 28, 28, 27, 13, 19, 14, 17, 9, 19, 13]
  resultantSix := [20, 27, 2, 18, 1, 7, 16, 17, 12, 2, 26, 17, 5, 2, 17, 3, 7, 10, 2, 5, 9]
  bezoutFour := [18, 27, 13, 20, 18, 7, 17, 8, 4, 12, 10, 16, 13, 28, 3, 19, 16, 19, 22, 7]
  bezoutSix := [1, 5, 12, 28, 11, 28, 19, 1, 28, 24, 19, 6, 21, 6]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem golden22_verified : golden22.Verified := by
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
