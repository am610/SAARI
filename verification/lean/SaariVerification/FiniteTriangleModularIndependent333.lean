import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 333. -/
def independent333 : TriangleModularCertificate 389 where
  data := ⟨![337, 338, 103], ![258, 259, 261], ![1, 333, 55], ![195, 130, 1], 25, 384, 249, 311, 4⟩
  jetTwo := [[107, 220, 260, 304], [0, 204, 0], [53, 236]]
  jetFour := [[1, 250, 152, 34, 313, 179], [364, 215, 136, 299, 0], [291, 210, 34, 262], [96, 295, 0], [215, 327]]
  jetSix := [[203, 247, 331, 30, 255, 229, 251, 263], [334, 0, 8, 348, 45, 166, 0], [215, 379, 149, 253, 44, 70], [0, 27, 207, 184, 0], [295, 215, 5, 320], [155, 205, 0], [249, 46]]
  resultantFour := [16, 89, 114, 32, 139, 205, 310, 224, 374, 129, 176, 303, 14, 331, 95]
  resultantSix := [60, 252, 286, 349, 47, 38, 2, 239, 14, 64, 298, 7, 236, 347, 51, 321, 128, 62, 60, 305, 248]
  bezoutFour := [307, 70, 215, 7, 196, 30, 44, 267, 334, 248, 84, 329, 237, 6, 21, 323, 174, 180, 161, 261]
  bezoutSix := [171, 72, 96, 144, 141, 257, 20, 318, 26, 202, 20, 75, 90, 300]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent333_verified : independent333.Verified := by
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
