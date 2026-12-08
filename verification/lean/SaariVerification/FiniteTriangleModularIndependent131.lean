import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 131. -/
def independent131 : TriangleModularCertificate 389 where
  data := ⟨![275, 276, 227], ![324, 325, 129], ![1, 131, 257], ![122, 187, 1], 210, 183, 113, 372, 280⟩
  jetTwo := [[175, 28, 89, 278], [0, 299, 0], [331, 173]]
  jetFour := [[9, 0, 93, 341, 81, 45], [154, 271, 312, 200, 0], [53, 45, 200, 91], [300, 102, 0], [146, 278]]
  jetSix := [[331, 310, 76, 226, 370, 125, 29, 136], [187, 0, 131, 252, 307, 295, 0], [134, 58, 187, 302, 289, 319], [0, 253, 98, 325, 0], [262, 147, 69, 1], [381, 311, 0], [38, 171]]
  resultantFour := [248, 61, 324, 106, 237, 348, 199, 371, 47, 305, 338, 211, 56, 69, 205]
  resultantSix := [74, 73, 357, 82, 287, 303, 191, 16, 338, 246, 82, 310, 179, 39, 132, 36, 154, 294, 324, 82, 55]
  bezoutFour := [185, 99, 243, 237, 289, 375, 134, 248, 153, 245, 294, 289, 253, 35, 121, 334, 90, 32, 19, 125]
  bezoutSix := [342, 277, 387, 0, 366, 148, 333, 252, 31, 33, 97, 306, 123, 206]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent131_verified : independent131.Verified := by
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
