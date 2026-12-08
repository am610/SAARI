import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 338. -/
def independent338 : TriangleModularCertificate 389 where
  data := ⟨![281, 282, 215], ![103, 104, 182], ![1, 338, 50], ![61, 355, 1], 244, 161, 279, 29, 1⟩
  jetTwo := [[193, 263, 119, 308], [0, 40, 0], [317, 245]]
  jetFour := [[276, 31, 27, 145, 58, 263], [156, 122, 54, 301, 0], [89, 307, 127, 239], [292, 168, 0], [271, 320]]
  jetSix := [[253, 159, 359, 11, 217, 9, 191, 221], [164, 0, 220, 285, 281, 238, 0], [90, 5, 356, 209, 82, 388], [0, 318, 89, 384, 0], [147, 204, 362, 9], [352, 289, 0], [157, 120]]
  resultantFour := [212, 123, 231, 2, 37, 341, 179, 95, 201, 59, 359, 341, 126, 376, 325]
  resultantSix := [146, 249, 377, 254, 259, 53, 127, 133, 298, 356, 338, 323, 10, 387, 106, 131, 118, 29, 208, 364, 141]
  bezoutFour := [208, 117, 39, 125, 255, 31, 50, 22, 336, 320, 379, 187, 253, 319, 121, 34, 7, 0, 172, 23]
  bezoutSix := [63, 51, 100, 153, 346, 365, 173, 183, 180, 229, 371, 144, 204, 107]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent338_verified : independent338.Verified := by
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
