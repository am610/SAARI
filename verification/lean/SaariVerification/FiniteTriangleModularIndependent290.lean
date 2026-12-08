import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 290. -/
def independent290 : TriangleModularCertificate 389 where
  data := ⟨![42, 43, 304], ![302, 303, 173], ![1, 290, 98], ![161, 273, 1], 120, 315, 295, 205, 67⟩
  jetTwo := [[194, 118, 171, 52], [0, 259, 0], [126, 19]]
  jetFour := [[28, 310, 330, 376, 365, 24], [269, 77, 82, 233, 0], [293, 317, 286, 334], [102, 111, 0], [276, 143]]
  jetSix := [[117, 29, 340, 5, 232, 100, 220, 160], [214, 0, 96, 144, 323, 13, 0], [284, 383, 102, 130, 4, 37], [0, 381, 24, 55, 0], [356, 12, 128, 183], [169, 249, 0], [246, 326]]
  resultantFour := [323, 298, 153, 157, 335, 137, 147, 249, 368, 220, 163, 203, 309, 386, 64]
  resultantSix := [42, 85, 199, 83, 177, 274, 292, 253, 5, 114, 234, 107, 98, 371, 108, 104, 271, 168, 78, 300, 335]
  bezoutFour := [372, 274, 112, 78, 126, 230, 210, 292, 132, 56, 349, 2, 24, 141, 284, 74, 130, 274, 375, 213]
  bezoutSix := [316, 171, 322, 234, 88, 265, 82, 358, 214, 16, 282, 11, 123, 166]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent290_verified : independent290.Verified := by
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
