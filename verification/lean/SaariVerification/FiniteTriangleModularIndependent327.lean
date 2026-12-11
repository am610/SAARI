import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 327. -/
def independent327 : TriangleModularCertificate 389 where
  data := ⟨![199, 200, 379], ![131, 132, 126], ![1, 327, 61], ![329, 250, 1], 348, 138, 370, 358, 280⟩
  jetTwo := [[263, 128, 356, 180], [0, 96, 0], [316, 212]]
  jetFour := [[154, 128, 285, 22, 319, 70], [243, 358, 364, 25, 0], [367, 182, 377, 39], [276, 59, 0], [3, 365]]
  jetSix := [[82, 77, 131, 284, 3, 219, 360, 153], [184, 0, 86, 240, 304, 308, 0], [136, 265, 67, 257, 62, 356], [0, 227, 38, 256, 0], [32, 95, 229, 153], [345, 280, 0], [130, 379]]
  resultantFour := [90, 358, 211, 374, 311, 164, 18, 232, 312, 254, 167, 284, 49, 236, 210]
  resultantSix := [386, 159, 233, 20, 294, 12, 101, 77, 11, 112, 8, 174, 366, 8, 121, 287, 179, 303, 219, 106, 119]
  bezoutFour := [282, 205, 356, 68, 249, 357, 375, 37, 155, 105, 287, 213, 134, 243, 318, 133, 367, 46, 226, 116]
  bezoutSix := [161, 99, 245, 52, 339, 232, 184, 113, 144, 119, 195, 238, 19, 47]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent327_verified : independent327.Verified := by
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
