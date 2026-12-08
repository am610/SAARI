import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 50. -/
def independent50 : TriangleModularCertificate 389 where
  data := ⟨![107, 108, 174], ![285, 286, 207], ![1, 50, 338], ![62, 375, 1], 365, 222, 81, 191, 388⟩
  jetTwo := [[176, 305, 292, 308], [0, 295, 0], [83, 105]]
  jetFour := [[330, 288, 260, 234, 120, 263], [380, 146, 155, 129, 0], [304, 146, 337, 158], [254, 142, 0], [86, 289]]
  jetSix := [[247, 184, 67, 222, 359, 229, 310, 221], [258, 0, 261, 222, 163, 102, 0], [295, 98, 116, 192, 167, 333], [0, 53, 247, 269, 0], [78, 310, 66, 216], [53, 194, 0], [326, 234]]
  resultantFour := [265, 63, 100, 46, 80, 362, 231, 92, 256, 153, 23, 315, 293, 48, 91]
  resultantSix := [328, 341, 70, 215, 119, 44, 136, 38, 278, 242, 271, 388, 366, 164, 183, 300, 168, 10, 360, 135, 294]
  bezoutFour := [360, 341, 314, 233, 383, 372, 273, 283, 317, 4, 276, 198, 362, 246, 217, 3, 22, 224, 134, 181]
  bezoutSix := [263, 103, 359, 60, 104, 346, 99, 165, 28, 188, 26, 80, 144, 157]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent50_verified : independent50.Verified := by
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
