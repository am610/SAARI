import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 257. -/
def independent257 : TriangleModularCertificate 389 where
  data := ⟨![113, 114, 162], ![64, 65, 260], ![1, 257, 131], ![230, 57, 1], 45, 256, 268, 272, 109⟩
  jetTwo := [[4, 40, 233, 278], [0, 107, 0], [272, 179]]
  jetFour := [[243, 117, 48, 78, 284, 45], [38, 9, 77, 108, 0], [201, 273, 216, 337], [139, 73, 0], [61, 321]]
  jetSix := [[71, 274, 204, 168, 151, 117, 177, 136], [338, 0, 258, 277, 22, 276, 0], [179, 106, 228, 118, 329, 40], [0, 136, 103, 122, 0], [166, 156, 213, 302], [8, 179, 0], [234, 221]]
  resultantFour := [236, 387, 308, 288, 320, 251, 229, 105, 104, 319, 243, 218, 85, 373, 313]
  resultantSix := [385, 195, 212, 268, 182, 68, 171, 144, 1, 32, 34, 209, 242, 345, 2, 7, 34, 32, 54, 260, 180]
  bezoutFour := [252, 67, 290, 29, 50, 227, 55, 263, 274, 262, 23, 169, 369, 33, 155, 366, 229, 206, 234, 189]
  bezoutSix := [183, 203, 157, 13, 317, 94, 158, 175, 323, 229, 14, 83, 130, 2]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent257_verified : independent257.Verified := by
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
