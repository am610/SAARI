import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 319. -/
def independent319 : TriangleModularCertificate 389 where
  data := ⟨![351, 352, 75], ![367, 368, 43], ![1, 319, 69], ![267, 319, 1], 269, 387, 94, 194, 282⟩
  jetTwo := [[114, 248, 360, 289], [0, 141, 0], [43, 26]]
  jetFour := [[101, 189, 195, 132, 360, 107], [247, 111, 257, 268, 0], [355, 47, 73, 386], [231, 133, 0], [186, 164]]
  jetSix := [[116, 293, 382, 374, 174, 122, 71, 372], [308, 0, 338, 54, 305, 178, 0], [222, 84, 81, 23, 127, 88], [0, 26, 170, 171, 0], [155, 337, 251, 322], [361, 307, 0], [60, 189]]
  resultantFour := [131, 376, 313, 158, 254, 195, 31, 323, 140, 323, 84, 180, 272, 95, 77]
  resultantSix := [237, 162, 302, 324, 205, 210, 366, 247, 133, 349, 302, 224, 111, 330, 218, 224, 234, 268, 229, 305, 370]
  bezoutFour := [340, 263, 211, 38, 192, 43, 261, 122, 86, 20, 221, 150, 255, 56, 374, 293, 152, 171, 1, 170]
  bezoutSix := [357, 294, 234, 32, 87, 136, 125, 1, 379, 344, 281, 26, 98, 259]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent319_verified : independent319.Verified := by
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
