import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 69. -/
def independent69 : TriangleModularCertificate 389 where
  data := ⟨![37, 38, 314], ![21, 22, 346], ![1, 69, 319], ![330, 286, 1], 291, 186, 258, 366, 107⟩
  jetTwo := [[250, 182, 229, 289], [0, 297, 0], [180, 361]]
  jetFour := [[29, 161, 289, 101, 149, 107], [65, 295, 280, 250, 0], [175, 386, 101, 93], [31, 221, 0], [179, 59]]
  jetSix := [[312, 81, 170, 378, 99, 277, 206, 372], [124, 0, 319, 10, 74, 317, 0], [85, 325, 102, 275, 119, 384], [0, 237, 81, 173, 0], [5, 160, 322, 187], [187, 331, 0], [192, 276]]
  resultantFour := [152, 114, 280, 119, 194, 117, 179, 360, 297, 305, 267, 112, 360, 219, 361]
  resultantSix := [371, 377, 109, 245, 273, 303, 208, 366, 287, 344, 306, 47, 161, 95, 370, 278, 200, 298, 232, 3, 62]
  bezoutFour := [372, 363, 90, 197, 351, 312, 170, 91, 31, 185, 147, 254, 346, 269, 321, 77, 95, 0, 90, 327]
  bezoutSix := [267, 316, 73, 257, 90, 367, 171, 229, 42, 268, 233, 266, 261, 361]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent69_verified : independent69.Verified := by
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
