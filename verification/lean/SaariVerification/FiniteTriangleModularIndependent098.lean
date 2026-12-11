import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 98. -/
def independent98 : TriangleModularCertificate 389 where
  data := ⟨![346, 347, 85], ![86, 87, 216], ![1, 98, 290], ![196, 3, 1], 88, 130, 84, 3, 322⟩
  jetTwo := [[340, 326, 368, 52], [0, 207, 0], [225, 260]]
  jetFour := [[75, 22, 211, 104, 148, 24], [263, 162, 344, 15, 0], [304, 30, 312, 312], [255, 202, 0], [370, 78]]
  jetSix := [[119, 327, 162, 159, 67, 242, 106, 160], [219, 0, 59, 290, 235, 96, 0], [183, 285, 74, 204, 131, 363], [0, 257, 323, 30, 0], [257, 336, 172, 312], [320, 176, 0], [194, 157]]
  resultantFour := [114, 220, 140, 153, 338, 10, 41, 59, 201, 75, 11, 284, 279, 281, 183]
  resultantSix := [265, 284, 377, 35, 47, 290, 82, 360, 194, 82, 36, 234, 169, 8, 154, 105, 203, 228, 291, 310, 223]
  bezoutFour := [241, 330, 350, 186, 272, 118, 106, 346, 208, 306, 258, 290, 31, 367, 88, 197, 53, 357, 50, 276]
  bezoutSix := [369, 384, 304, 368, 218, 303, 7, 184, 23, 266, 97, 140, 197, 9]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent98_verified : independent98.Verified := by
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
