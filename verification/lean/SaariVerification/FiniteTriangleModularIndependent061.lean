import SaariVerification.FiniteTriangleModularCertificate

namespace SaariVerification.TriangleModularCertificates

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- Exact modular witness at slope two and reciprocal ratio 61. -/
def independent61 : TriangleModularCertificate 389 where
  data := ⟨![189, 190, 10], ![257, 258, 263], ![1, 61, 327], ![124, 50, 1], 85, 83, 119, 75, 109⟩
  jetTwo := [[132, 313, 220, 180], [0, 5, 0], [345, 319]]
  jetFour := [[64, 152, 114, 279, 141, 70], [18, 364, 354, 289, 0], [125, 147, 200, 233], [6, 166, 0], [384, 5]]
  jetSix := [[249, 77, 212, 31, 127, 315, 325, 153], [265, 0, 359, 310, 218, 324, 0], [287, 3, 188, 352, 83, 132], [0, 124, 373, 206, 0], [249, 127, 208, 114], [355, 363, 0], [94, 251]]
  resultantFour := [242, 259, 46, 272, 189, 210, 338, 152, 326, 37, 194, 377, 383, 274, 78]
  resultantSix := [29, 223, 183, 257, 246, 255, 154, 139, 168, 294, 331, 324, 320, 47, 269, 382, 346, 132, 116, 13, 7]
  bezoutFour := [303, 324, 225, 4, 38, 24, 318, 48, 180, 306, 122, 336, 189, 42, 263, 351, 233, 135, 275, 6]
  bezoutSix := [47, 104, 238, 310, 298, 20, 183, 261, 332, 317, 103, 264, 199, 211]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem independent61_verified : independent61.Verified := by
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
